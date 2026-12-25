From Candidate Require Import ProofBatch0081 ProofBatch0091 ProofBatch0092 ProofBatch0000 ProofBatch0083 ProofBatch0076 ProofBatch0013 ProofBatch0030 ProofBatch0063 ProofBatch0014 ProofBatch0065 ProofBatch0001 ProofBatch0038 ProofBatch0004 ProofBatch0002 ProofBatch0078 ProofBatch0007 ProofBatch0003 ProofBatch0088 ProofBatch0089 ProofBatch0094 ProofBatch0044 ProofBatch0011 ProofBatch0023 ProofBatch0036 ProofBatch0053 ProofBatch0035 ProofBatch0070 ProofBatch0056 ProofBatch0069 ProofBatch0071 ProofBatch0098 ProofBatch0097 ProofBatch0109 ProofBatch0075 ProofBatch0095 ProofBatch0101 ProofBatch0034 ProofBatch0022 ProofBatch0006 ProofBatch0080 ProofBatch0057 ProofBatch0021 ProofBatch0096 ProofBatch0104 ProofBatch0099 ProofBatch0093 ProofBatch0064 ProofBatch0054 ProofBatch0055 ProofBatch0103 ProofBatch0100 ProofBatch0084 ProofBatch0010 ProofBatch0066 ProofBatch0082 ProofBatch0032 ProofBatch0024 ProofBatch0029 ProofBatch0012 ProofBatch0027 ProofBatch0025 ProofBatch0040 ProofBatch0043 ProofBatch0062 ProofBatch0042 ProofBatch0039 ProofBatch0050 ProofBatch0085 ProofBatch0077 ProofBatch0059 ProofBatch0073 ProofBatch0045 ProofBatch0048 ProofBatch0031 ProofBatch0106 ProofBatch0051 ProofBatch0102 ProofBatch0058 ProofBatch0108 ProofBatch0072 ProofBatch0107 ProofBatch0041 ProofBatch0060 ProofBatch0067 ProofBatch0087.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz2980.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b65 BBCopy Qz20b0 Qz20f9 Qz20f8 Qz2092 Qz3 Qz1c1f Qz189f Qz1a9 Qz1b4 Qz3d1 Qz127b Qz189a Qz18 Qz1da Qz1374 Qz2c Qz5d5 Qz5f7 Qz81 Qz54 Qz1981 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
End Qz2980.

Module Qz2981.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ef9 Qz1f0c Qz20f7 Qz1f0e Qz1f39 Qz21a8 Qz8b7 Qz3 Qz17c Qz1 Qz1c21 Qz2ee Qz1a9 Qz480 Qzd52 Qz473 Qz1c1a Qz18 Qz2c Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz1576 Qz165f Qz5 Qzc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_storage_dispatch (start s u:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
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
exact(storage_layout_frame start t (set_locals (locals s) z) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(storage_layout_frame start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)
as(ws & item & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(storage_layout_frame start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+ apply(cache_placed_slab entry last ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n heap_limit)with scratchStart in Max;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items Before After entry last (function_body guestFn_frame_exception) _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.
End Qz2981.

Module Qz2982.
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
Import Qz21bf Qz20b0 Qz238a Qz2375 Qz2376 Qz297e Qz297f Qz2980 Qz181e Qz2981 Qz21ad Qz235a Qz20f8 Qz2243 Qz21bb Qz2389 Qz252a Qz2515 Qz2351 Qz1f39 Qz21a8 Qz2352 Qz1649 Qz8b7 Qz3 Qz1c1f Qz188a Qz44f Qz1a9 Qz2c2 Qzde Qz8b1 Qz480 Qz1aac Qzd52 Qz473 Qz133e Qz1c1d Qzf45 Qze0 Qz18 Qz1da Qz2c Qz2ac Qz5d5 Qz15af Qze93 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz68.
Import Qz22eb.
Import Qz2353 Qz1374 Qz3d1.
Import Qz20fa Qz269b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_storage_case (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_storage_dispatch op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
creation_storage_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP Next.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_storage_dispatch start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
split;[exact(storage_layout_frame start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz68.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz2982.

Module Qz2983.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2420 Qz297d Qz2408 Qz2406 Qz238f Qz297a Qz2421 Qz2243 Qz22eb Qz269e Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qzde Qzd52 Qz18 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5.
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

Definition storage_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_storage start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
storage_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
storage_nonce_entry start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Stored & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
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
destruct(gas_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path p en ev Fr G) Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj Storage(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End Qz2983.

Module Qz2984.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bf Qz238e Qz238d Qz229a Qz21ab Qz235a Qz20f7 Qz2244 Qz2243 Qz2362 Qz2530 Qz22eb Qz2685 Qz2680 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qze67 Qz5d5 Qz81 Qz8b8 Qz54 Qze3 Qz1828 Qz5 Qz1e Qz68.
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

Theorem creation_sender_storage input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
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
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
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
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique pre ws item w q (proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:setter_band g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia) High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qz2984.

Module Qz2985.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c13 Qz229a Qz2629 Qz2617 Qz1f38 Qz21ab Qz20f7 Qz2243 Qz22eb Qz1f1e Qz1f39 Qz26b4 Qz1f3a Qz2151 Qz8b7 Qz3 Qz1eb6 Qz1 Qz184e Qz1a9 Qzde Qz1aad Qzd52 Qz18 Qzdf7 Qz81 Qze3 Qz5 Qz1e Qz8f2.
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

Theorem storage_nonce_commit input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q (proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Kind:separated_account_commit_key tx addr \/created_key u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(transfer_early_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_ & _ & _ & _ & _ & _ & Band).
assert(Step:forall w q labels,cache_placed s w bs ->
Qz1f1e.storage_cache_gap bs pl bo tx log msg fence labels q ->
Qz184e.floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->
cache_prefix s w q kb bs pl rows n bo arr tx log builder msg fence first ->
Qz184e.floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels /\
cache_prefix t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(cache_slot_below_block s w bs q (proj1 Cs)Pl)as(Low & Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb
M0 (reached_trans _ _ _ _ _ _ Site Path) Low Top Gap0 Order High After
(conj RM(conj Index(conj Floor All))) K (Rows labels Rs)(Cache w q kb Cs) Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl (proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt & Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(cache_placed_slab u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(cache_slot_below_block s ws bs item (proj1 Cx)Placed)as(Low & Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
End Qz2985.

Module Qz2986.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bc Qz21bf Qz229a Qz24c5 Qz23b0 Qz240a Qz21ab Qz235a Qz2424 Qz20f7 Qz2244 Qz2243 Qz2362 Qz22eb Qz182f Qz240b Qz2685 Qz252f Qz2680 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz188a Qz44f Qzde Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz1c4d Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz1e Qz159 Qz68.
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

Theorem storage_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1e.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Key.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(created_key_reads g bs tx msg fence first addr Key (proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia) Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(key_facts_of_lookup g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get ltac:(lia) St RM Floor addr Kp Kb Addr). }
unshelve epose proof(nonce_to_commit x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
enough(Band:setter_band g z ws bs)by exact(Band q0 ltac:(lia) High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get (N.le_trans _ _ _ Time T) Work Floor addr Kp Kb Addr Low Top (proj1(proj1 Ix))).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qz2986.

Module Qz2987.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21de Qz2373 Qz238f Qz2983 Qz2617 Qz2618 Qz24c5 Qz2421 Qz2985 Qz2986 Qz1cfe Qz2243 Qz2531 Qz22eb Qz182f Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2.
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

Definition storage_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_storage_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
exists hit,storage_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(storage_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split;[exact(storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1cfe.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qz2987.

Module Qz2988.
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
Import Qz2426 Qz26c6 Qz297d Qz23f3 Qz241f Qz2376 Qz2982 Qz23f8 Qz229a Qz2979 Qz297a Qz2438 Qz2983 Qz26c7 Qz2984 Qz2428 Qz2978 Qz297c Qz2617 Qz2353 Qz2421 Qz2987 Qz2530 Qz22eb Qz269e Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz450 Qz188f Qz188a Qz1386 Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz3d1 Qz8b1 Qz480 Qzd52 Qz473 Qz1be1 Qz41a Qz477 Qz18 Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz15af Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_open_case (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_storage_warm op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->creation_open_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_storage_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold creation_storage_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit).
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_refund_path _ _ ev rec o Mp Fr Sep (proj1(proj2(proj1(proj1 LivePost)))) Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(contract_allocation h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
pose proof(reach_alive_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(reach_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Warm))as Alive.
destruct(reach_deploy_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(reach_checks_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(reach_collision_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(reach_nonce_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(reach_storage_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(collision_refund after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(collision_refund_path after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y after stop ev rec r Me Fr Sep F Out (eq_trans Exit Final) Rf Pf)as(Sy & Back).
split;[exact(refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+ intros l L;rewrite Hi,Slots,(Fields 88 (or_intror eq_refl))in L by lia;exact(log_between_switch _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
* unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links s after ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q0 ([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End Qz2988.

Module Qz2989.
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
Import Qz229a Qz242d Qz245d Qz2977 Qz26cf Qz2988 Qz243f Qz2447 Qz2663 Qz2617 Qz24c5 Qz2353 Qz22eb Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz3d1 Qz1c23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qzf5e Qz81 Qz8b8 Qz55 Qze3 Qz1828 Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2 Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_case (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start last bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem creation_open_guard op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->creation_launch_case start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold creation_open_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(storage_layout_frame start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(storage_layout_frame start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz2989.

Module Qz298a.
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
Import Qz2373 Qz26cd Qz26ce Qz2450 Qz2989 Qz2451 Qz2452 Qz244f Qz2617 Qz2618 Qz24c5 Qz21ab Qz21ad Qz20f7 Qz26ba Qz2534 Qz22eb Qz182f Qz2680 Qz1f39 Qz26b9 Qz2151 Qz8b7 Qzd4 Qz3 Qz17c Qz44f Qz1a9 Qz4a Qz2c2 Qze50 Qzd52 Qz18 Qzdbc Qz5d5 Qz15af Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz1e Qz159 Qz1c7 Qz63.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_open_global_check:forallb(fun k=>forallb(Qz17c.entry_ok k opening_calls)(functions guestAst) &&
Qz17c.keeps_key k opening_calls (function_body guestFn_frame_open))storage_globals=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst guest_table.
Theorem creation_launch_storage input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->creation_launch_case boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
pose proof(creation_child_layout z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Last:destruct_layout_step s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb Layout Good E0)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct Stored as(ws & item & L & Work & PW & Placed & Loc & Prefix & _).
destruct(live_cache_unique z ws item w q (proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(cache_placed_slab z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(cache_slot_below_block z ws bs item(proj1 Prefix)Placed)as(Bot & Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[storage_globals List.In];auto 8).
destruct Prefix as((_ & _ & _ & _ & _ & N0 & _) & _);exact N0. }
assert(Band0:setter_band z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1 & old1 & fresh1 & warm1 & _ & _ & Lim1 & BT & TF & FM & MF & FH & _).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Bot Top Work (proj1 Work) Name Band0 Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as(_ & Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End Qz298a.

Module Qz298b.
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
Import alignment.
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz54 Qze1 Qz2e9 Qz55 Qz199 Qz138c Qz37f Qzd7f Qzfc Qzd4.
Import Qz8c9 Qz138d Qz138e Qz1cb1.

(* pre_hdr_buf immediately follows evm_key_buf.  Use the exact aligned
   end of those allocations as the lower bound for all fork operands. *)
Theorem evm_installs_exact {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)evm_key_name=Some(ValWord key) /\heap_ptr_at t hp /\
w2n hp=w2n key+128.
Proof.
intros M A Run;destruct evm_key_prefix_checked as(Checked & Good).
destruct(normal_tail_path _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(marked_check_sound checkpoint_env checkpoint_env_sound _ [] Good s c None M A (fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returning_sequence (allocate_global_bytes evm_key_name 32) _ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(allocate_global_layout u b evm_key_name 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=heap_next key(n2w 32))in *.
destruct(returning_sequence (allocate_global_bytes(strlit "pre_hdr_buf")96) _ b last ret eq_refl Rest)as(y & Header & End).
assert(P:heap_ptr_at b next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists key,(heap_next next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |].
- change(FLOOKUP(globals(state_frame t))evm_key_name=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)evm_key_name=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(heap_ptr_at(state_frame t)(heap_next next(n2w 96)));rewrite Exit;change(heap_ptr_at y(heap_next next(n2w 96)));unfold heap_ptr_at;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
change(w2n key<=2952790016)in Limit.
pose proof(aligned_heap_next_words key 4 Al ltac:(change(dimword 64)with 18446744073709551616;lia))as First.
change(w2n next=w2n key+32)in First.
assert(Next:w2n next mod 8=0)by(rewrite First,N.add_mod by lia;rewrite Al;reflexivity).
pose proof(aligned_heap_next_words next 12 Next ltac:(change(dimword 64)with 18446744073709551616;lia))as Second.
change(w2n(heap_next next(n2w 96))=w2n next+96)in Second;lia.
Qed.
Lemma evm_start_exact {F}(s t:state 64 F):
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)evm_key_name=Some(ValWord key) /\heap_ptr_at t hp /\w2n hp=w2n key+128.
Proof.
intros M A Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "evm_init")=Some([],(function_body guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(evm_installs_exact(set_locals ls(dec_clock s))z v M A Ev)as(key & hp & B & Al & K & P & Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
End Qz298b.

Module Qz298c.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import Qz76 Qz3ae Qz44c Qz3 Qz17c Qz450 Qz138d Qz318 Qz32a Qz23 Qz3ad Qz6ad Qz138f Qz876 Qz44a Qz7 Qz41a Qz453 Qz18 Qz2ac Qze1 Qz31e Qz81 Qz88f Qz3ab Qz330 Qz32b Qze3 Qz138e Qz8e8 Qz5 Qz1e Qz44d Qz8e6 Qz890 Qz159 Qz173 Qz8f Qz63 Qz11c6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1821 Qz1cb1 Qz298b.
Definition fork_boundary {F}(x u:state 64 F)p:=
reached after_key_startup x p u /\
exists key hdr hp,FLOOKUP(globals x)evm_key_name=Some(ValWord key) /\
FLOOKUP(globals x)header_key=Some(ValWord hdr) /\heap_ptr_at x hp /\
w2n hdr+96<=w2n hp /\w2n hp=w2n key+128.

Lemma spine_boundary {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site decoder_call_mark key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->decoder_call_mark p=true ->reached(key_spine xs)e p u ->
let x:=key_startup_state e(List.app xs [evm_start])in reached(key_spine xs)e after_key_startup x /\fork_boundary x u p.
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(input_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_start_exact e t M A Run)as(kb & hp & _ & _ & B & Ptr & Eq).
destruct(evm_header_global e t M A Run)as(hdr & top & W & H & Bound).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
split;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|].
split;[exact R|exists kb,hdr,hp;split;[exact B|split;[exact W|split;[exact Ptr|lia]]]].
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(input_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(Seen & End).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;split;[|exact End].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|exact Seen].
Qed.

Theorem decoder_boundary {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->decoder_call_mark p=true ->reached Qz1e.entry_call start p u ->
reached Qz1e.entry_call start after_key_startup (installed_evm_key_state start) /\fork_boundary (installed_evm_key_state start) u p.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(input_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(spine_boundary key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)as(Seen & End).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;split;[|exact End].
eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact(seq_right_run _ _ _ _ Mem)]|exact Seen].
Qed.
End Qz298c.

Module Qz298d.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1821 Qz4 Qz3ae Qz3 Qz17c Qz1c82 Qz318 Qz44f Qz319 Qz2db Qz332 Qz1c84 Qz18 Qz5be Qz7c1 Qz5bd Qz1c Qze1 Qz31e Qz81 Qz3ab Qz44e Qz5 Qz44d Qz120d Qz8b9 Qz159.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.

Import alignment.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import Qz76 Qz3ae Qz44c Qz3 Qz17c Qz450 Qz138d Qz318 Qz32a Qz23 Qz3ad Qz6ad Qz138f Qz876 Qz44a Qz7 Qz41a Qz453 Qz18 Qz2ac Qze1 Qz31e Qz81 Qz88f Qz3ab Qz330 Qz32b Qze3 Qz138e Qz8e8 Qz5 Qz1e Qz44d Qz8e6 Qz890 Qz159 Qz173 Qz8f Qz63 Qz11c6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Definition fork_prefix_mark(p:prog 64):=match p with
|Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "fork_init")
|_=>false end.
Example fork_prefix_marks:
forallb(excluded_entry fork_prefix_mark key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry fork_prefix_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma fork_prefix_before {F} p q(e u:state 64 F)target:
fork_prefix_mark (Seq p q)=false ->code e=guest_table ->excludes_site fork_prefix_mark key_startup_callees p=true ->fork_prefix_mark target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Skip C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 fork_prefix_marks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Local Definition before_ripe:=fst(split_sequence 6 after_sponge_startup).
Local Definition from_ripe:=snd(split_sequence 6 after_sponge_startup).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(excluded_entry fork_prefix_mark fork_startup)(functions guestAst)=true /\
init_spine fork_prefix_mark fork_startup 6 after_sponge_startup=true /\
init_spine fork_prefix_mark fork_startup 2 from_ripe=true /\
forallb(excluded_entry ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)late_sizes=true /\
excludes_site mem_init_mark after_memory_init after_blake=true /\
check_marks [] after_blake=true /\writes_other_heap after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 main_body)) &&
(snd gc<=?w2n sponge_frontier))late_sizes=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem late_at_fork {F}(s u:state 64 F) p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)late_sizes ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
fork_prefix_mark p=true ->reached main_body s p u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(function_body guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(fork_prefix_before first_initializer _ s u p eq_refl (proj1 M) eq_refl Mark Path)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(fork_prefix_before sha_start _ a u p eq_refl (proj1 Ma) eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(fork_prefix_before sponge_start _ b u p eq_refl (proj1 Mb) eq_refl Mark T2)as(c & Sponge & T3).
pose proof(post_sponge_cursor s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(mapped_preserved _ _ _ _ Sponge Mb))as Cc.
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(split_sequence_tail 6 after_sponge_startup c d Before)as ToD.
pose proof(path_code _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:allocated_through(w2n sponge_frontier)(globals d)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)late_sizes ->In(key,span)statT).
{ unfold late_sizes,statT;cbn[In];tauto. }
assert(Initial:late_rooms d (w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 main_body),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem (join_none _ _ _ _ _ Sha (join_none _ _ _ _ _ Sponge Before))).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) (fst(split_sequence 9 main_body),s) (proj1 M) K _ _ Run)in G;cbn[snd]in G;rewrite (Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq ripe_start(Seq blake_start panLang.Skip),d)=(None,e))in Both.
destruct(seq_done _ _ _ _ Both)as(mid & R & Rest).
destruct(seq_done _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(late_init_install d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(path_code from_ripe d CodeD _ _ (split_sequence_tail 2 from_ripe d last Both))as Ce.
assert(End:allocated_through(w2n he)(globals u)).
{ refine(runtime_heap_floor after_blake last (w2n he) Ce _ fork_prefix_mark
(proj2 fork_prefix_marks) Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I) Tail))in G.
exact(N.le_trans _ _ _ (Rooms key span v I G) Le).
Qed.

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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qz1ef9 Qz26a3 Qza Qz3 Qz17c Qz121a Qz1c82 Qz450 Qz23 Qz1cb1 Qz6ad Qz44a Qz625 Qz1210 Qz7 Qz41a Qz1c84 Qz453 Qz18 Qz2ac Qze1 Qz11c7 Qz81 Qz88f Qz330 Qz32b Qz5 Qz1e Qz120d Qz890 Qz159 Qz173 Qz8f Qz11c6.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_fork_late input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) after_key_startup u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(declaration_base _ _ _ D).

destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)late_sizes ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold late_sizes in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(declared_literal_sound key (n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad)) D (proj1(proj1(andb_true_iff _ _ )Check))). }
destruct(late_at_fork entry u after_key_startup M Base Zero eq_refl Tail)as(q & Hq & Room).

exists q;auto.
Qed.
End Qz298d.

Module Qz298e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qz1ef9 Qz26a3 Qz26a4 Qz3 Qz17c Qz121a Qz1c82 Qz450 Qz23 Qz1cb1 Qz6ad Qz44a Qz625 Qz1210 Qz7 Qz41a Qz1c84 Qz453 Qz18 Qz2ac Qze1 Qz11c7 Qz81 Qz88f Qz330 Qz32b Qz5 Qz1e Qz120d Qz890 Qz159 Qz173 Qz8f Qz11c6.
Import Qz624 Qz2954 Qz2955 Qz2951 Qz2956 Qzbc6 Qzbe8 Qza Qz876.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example input_globals:
root_keeps input_call=true /\root_keeps after_decode=true /\
keeps_key workspace_key(sallow workspace_key)input_call=true /\keeps_key workspace_key(sallow workspace_key)after_decode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz298c Qz298d Qz1822 Qzd2a Qz138f Qz138e Qz138d.
Local Example stat_after_key:root_keeps after_key_startup=true.
Proof. vm_compute;reflexivity. Qed.

Theorem fork_workspace_order input ctxt s0 k st pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
installed_key_before start pl ->digit_workspace_before start pl ->
exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl /\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl /\late_rooms st (w2n pl).
Proof.
intros D start Site Key Dig.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base guestAst _ s0 D)as Base.
destruct(reach_first _ _ _ _ Site)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Path:reached Qz1e.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(main_setup_crosses_decoder HostMemory _ start _ st _ M Path Tail eq_refl)as(d & c & At & Run & Suffix).
destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)as(dg & Hdg & GD & _).
destruct(decoder_boundary start d input_call M Base eq_refl At)as(Reach & Visit & kb & hdr & hp & K & GH & Ptr & Limit & Size).
destruct(initialized_fork_late input ctxt s0 k _ D Reach)as(base3 & H3 & Rooms).
unfold heap_ptr_at in Ptr,H3;rewrite Ptr in H3;injection H3 as <-.
pose proof(Key kb K)as Bound.
pose proof(Dig dg Hdg)as DigitBound.
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C0.
destruct input_globals as(G1 & G2 & D1 & D2).
pose proof(path_code _ _ (proj1 M) _ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals(installed_evm_key_state start))key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ Member) _ _ _ _ Cc (G2 _ Member) Suffix)).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ Member)(input_call,d) CodeD (G1 _ Member) _ _ Run).
pose proof stat_after_key as G3;unfold root_keeps in G3;rewrite forallb_forall in G3.
exact(proj2(reached_keeps_key _ _ (stat_closed_g _ _ Member) _ _ _ _ C0 (G3 _ Member) Visit)). }
exists dg,hdr;refine(conj _(conj DigitBound(conj _(conj _ _)))).
- rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cc D2 Suffix)).
rewrite(run_keeps_key _ _ ws_closed(input_call,d) CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- lia.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
pose proof(Rooms key span value I G);lia.
Qed.
End Qz298e.

Module Qz298f.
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
Import Qz1f3e Qz1ef9 Qz26a5 Qz1c8b Qz1c9b Qz1968 Qz3 Qz1c8e Qz17c Qz121a Qz1218 Qz1c82 Qz44f Qzde Qz17b Qz32a Qz8b1 Qz1cb1 Qz378 Qz1cb4 Qz1214 Qz1c87 Qz876 Qz1210 Qz473 Qz1c95 Qz1c94 Qz1cb0 Qz1c9e Qz1ca9 Qz1c79 Qz1c81 Qz1c7d Qz1212 Qz1960 Qz195f Qz616 Qz1213 Qz3dc Qz1024 Qz1c8f Qze1 Qz31e Qz1d56 Qz81 Qz1ca2 Qz1244 Qz1245 Qze3 Qz5 Qz1c88 Qz1e Qz120d Qz159 Qz17a Qz121d.
Import Qz2951 Qz2957.
Open Scope N_scope.
Local Opaque evaluate.
(* A paid prologue may have moved ether before calling the precompile.
   Take the allocation frontier at the dispatch itself. *)
Import Qz298e Qz1822 Qzd2a.
Theorem fork_dispatch_word input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue s ->
reached prologue s precompile_dispatch head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->installed_key_before start bs ->digit_workspace_before start bs ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(precompile_dispatch,head)=(r,t) ->finish_or_error r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Key Digits Ptr High Above Bound Run Flow.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1c87.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Qz1f3e.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(fork_workspace_order input ctxt s0 k st bs D InitAt Key Digits)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(path_code _ _ C _ _ Root)as Code.
refine(dispatch_keeps_assertion head t r (word_points_to a(memory head a)) Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qz1218.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qz1218.bodyof name=Qz1212.bodyof name)by(unfold Qz1218.bodyof,Qz1212.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp',heap_ptr_at z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits handler z name (w2n hp) y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by exact HeadRooms.
assert(Caller:reached Qz1e.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz1212.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older head actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1e.entry_call start (precompile_dispatch) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals head h x pad)by exact RG.
assert(B:Qz1212.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older head actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz1212.bodyof b2R) handler a).
{ refine(blake_separated head actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0084.Qz1cb4.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in head actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart head name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older head actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(recovery_older head actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p head)
(call_child p head _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz1212.bodyof name) handler a).
{ refine(closed_above head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz298f.

Module Qz2990.
Import Qz44f.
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
Import Qzd65 Qz1c09 Qz262a Qz20f7 Qz1f39 Qz2151 Qz8b7 Qz1386 Qzd52 Qz1ba Qz1c74 Qz1321 Qz1390 Qze99 Qz5 Qz670 Qz159 Qz4f.
Import Qz1c31 Qz182c Qzd4 Qz4a Qz107e Qz1765 Qz129f Qz177b Qz18.
Import Qze97.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

(* The payload precedes the witness workspace. Only its last two
   words require a separate frame outside the block-state interval. *)
Lemma runtime_world {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->heap_ptr_at x hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,(w2n bs<=w2n a \/w2n sponge_frontier<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
gas_cell t pl 48=gas_cell x pl 48 ->gas_cell t pl 56=gas_cell x pl 56 ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56
(p & old & fresh & warm & Lay) (Pair & (Warm & Fields) & Early).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(beacon_key_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia) After _ LK).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros [];apply Keys;cbn;tauto.
+ intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit).
destruct Hit as[Hit|(_ & Bound & LowWord & _)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2990.

Module Qz2991.
Import Qz8e9 Qz927 Qz1824.
Import Qz44f.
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
Import Qzd65 Qz1c09 Qz262a Qz20f7 Qz1f39 Qz2151 Qz8b7 Qz1386 Qzd52 Qz1ba Qz1c74 Qz1321 Qz1390 Qze99 Qz5 Qz670 Qz159 Qz4f.
Import Qz1c31 Qz182c Qzd4 Qz4a Qz107e Qz1765 Qz129f Qz177b Qz18.
Import Qze97.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Lemma runtime_root_world {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->heap_ptr_at x hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
(forall a,driver_input_word head bs pl bo a ->memory t a=memory x a) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem Protect
(p & old & fresh & warm & Lay) (Pair & (Warm & Fields) & Early).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[exact(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(beacon_key_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia) After _ LK).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros [];apply Keys;cbn;tauto.
+ intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit).
exact(Protect a Hit).
Qed.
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
Import Qz21bc Qz21bf Qz21ab Qz21c2 Qz2243 Qz182f Qz2417 Qz1f39 Qz2416 Qz2151 Qz8b7 Qz44f Qzd52 Qze2e Qz5d5 Qze93 Qz81 Qz8b8 Qze3 Qz1cf9 Qz1e.
Import Qz2990 Qz182c Qz1631 Qz23.
Import Qz2358 Qz2353 Qz236d Qzd4 Qz3 Qz17c Qz2b5 Qz188a Qz156d Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz3d1 Qz8b1 Qz18a0 Qz4e7 Qz1ba Qz18 Qz1374 Qz2c4 Qze91 Qz2ac Qz54 Qz55 Qz49e Qze43 Qz5 Qz86c Qzf56 Qz63 Qz269c.
Import Qz107e Qz1051.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") || bool_decide(key=strlit "ts") then no_fresh_tx else after_builder_name.
Local Example stable_keys:forallb(fun key=>forallb(Qz17c.entry_ok key (allowed key))(functions guestAst) &&
keeps_key key (allowed key) (function_body guestFn_ws_storage_root_of))stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma root_builder_keys (s t:S) r:
mapped s ->evaluate((function_body guestFn_ws_storage_root_of),s)=(r,t) ->
forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed((function_body guestFn_ws_storage_root_of),s)(proj1 M)Checked _ _ Run).
Qed.
Import SourceSemantics Parameters.
Theorem root_catalog head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
C en ->evaluate(function_body guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
let Cat:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->Cat en ->Cat z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run Cat PL O BA LowFloor FB SP NibOrder OriginHead Cen.
pose proof(proj1(proj1(proj1 Tables)))as RM.
destruct Layout as(ws & item & items & Work & _ & Placed & _ & Original & _).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof RM as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower pl hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) SP Now (NibOrder nib Nib) Run Low Cap Sp)as(stop & Out).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
destruct Out as[_ Ptr Align Span _ Dom Byte Mem _].
refine(runtime_root_world head en z hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
M H Ptr Align Span Dom Byte (root_builder_keys en z _ M Run) Before ltac:(lia) LowFloor O BA FB _ _ RM Cen).
- intros;apply Mem;lia.
- intros x [Early|(Small & BoundX & FrontX & _ & Nx)].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct(root_window input ctxt s0 k en z lower x hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) FrontX Now (Nx nib (eq_trans OriginHead Nib)) Run Low Cap Sp)as(next & OutX).
destruct OutX as[_ _ _ _ _ _ _ Keep _];apply Keep;lia.
Qed.
End Qz2991.

Module Qz2992.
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
Import Qz1f3e Qz1ef9 Qz26a5 Qz1c8b Qz1c9b Qz1968 Qz3 Qz1c8e Qz17c Qz121a Qz1218 Qz1c82 Qz44f Qzde Qz17b Qz32a Qz8b1 Qz1cb1 Qz378 Qz1cb4 Qz1214 Qz1c87 Qz876 Qz1210 Qz473 Qz1c95 Qz1c94 Qz1cb0 Qz1c9e Qz1ca9 Qz1c79 Qz1c81 Qz1c7d Qz1212 Qz1960 Qz195f Qz616 Qz1213 Qz3dc Qz1024 Qz1c8f Qze1 Qz31e Qz1d56 Qz81 Qz1ca2 Qz1244 Qz1245 Qze3 Qz5 Qz1c88 Qz1e Qz120d Qz159 Qz17a Qz121d.
Import Qz2951 Qz2957.
Open Scope N_scope.
Local Opaque evaluate.
(* A paid prologue may have moved ether before calling the precompile.
   Take the allocation frontier at the dispatch itself. *)
Theorem payload_dispatch_word input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue s ->
reached prologue s precompile_dispatch head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->input_floor_before start bs ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(precompile_dispatch,head)=(r,t) ->finish_or_error r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1c87.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Qz1f3e.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(payload_workspace_order input ctxt s0 k st bs D InitAt Name)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(path_code _ _ C _ _ Root)as Code.
refine(dispatch_keeps_assertion head t r (word_points_to a(memory head a)) Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qz1218.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qz1218.bodyof name=Qz1212.bodyof name)by(unfold Qz1218.bodyof,Qz1212.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp',heap_ptr_at z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits handler z name (w2n hp) y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by exact HeadRooms.
assert(Caller:reached Qz1e.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz1212.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older head actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1e.entry_call start (precompile_dispatch) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals head h x pad)by exact RG.
assert(B:Qz1212.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older head actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz1212.bodyof b2R) handler a).
{ refine(blake_separated head actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0084.Qz1cb4.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in head actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart head name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older head actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(recovery_older head actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p head)
(call_child p head _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz1212.bodyof name) handler a).
{ refine(closed_above head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz2992.

Module Qz2993.
Import Qz298f Qz1823 Qz1824 Qz2991.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz23e7 Qze68 Qz60d Qz197f Qz18bd Qz1b5b Qz8b3 Qz172f Qze1 Qz150a Qz123e Qze89 Qz1218 Qz479.
Import Qz23ea Qz23eb Qz1956 Qz616 Qz2f2 Qz319 Qz450 Qz455 Qz8eb Qzad2 Qz4f.
Import Qz26ab Qz26ba Qz23ec Qz26b9 Qz2617 Qz1f39 Qz1c09 Qz21ab Qzd52 Qz1675 Qz44f.
Import Qz2990 Qz182c Qz2992 Qz2951 Qz107e Qz1051 Qz156d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") || bool_decide(key=strlit "ts") then no_fresh_tx else after_builder_name.
Local Example stable_keys:forallb(fun key=>forallb(Qz17c.entry_ok key (allowed key))(functions guestAst) &&
keeps_key key (allowed key) precompile_dispatch)stable=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Lemma paid_dispatch_catalog head cell dir floor packet limit input ctxt s0 k (p:S) child sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
(exists q,reached (function_body guestFn_process_unchecked_system_transaction) sys q head) ->
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n pl ->input_floor_before start pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>Ready u /\G u) site(strlit "run_precompile")args.
Proof.
intros D start Sys (q & HeadPath) Root Ev Fr BaseBs Front Input PL Before After Low O BA FB G site args Here x b ls rt r y At (Init & Old) Enter Run Flow.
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
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).


pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below;exact(payload_dispatch_word input ctxt s0 k p en child pl hp a r y D Root Visit A Fr Front Input Ptr Lim Above Below Run Flow). }
split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr BaseBs site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- refine(runtime_root_world head x y hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Mx Ptr End Align Span Dom Byte _ Before ltac:(lia) Low O BA FB _ _ (proj1(proj1 Init)) Old).
+ intros key I0.
pose proof(proj1(forallb_forall _ _)stable_keys key I0)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed(precompile_dispatch,en) C Checked _ _ Run).
+ intros;apply Keep;lia.
+ intros a [Early|(Small & Bound & SP & Work & _)].
* destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* destruct(proj1(system_workspace_order input ctxt s0 k sys q head a D Sys HeadPath) Work)as(Dig & Key).
exact(fork_dispatch_word input ctxt s0 k p en child a hp a r y D Root Visit A Fr SP Key Dig Ptr Lim
(N.le_refl _) ltac:(lia) Run Flow).
Qed.
End Prologue.
End Qz2993.

Module Qz2994.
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
Import Qz2373 Qz23e6 Qz23e8 Qz2680 Qz8b7 Qz3 Qz17c Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz4a Qz2c2 Qzde Qz8b1 Qz3de Qz473 Qz18 Qz3dc Qz81 Qz54 Qz5 Qz12ab Qz18a1 Qz18ac Qz3db Qze63 Qz4f.
Import Qz1ef9 Qz1f0c Qz1f0e Qz2617 Qz2618 Qz1576 Qzd52 Qz55.
Import Qz182c Qz184b Qz107e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (head:S) (bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Step:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Lemma start_catalog_frame (x y:S):state_frame y=state_frame x ->Step x ->Step y.
Proof. exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y). Qed.

Lemma paid_start_catalog (s t:S) ev rec ret:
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
split;[change(mapped(state_frame before));rewrite S0;exact(mapped_preserved _ _ _ _ B Men)|].
exact(start_catalog_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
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
split;[change(mapped(state_frame before));rewrite Res;exact(mapped_preserved _ _ _ _ Hand Mst)|].
apply(start_catalog_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop st u
Mst D Byte Keys _ _ (start_catalog_frame z st Hst (Keep en z _ Site Entry B eq_refl))).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (function_body guestFn_frame_exception,st)(proj1 Mst) _ _ _ Hand);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia. }
destruct Pre as(R & Mb & Prev).
apply(start_catalog_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop before last Mb D Byte _ _ _ Prev).
- intros;now rewrite G.
- now rewrite G.
- intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
End Qz2994.

Module Qz2995.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qz12a0 Qz6ad Qz1ebf Qz55 Qz170f Qz12ab Qz86c Qz8c5.
Import Qz23 Qz23e4 Qz23e5 Qz182f Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qze50.
Import Qz23e6 Qz172e Qz1c51 Qz1350 Qzddd.
Import Qz26b9 Qz1675 Qz1ba.
Import Qz1ef9 Qz1c09 Qz2617 Qz2631 Qz2207 Qz21fc Qz2632 Qz249c Qz2630 Qz20b4 Qz21ad Qz256e Qz1f39 Qz8b7 Qzd4 Qz3 Qz17c Qz2b5 Qzde Qz1376 Qz8b1 Qzd52 Qz1321 Qz18 Qz2ac Qz81 Qz1828 Qz5 Qz670 Qz1e Qz159.
Import Qz4a Qz182c Qz183c Qz21fe Qz107e Qz1765 Qz129f Qz177b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Lemma paid_emit_catalog head cell dir low packet stop input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x ->
Ready x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After PL BO (Pair & (Warm & Fields) & Early) Init Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Lay).
pose proof Lay as(Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Low.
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
}
assert(Bs:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
assert(Ts:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
assert(Low:forall a,w2n a+8<=w2n fence ->memory y a=memory x a)by(intros;apply Old;lia).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a I;apply Old;exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a I). }
split.
- refine(beacon_lookup_transfer x y bs pl rows n bo arr tx log buf cell dir msg fence first low _ hp top old fresh warm
Mx Pair Lay Stop Align Span Bs Ts _ _ Dom Byte Low LK).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_accounts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
+ intros [].
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_stor") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_accts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x y msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x y tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Prologue.
End Qz2995.

Module Qz2996.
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
Import Qz2373 Qz26ad Qz23e6 Qz23e9 Qz2680 Qz8b7 Qze68 Qz3 Qz17c Qz1218 Qz150a Qz172e Qzde Qz172f Qz8b1 Qz23 Qz473 Qz18 Qz2ac Qz123e Qz18bd Qz60d Qz3dc Qz197f Qze1 Qz31e Qz81 Qz479 Qz55 Qz1b5b Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Import Qz26ba Qz23e7 Qz2617 Qz2618 Qzd52.
Import Qz296b Qz2995 Qz182c Qz184b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Q:=(operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Both:=(fun x:S=>Ready x /\G x).
Local Abbreviation Inv:=(fun x:S=>Ready x /\Q x).
Lemma paid_catalog_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- refine(operand_catalog_step head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x y _ Old).
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma paid_prologue_catalog input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Before After PL BO Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
pose proof(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as Seed.
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as HereQ.
assert(Pass:forall x,mapped x ->Both x ->Inv x)by(intros x Mx (T & H);exact(conj T(Seed x Mx H))).
assert(Back:forall x,Inv x ->Both x)by(intros x (T & H);exact(conj T(HereQ x H))).
apply Back.
refine(checked_effects_sound prologue p Inv paid_catalog_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)(Pass p Mp Init) Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;apply Pass;[exact(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ Mp At))|exact(Move site x args b ls rt At Here Enter v y Body Good)].
- intros x b ls rt v y At Prev Enter Body Good;apply Pass;[exact(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ Mp At))|].
exact(Precompile site args Here x b ls rt v y At (Back x Prev) Enter Body Good).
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

pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev))as TablesX.
apply Pass;[exact(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ Mp At))|].
split.
+ exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
+ exact(paid_emit_catalog pre bs pl rows n bo arr tx log buf msg fence first head cell dir low packet stop input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F Before After PL BO
(HereQ _ (proj2(paid_catalog_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev))) TablesX Body).
Qed.
End Prologue.
End Qz2996.

Module Qz2997.
Import Qz8e9 Qz927.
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
Import Qz2373 Qz229a Qz2458 Qz2617 Qz2618 Qz24c5 Qz26c0 Qz26bd Qz23e6 Qz26bc Qz22eb Qz182f Qz1f39 Qz26be Qz8b7 Qzd4 Qz3 Qz60f Qz1218 Qz150a Qz172e Qz44f Qz4a Qzde Qz8b1 Qz23 Qzd52 Qz3de Qz18 Qz186f Qz2ac Qz5d5 Qz1ec9 Qze1 Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e.
Import Qz2963 Qz2993 Qz2994 Qz2996 Qz182c Qz184b Qz2951 Qz1631 Qz21ad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma creation_child_catalog head cell dir floor packet stop parent sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
active_child origin parent ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists q,reached (function_body guestFn_process_unchecked_system_transaction) sys q head) ->input_floor_before start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Gentry.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(transfer_switch_catalog head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Layout Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key) Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(proj2(paid_prologue_catalog pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ Before After FP FB (conj Seed Gp) Body Flow Cut _
(paid_dispatch_catalog pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit Act Fr Low Front Input PL Before After ltac:(lia) ltac:(lia) BA FB))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(proj1(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz2997.

Module Qz2998.
Import Qz8e9 Qz927.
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
Import Qz2373 Qz26cd Qz26ce Qz2450 Qz2989 Qz2451 Qz2452 Qz244f Qz2618 Qz21ab Qz21ad Qz20f7 Qz26ba Qz2534 Qz182f Qz2680 Qz26b9 Qz2151 Qz17c Qzdbc Qz15af Qz54 Qz159 Qz63.
Import Qz229a Qz242d Qz245d Qz2977 Qz26cf Qz2988 Qz243f Qz2447 Qz2663 Qz2617 Qz24c5 Qz2353 Qz22eb Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz3d1 Qz1c23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qzf5e Qz81 Qz8b8 Qz55 Qze3 Qz1828 Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2 Qz1c7.
Import Qz23 Qz298a Qz182c Qz2951 Qz2997 Qz1631 Qz1576 Qz107e.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_catalog_case (head:S) cell dir floor packet stop (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last.

Local Opaque evaluate guestAst guest_table.
Theorem creation_launch_catalog head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->(exists q,reached (function_body guestFn_process_unchecked_system_transaction) sys q head) ->input_floor_before boot pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_launch_catalog_case head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _) L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_catalog_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior) Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Qz298a.creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Ge0:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) _ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(run_keeps_key key opening_calls _ (function_body guestFn_frame_open,op) (proj1 Mop) _ _ _ Open);
destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(run_keeps_key (builder_index_name true) opening_calls _ (function_body guestFn_frame_open,op) (proj1 Mop) _ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
pose proof(creation_child_catalog z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Ge0)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Mf:mapped final)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ (path_mapped _ boot _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)) Site) At)).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final last Mf _ _ _ _ _ Final).
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
- intros;now rewrite(f_equal fst End:memory last=memory final).
Qed.
End Qz2998.

Module Qz2999.
Import Qz8e9 Qz927.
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
Import Qz1f0d Qz1c13 Qz229a Qz2434 Qz265c Qz2629 Qz262a Qz2424 Qz220e Qz182f Qz1c32 Qz1f1e Qz8b7 Qz3 Qz1 Qz44f Qz184e Qz1a9 Qz23 Qz12a0 Qz1aad Qzd52 Qz18 Qz186f Qzdf7 Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz8f2.
Import Qz2ac Qz182c Qz184b Qz2990 Qz27c7 Qz27c9 Qz23b0 Qz1631 Qz4a Qzd4 Qz159.
Import Qz27b5 Qz27c4 Qz27ae Qz1321 Qzddd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).

Theorem creation_nonce_catalog head cell dir floor packet stop input ctxt initial k sys d (s t:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension s t bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(reached_return_time _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\preserves_reservations s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(creation_account_layout input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Sub At) U P Clock Floor Before After Work Arg (proj1(proj2 Tg)) K
(rows_frame_step s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(cache_frame_eq s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs) Get). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:preserves_reservations s u bs tx msg fence first)by
(intros X H;exact(proj1(relocation_heap z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor (proj1 Work) Before After Rz Cz)as(Ru & Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(initialized_dispatch_storage_key input ctxt initial k d _ u D Sd (reached_trans _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).

pose proof(transfer_getter_catalog input ctxt initial k head cell dir floor packet stop sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo L ca
D Sys (reached_trans _ _ _ _ _ _ Sub Visit) U P Get ltac:(pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get);lia)
Floor Before After (indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)
Arg (or_intror(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g bs tx msg fence first E) Key))
(rows_frame_step s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s g E Gs))as Gz.
assert(Gu:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u).
{ destruct Fresh as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Live as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MT & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(runtime_world head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(mapped_preserved _ _ _ _ Get (path_mapped _ _ _ _ M Visit)) Ptr EndU Al Growth Dom Byte _ Before ltac:(lia) ltac:(lia) ltac:(lia) BA FB _ _ _ Live Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(ReadZ:replay_extension s z bs tx msg).
{ refine(replay_trans s g z bs tx msg (replay_frame s g bs tx msg E) _).
intros Reads.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get).
exact(proj2(getter_pinned_reads g input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D (reached_trans _ _ _ _ _ _ Site Visit) U P (proj1 Tg) Arg
(or_intror(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g bs tx msg fence first E) Key))
Floor Get ltac:(lia) (conj Reads(fun _ _=>eq_refl)))). }
assert(ReadU:replay_extension z u bs tx msg).
{ destruct Frame as[Ptr Hp _ Span0 _ _ Dom Byte Old].
destruct Live as(h & old & fresh & warm & Lay).
pose proof(proj1 Lay)as H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(layout_replay z u bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Hp (proj1 Span0) Dom Byte _).
intros q InQ;apply Old;exact(lookup_layout_below z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q InQ). }
enough(C:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last /\replay_extension u last bs tx msg).
{ split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t End (proj1 C)).
- exact(replay_trans s z t bs tx msg ReadZ (replay_trans z u t bs tx msg ReadU
(replay_trans u last t bs tx msg (proj2 C)(replay_frame last t bs tx msg End)))). }
refine(transfer_commit_replay input ctxt initial k head u last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ca v
D M0 (reached_trans _ _ _ _ _ _ Site At) Gu _ PL Before After Out BA FL Order
(or_intror(created_key_keep s u _ _ _ _ _ _ Pass Key)) A Body).
destruct Ru as(prior & (rn & State) & Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
Qed.
End Qz2999.

Module Qz299a.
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
Import Qz8c3 Qzd65 Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz229a Qz2627 Qz184c Qz184f Qz182f Qz1c32 Qz1839 Qzd4 Qz3 Qz17c Qz1 Qz1569 Qz1386 Qz184e Qzd52 Qz18 Qz54 Qz55 Qz1829 Qz5 Qz670 Qz12ab Qzc08 Qzf79 Qz889 Qz6a5 Qz159 Qzd60 Qz8c5 Qz8f Qz4f.
Import Qz182c Qz184b Qz1860 Qz1574 Qz1575 Qz8b7 Qzebc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Theorem mark_created_catalog {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
G s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G Map Ready Addr Safe Gs Run.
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
pose proof(created_key_row s bs tx msg fence first addr created_row hp row Safe Member eq_refl Cell Ptr (proj1 Live))as Query.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin (empty_locals mid) Exit).
refine(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first (table_address row) addr (n2w 1) value
Me (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Gs)
_ _ T K V Body).
- right;exists created_row;split;[exact Member|split;[do 3 right;now left|exact Ce]].
- exists hp,row;exact(conj Pe(conj eq_refl(conj(truncate_row_frame s en hp row Entry Live)(or_intror Query)))).
Qed.
End Qz299a.

Module Qz299b.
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
Import Qz8c3 Qzd65 Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz229a Qz2627 Qz184c Qz184f Qz182f Qz1c32 Qz1839 Qzd4 Qz3 Qz17c Qz1 Qz1569 Qz1386 Qz184e Qzd52 Qz18 Qz54 Qz55 Qz1829 Qz5 Qz670 Qz12ab Qzc08 Qzf79 Qz889 Qz6a5 Qz159 Qzd60 Qz8c5 Qz8f Qz4f.
Import Qz182c Qz184b Qz1860 Qz1574 Qz1575 Qz8b7 Qzebc.
Import Qz24dc Qz27bc Qz27c8 Qze97.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Lemma mark_created_replay {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
replay_extension s t bs tx msg.
Proof.
intros Map Ready Final Addr Run.
refine(replay_from_peers s t bs pl rows n bo arr tx log builder msg fence first (proj1 Ready) Final _
(proj1(evaluate_invariants _ _ _ _ Run))).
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
End Qz299b.

Module Qz299c.
Import Qz8e9 Qz927.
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
Import Qz1f0d Qz1c13 Qz2629 Qz265b Qz2437 Qz265d Qz2447 Qz2534 Qz2449 Qz1c32 Qz1f1e Qz1f39 Qz8b7 Qz184e Qz1a9 Qz23 Qz1aad Qz11c8 Qz54 Qz12ab Qz8f2.
Import Qzd4 Qz1736 Qz25b5 Qz182c Qz25b6 Qz25bc Qz252d Qz3 Qz1 Qz44f Qzde Qz1ebf Qzd52 Qz41a Qz18 Qzdf7 Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz1631.
Import Qz25bd Qz25ce Qz21de Qz182f.
Import Qz252e.
Import Qz229a.
Import Qz25d2 Qz25da Qz25dd Qz2ac Qz25d8.
Import Qz2999 Qz299a Qz184b.
Import Qz299b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_catalog head cell dir floor packet stop input ctxt initial k sys d (s z:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension s z bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F) L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,state_frame y=state_frame x ->Rows x ->Cache x ->Rows y /\Cache y).
{ intros x y Eq R C;exact(conj(rows_frame_step x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(cache_frame_eq x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra & Ca).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta & Ka).
destruct(initialized_dispatch_storage_key input ctxt initial k d _ a D Sd Da)as(base & BG & K).
pose proof(proj1 Ta)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in BG;injection BG as <-.
destruct(clear_layout bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb & Cb).
destruct(creation_destroy input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb & Kb & _).
destruct(Frame b c B Rb Cb)as(Rc & Cc).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(mark_created_layout c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv & Cv).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv & Pass & _).
destruct(Frame v e E Rv Cv)as(Re & Ce).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(created_key_keep c v _ _ _ _ _ _ Pass Kc))as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.

pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s a A Gs)as Ga.
assert(Clear:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b /\replay_extension a b bs tx msg).
{ refine((fun eff=>conj(proj1(proj1 eff))(proj2(proj2(proj2(proj2(proj2(proj1 eff))))))) (clear_effects input ctxt initial k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret
D Ma Sa Ga _ PL Before After ltac:(lia) BA ltac:(lia) Order Done _ _)).
- destruct Ra as(prior & (rn & State) & Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
- intros x y Mx Gx Lx Key Ev.
exact(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order Key Ev).
- intros x y r tab q Visit _ Gx Lx Sl T Key Ev.
exact(clear_delete boot head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
M0 Gx Lx PL Before After Out BA FL Sl T Key Visit Ev). }
destruct Clear as(Gb & Rb0).
pose proof(mark_created_catalog head c v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ca rv Mc Tc Arg Kc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b c B Gb) Mk)as Gv.
pose proof(creation_nonce_catalog head cell dir floor packet stop input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock (path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De)) Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run
L0 PL Out BA FL Nib OriginHead SP FB (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v e E Gv))as(Gf & ReplayE).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop f z F Gf)|].
refine(replay_trans s a z bs tx msg (replay_frame s a bs tx msg A) _).
refine(replay_trans a b z bs tx msg Rb0 _).
refine(replay_trans b c z bs tx msg (replay_frame b c bs tx msg B) _).
refine(replay_trans c v z bs tx msg (mark_created_replay c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc (proj1 Tv) Arg Mk) _).
exact(replay_trans v e z bs tx msg (replay_frame v e bs tx msg E)
(replay_trans e f z bs tx msg ReplayE(replay_frame f z bs tx msg F))).
Qed.
End Qz299c.

Module Qz299d.
Import Qz8e9 Qz927.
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
Import Qz1f0d Qz1f0c Qz1c13 Qz229a Qz2447 Qz26d2 Qz2617 Qz1f38 Qz21ab Qz20f7 Qz1c32 Qz1f1e Qz1f39 Qz21a8 Qz2151 Qz8b7 Qz3 Qz44f Qz184e Qz1a9 Qze50 Qzd52 Qzdf7 Qz5d5 Qz81 Qz54 Qz5 Qz12ab Qz1e Qz8f2 Qz159 Qz1c7.
Import Qz18 Qz299c Qz182c Qz184b Qz1631.
Import Qz27b5 Qz1321.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_catalog head cell dir floor packet stop input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->
storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->mapped a ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension a t bs tx msg.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old L0 PL Out BA FL Nib OriginHead SP FB Ga Ma.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws & item & L & Work & PW & Placed & LL & Ca & Gap & Ra).
destruct(cache_slot_below_block a ws bs item(proj1 Ca)Placed)as(Base & Span).
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
assert(Pre:replay_extension a en bs tx msg).
{ pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(H & _ & Max & _).
refine(layout_replay a en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay _ (N.le_refl _) Dom Byte _).
- unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H.
- intros q I;apply Outside.
pose proof(lookup_layout_below a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I).
change(w2n hp<=scratchStart)in Max;lia. }
enough(TracePost:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension en z bs tx msg).
{ split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t End (proj1 TracePost))|].
exact(replay_trans a en t bs tx msg Pre(replay_trans en z t bs tx msg (proj2 TracePost)(replay_frame z t bs tx msg End))). }
refine(trace_catalog head cell dir floor packet stop input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace L0 PL Out BA FL Nib OriginHead SP FB _).
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a en Ma Dom Byte _ _ _ Ga).
+ intros key [<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
Qed.
End Qz299d.

Module Qz299e.
Import Qz8e9 Qz927.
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
Import Qz242d Qz245d Qz2977 Qz26cf Qz2988 Qz243f Qz2447 Qz2663 Qz24c5 Qz21a8 Qz2c5 Qze50 Qz1c23 Qzf5e Qz8b8 Qz55 Qz1828 Qz1cf9 Qz1c7.
Import Qz2998 Qz299d Qz182c Qz184b Qz1631.
Import Qz2426 Qz26c6 Qz297d Qz23f3 Qz241f Qz2376 Qz2982 Qz23f8 Qz229a Qz2979 Qz297a Qz2438 Qz2983 Qz26c7 Qz2984 Qz2428 Qz2978 Qz297c Qz2617 Qz2353 Qz2421 Qz2987 Qz2530 Qz22eb Qz269e Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz450 Qz188f Qz188a Qz1386 Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz3d1 Qz8b1 Qz480 Qzd52 Qz473 Qz1be1 Qz41a Qz477 Qz18 Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz15af Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz3ca.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_open_catalog_case (head:S) cell dir floor packet limit (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit y /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_open_catalog head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
creation_launch_catalog_case head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_catalog_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Next. unfold creation_open_catalog_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
pose proof(guard_catalog head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz & Replay).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z y E Gz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit last y (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ Gz).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz299e.

Module Qz299f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2227 Qz1cfe Qz2351 Qz21e6 Qz2241 Qz2240 Qz21c1 Qz2226 Qz1b56 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz173 Qz63.
Import Qz2374 Qz1c1d Qz1c1e Qz1c22.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Import Qz2375.


Import Qz2388 Qz2389 Qz4f Qze3 Qze50 Qz159 Qz1.

Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).

Definition mapped_output_step:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached root h(panLang.Call(Some(None,None))f args)en ->
mapped x ->R x ->heap_ptr_at x hp ->w2n(heap_next hp size)<=w2n heap_limit ->
(w2n hp<=w2n heap_limit ->w2n hp+w2n size<=w2n(heap_next hp size)) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->has_word en k hp ->
Qz81.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.

Lemma output_quiet k size f args:fills_output k size f args=true ->evm_quiet_fn f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;
apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.

Lemma mapped_pair_from_output:mapped h ->mapped_output_step ->pair_rule root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call x(strlit "alloc")[panLang.Const size] b ls rt)by(exists vs;auto).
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
assert(Ent:Qz81.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as <- <-;contradiction].
- destruct(negb _)in Write;[injection Write as <- <-;contradiction|].
injection Write as <- <-;split;[reflexivity|].
match goal with |-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _) end.
refine(Step k size f args x hp en p l sh val z Fill AtC Mx Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(evm_free_sound(p,set_locals l(dec_clock en))(proj1 Men)
(quiet_callee en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill)) _ _ Body ex eq_refl). }
destruct Post as(-> & I).
exact(Tail mid _ last (reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write)) I Run Flow).
Qed.
End Output.
End Qz299f.

Module Qz29a0.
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
Import Qz21bf Qz262a Qz23b7 Qz23b0 Qz20f7 Qz21c2 Qz2243 Qz21bb Qz23b1 Qz2389 Qz2351 Qz2238 Qz1f39 Qz8b7 Qz1386 Qz44f Qzde Qz127b Qzd52 Qz18 Qz5 Qz63 Qz4f.
Import Qz296b Qz296a Qz182c Qz299f Qz290e Qz2ac Qz4a Qzd4 Qz159.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Context (head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Q:=(operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem creation_catalog_buffers h early second:
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
((copy_watch s x bs tx msg fence first ev rec watch /\
(Has x /\Q x) /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec).
Proof.
intros SP PL FL O BA FB M Steps;apply(mapped_pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit Mx (((W & (Lx & Qx) & Rest) & Bg) & Rx) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Visit)).
refine(conj(conj(conj Wz(conj(conj _ _)RestZ))BgZ)Rz).
- exact(fresh_creation_layout bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx).
- apply(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z Mz).
destruct Out as[Ptr EndU Al Span Keys Dom Byte Old _].
refine(world_catalog head start x z hp _ bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb
Mx Ptr EndU Al Span Dom Byte _ Before ltac:(lia) FL O BA FB _ _ _ Lx
(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Qx)).
+ intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+ intros;apply Old;lia.
+ destruct Lx as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H0 & _ & _ & BT & TF & FM & MT & FH & _) & _) & _).
pose proof(heap_fold x hp p Ptr H0)as ->;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct Lx as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H0 & _ & _ & BT & TF & FM & MT & FH & _) & _) & _).
pose proof(heap_fold x hp p Ptr H0)as ->;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Prefix.
End Qz29a0.

Module Qz29a1.
Import Qz8e9 Qz927.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bf Qz2375 Qz229a Qz2244 Qz2243 Qz2362 Qz21bb Qz2518 Qz2517 Qz22eb Qz2685 Qz2680 Qz222b Qz2238 Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz1197 Qz44f Qzde Qz23 Qzd52 Qz12bc Qz1c1d Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz11c8 Qz54 Qze3 Qz5 Qz1e Qz173.
Import Qz25c3 Qz25cb Qz184b Qz182c Qz21a8 Qz1631.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem create_account_catalog head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a:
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
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run PL O BA Low SP Nib OriginHead LayoutX Gx.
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
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(beacon_get_account input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T))).
destruct(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)
as(ws & it & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End Qz29a1.

Module Qz29a2.
Import Qz8e9 Qz927.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23b8 Qz21bf Qz23be Qz26c4 Qz23bd Qz2375 Qz290e Qz23bf Qz23b7 Qz21ab Qz20f7 Qz21c2 Qz2243 Qz21bb Qz2389 Qz2518 Qz22eb Qz2351 Qz2360 Qz269e Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz28f8 Qz1f39 Qz21a8 Qz2151 Qz8b7 Qzd4 Qz3 Qz17c Qz1197 Qz450 Qz3c9 Qz188a Qz44f Qz1a9 Qzde Qz127b Qz23 Qzd52 Qz1aff Qz1be1 Qz41a Qz1c1d Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz44e Qz5 Qz1e Qz63.
Import Qz296b Qz29a0 Qz29a1 Qz296d Qz184b Qz182c Qz1631.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_catalog_prefix head cell dir floor packet stop input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz2389.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target SP Nib OriginHead PL FL O BA FB Gs.
pose proof(operand_catalog_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Out:output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(address_frames_suffice s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor create_address_frame create2_address_frame).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start d frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity) At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(reached_keeps_key _ _ Cs frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(reached_keeps_key _ _ Cp frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as B.
unfold keccak_scratch_layout;rewrite A,B;exact Scratch.
}
pose proof(creation_catalog_buffers s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls))) Fr Gap Floor Before After start kb Layout head cell dir floor packet stop h early second SP PL FL O BA FB Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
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
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 ((Lx & Qx) & T);exact(conj(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(ShiftQ x z (proj1 D0) Qx))(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(HereQ pre(proj2 Lp)). }
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre (reached_root _ _) _ Run Flow).
2:{
split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(conj(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)(SeedQ h Mh (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\calls_here q f args).
{ destruct early;[exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(account_message s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0) Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(readable_create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
split.
2:{ exact(SeedQ z (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ Mh Visit))
(create_account_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body PL O BA FL SP Nib OriginHead (proj1 Lx0) (HereQ x (proj2 Lx0)))). }
destruct (proj1 Lx0) as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof I0 as((_ & ((_ & CC) & _) & _) & _).
pose proof Lz as((_ & ((Rz & Cz) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX (proj1 Lx0))|].
exact(SeedQ z (mapped_preserved _ _ _ _ Body Mx)
(setup_expand_catalog head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v (proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good (HereQ x (proj2 Lx0)))). }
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

Qed.
End Loss.
End Qz29a2.

Module Qz29a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ef9 Qz1f0c Qz20f7 Qz1f0e Qz1f39 Qz21a8 Qz8b7 Qz3 Qz17c Qz1 Qz1c21 Qz2ee Qz1a9 Qz480 Qzd52 Qz473 Qz1c1a Qz18 Qz2c Qz10 Qz15af Qze93 Qz81 Qz54 Qz55 Qz1576 Qz165f Qz5 Qzc Qz4f.
Import Qz182c Qz184b Qz107e.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_catalog_dispatch (head s u:S) op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let Q:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M K Fetch Call Step.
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
exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t (set_locals (locals s) z) Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t entry Fin Layout)as Qe.
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last u End).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry last Mz Dom Be Keys _ _ Qe).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (function_body guestFn_frame_exception,entry)(proj1 Mz) _ _ _ Exec);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia.
Qed.
End Qz29a3.

Module Qz29a4.
Import Qze2e.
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
Import Qz21bf Qz20b0 Qz238a Qz2375 Qz2376 Qz297e Qz297f Qz2980 Qz181e Qz2981 Qz21ad Qz235a Qz20f8 Qz2243 Qz21bb Qz2389 Qz252a Qz2515 Qz2351 Qz1f39 Qz21a8 Qz2352 Qz1649 Qz8b7 Qz3 Qz1c1f Qz188a Qz44f Qz1a9 Qz2c2 Qzde Qz8b1 Qz480 Qz1aac Qzd52 Qz473 Qz133e Qz1c1d Qzf45 Qze0 Qz18 Qz1da Qz2c Qz2ac Qz5d5 Qz15af Qze93 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz68.
Import Qz22eb.
Import Qz2353 Qz1374 Qz3d1.
Import Qz477 Qz182c Qz184b Qz29a2 Qz29a3 Qz1631.
Import Qz20fa Qz269b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_catalog_case (head:S) cell dir floor packet stop (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_catalog_dispatch cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
input_nibble_order start pl ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
creation_catalog_case head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_catalog_dispatch head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Ms ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->launch_flow result ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz68.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(creation_catalog_prefix s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root Path) PL FL O BA FB Gs). }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact(Catalog y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre y Y (Catalog pre None Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz68.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _ (Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz29a4.

Module Qz29a5.
Import Qz8e9 Qz927.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bf Qz238e Qz238d Qz229a Qz21ab Qz235a Qz20f7 Qz2244 Qz2243 Qz2362 Qz2530 Qz22eb Qz2685 Qz2680 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qze67 Qz5d5 Qz81 Qz8b8 Qz54 Qze3 Qz1828 Qz5 Qz1e Qz68.
Import Qz107e Qz25c3 Qz25cb Qz184b Qz182c Qz21a8 Qz1631 Qz2ac.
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

Theorem creation_sender_catalog head cell dir floor packet stop input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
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
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post PL O BA FL SP Nib OriginHead Gpre.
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
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
assert(Gg:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop g).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre g
_ (proj1(proj2 Frame))(proj1(proj2(proj2 Frame))) _ _ _ Gpre).
- change(mapped(state_frame pre));rewrite E;exact(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Site)).
- intros key _;unfold g;cbn[globals set_locals dec_clock];exact(f_equal (fun gs=>FLOOKUP gs key) (proj1 Frame)).
- unfold g;cbn[globals set_locals dec_clock];exact(f_equal (fun gs=>FLOOKUP gs (builder_index_name true)) (proj1 Frame)).
- intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;intuition lia|lia]. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z post eq_refl).
pose proof Le as((_ & ((R & _) & _) & (Ix & _) & _) & _).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(beacon_get_account input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P Gg PL Before ltac:(lia) O BA FL SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns Rt.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ Rt (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;intuition lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P Gg _ PL Before After O BA FL SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T))).
destruct Layout as(_ & _ & items & _ & _ & _ & _ & _ & _ & Seed).
destruct(R items Seed)as(prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End Qz29a5.

Module Qz29a6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz23f4 Qz238f Qz23f9 Qz235a Qz2243 Qz2362 Qz2351 Qz28f8 Qz1f39 Qz21a8 Qz8b7 Qz3 Qz1 Qz1c1f Qz188a Qzde Qzd52 Qz7 Qz18 Qz2ac Qz81 Qz54 Qz55 Qz6f5 Qzf86 Qzf0d Qz5 Qz68.
Import Qz296e Qz184b Qz182c Qz2978.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Theorem creation_warm_catalog (start x t:S) ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n log<=floor ->w2n log<=w2n arr+128 ->G x ->G t.
Proof.
intros a M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write Layout Low O Gx.
destruct(creation_site x ev rec 112 Fr Gap (proj1(proj2 Wa)) eq_refl)as(_ & _ & _ & _ & Cell).
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:Qz81.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z (set_locals (locals x)z) eq_refl).
exact(setup_warm_catalog head x z ev warm_args p l sh val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet limit
Before Low O ltac:(lia) M Fr (proj1(proj1(proj1 Cell))) Lx Enter Body (ex_intro _ ca(conj Arg Safe)) Gx).
Qed.
Definition catalog_warmed_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\
G w /\record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem reach_warm_catalog (start:S) kb (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_warming post last o ->w2n log<=floor ->w2n log<=w2n arr+128 ->G post ->catalog_warmed_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm Low O Gp.
destruct(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word in Kw;rewrite (discard_call_locals _ _ _ _ Call) in Kw;exact Kw).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _(conj _ Rest)))))))).
all:pose proof(storage_layout_frame start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
- exact(creation_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call
Lu0).
- exact(creation_warm_catalog start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Low O
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit post u Eq Gp)).
Qed.
End Loss.
End Qz29a6.

Module Qz29a7.
Import Qz8e9 Qz927.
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
Import Qz4f5 Qz21bf Qz2299 Qz2243 Qz2362 Qz2403 Qz1f39 Qzde Qz23 Qzdf7 Qz1c4d Qz55 Qz1828 Qzf0d.
Import Qz1c5b Qz2ef Qz1c6 Qz2409 Qz1736 Qz182c Qz2127 Qz256a Qz2402 Qz184b Qz1c32 Qz8d7 Qz8b7 Qz3 Qz1 Qz25c2 Qz450 Qz44f Qz1684 Qzd52 Qze2e Qz1c50 Qz18 Qz186f Qze7 Qz2ac Qz5d5 Qz64 Qz81 Qz54 Qzbfc Qz906 Qz203d Qze3 Qz5 Qzab5 Qz1e Qz1631.
Import Qz8b8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem resident_alive_catalog head cell dir floor packet stop input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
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
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->G en ->G z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held (owns & R & Own) Live Run G PL O BA Low SP Nib OriginHead Ge.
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
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning x bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en x _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries x bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
assert(Gy:G y).
{ refine(resident_catalog_optional bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
main sys (path_mapped _ _ _ _ M0 Sys) _ x y target _ At
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Ge)
Tk Bk eq_refl B).
intros x0 y0 rv AtW Gx Read0.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x0 D Hit)as(bs' & nib & BG & Nib0 & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_block_read x0 D Sys AtW)as Eq.
pose proof(reached_return_time _ _ _ _ AtW)as Cut;rewrite Read0 in Cut;cbn[snd]in Cut.
exact(beacon_read_witness input ctxt s0 k lower head x0 y0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D M0 Hit U P Gx PL Before ltac:(lia) O BA Low SP Nib0 (Nib nib(eq_trans(eq_sym Eq)Nib0)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib0)) Read0 ltac:(lia)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
lazymatch goal with |- G ?fin => apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last fin eq_refl) end.
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y last My Dom Byte _ _ _ Gy).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal (fun m=>m q)(f_equal fst Data)).
Qed.
End Qz29a7.

Module Qz29a8.
Import Qz8e9 Qz927.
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
Import Qz21bf Qz23fa Qz238f Qz2978 Qz21ab Qz235a Qz20f7 Qz2243 Qz2362 Qz2404 Qz26c8 Qz2680 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz1899 Qz188a Qz44f Qzde Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1e Qz68.
Import Qz184b Qz182c Qz29a6 Qz29a7 Qz1631.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_alive_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat v /\(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_alive_catalog input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
catalog_alive_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & LayoutX & Gw & _ & High & (owns & R & Own) & Run & Exit) PL O BA LowFloor SP Nib OriginHead.
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block w ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q (proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:setter_band en z ws bs).
{ exact(resident_alive_band ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
- apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z v eq_refl).
exact(resident_alive_catalog head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read PL O BA LowFloor SP Nib OriginHead
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Gw)).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qz29a8.

Module Qz29a9.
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
Import Qz2408 Qz2406 Qz238f Qz2979 Qz2407 Qz23c5 Qz2243 Qz269e Qz21c0 Qz1f39 Qz8b7 Qzd4 Qz1 Qzde Qz1b44 Qzd52 Qz18 Qze67 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5.
Import Qz23fa Qz182c Qz29a8 Qz297a Qz295e.
Import Qz222a Qz264a.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_deploy_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_deploy_catalog start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\Cat v /\reached after_sender post after_alive v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last /\refund_path v last /\rejection_tail v last ev) \/
catalog_deploy_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & Lv & Cv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Cv(conj At(conj Rec(conj Fields _)))))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
split.
{ exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))). }
split;[exact(refund_trans v final last (gas_refund_path v final ev Fr (conj G(conj D(conj B W))))(refund_same final last Exit))|].
refine(packet_reject_join v final last ev _ (packet_reject_frame _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(watch_refund orig v b t m f i ev cont a Frame Space Away v final G D B _
(conj Watch(refund_same v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[refund_frame_fields List.In]in *;tauto.
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path v u ev Fr Move) Lv)as StoredU.
assert(Cu:Cat u).
{ exact(refund_catalog head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(path_mapped _ _ _ _ M At) Cv (gas_refund_path v u ev Fr Move) ltac:(now rewrite(proj1 Move))). }
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End)))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz29a9.

Module Qz29aa.
Import Qz8e9 Qz927.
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
Import Qz21bf Qz2299 Qz21ab Qz20f7 Qz2243 Qz2362 Qz240b Qz2685 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz44f Qzde Qz23 Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qzbfc Qze3 Qzf0d Qz5 Qz1e.
Import Qz25cb Qz184b Qz182c Qz1631.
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

Theorem deploy_account_catalog head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
let Cat:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->Cat en ->
exists x last,Cat x /\reached (function_body guestFn_account_deployable) en deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored (owns & R & Own) Live Run Cat PL O BA LowFloor SP Nib OriginHead Ge.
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
assert(Cm:Cat mid).
{
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head e mid bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address lo target value
D M0 Sys At U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit en e eq_refl Ge) _ PL Before After O BA LowFloor SP Nib OriginHead Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))).
destruct Layout as(_ & _ & items & _ & _ & _ & _ & _ & _ & Seed).
pose proof Le as((_ & ((Rows & _) & _) & _) & _).
destruct(Rows items Seed)as(prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base]. }
exists x,last;split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit mid x eq_refl Cm)|].
refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(resident_getter_band input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top (proj1 Ix) Work Sponge Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
Qed.
End Qz29aa.

Module Qz29ab.
Import Qz8e9 Qz927.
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
Import Qz21bf Qz2408 Qz2406 Qz238f Qz297a Qz297b Qz240d Qz235a Qz2243 Qz2362 Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qzf0d Qz5 Qz1e Qz68.
Import Qz182c Qz184b Qz29a9 Qz29aa Qz1631.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_checked_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat x /\(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_checks_catalog input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
catalog_checked_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Stored & Cw & Rec & Fields & (owns & R & Own) & Run & Exit) PL O BA LowFloor SP Nib OriginHead.
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account_catalog head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Qz21a8.storage_layout_frame start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read PL O BA LowFloor SP Nib OriginHead
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Cw))
as(x & exit & Cx & SiteX & KeyX & Held & Lx & StoredX & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj Cx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qz29ab.

Module Qz29ac.
Import Qz8e9 Qz927 Qz1824.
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
Import Qz21bf Qz2408 Qz2406 Qz238f Qz2299 Qz297c Qz2414 Qz26ca Qz21ab Qz235a Qz20f7 Qz2243 Qz2362 Qz2418 Qz2680 Qz1f39 Qz241b Qz2151 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qzd52 Qz18 Qz1c4d Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1e Qz68.
Import Qz182c Qz184b Qz256a Qz29ab Qz2991 Qz1631.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_collision_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat z /\(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_collision_catalog input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
catalog_checked_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
catalog_collision_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Stored & CatX & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End) PL O BA LowFloor FB SP Nib OriginHead.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0 (proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>Cat u /\C u /\Hold u /\setter_band x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (Ca & I & H & Band & Keep).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit a b E Ca)|].
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by (split;[exact CatX|];exact(conj L(conj R(conj (fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Cm & Lm & Rm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(deploy_mark_band ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(resident_block_mark head m y bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first ca r
(path_mapped _ _ _ _ Mx Mark) Cm Kb Km Write)as Cy.
assert(Oy:Ok y)by (split;[exact Cy|];exact(conj Ly(conj(Res owns Rm)(conj (fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(Ca & La & Ra & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(root_paid_band ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(root_catalog head cell dir floor packet limit input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read PL O BA LowFloor FB SP Nib OriginHead Ca)as Cb.
exact(Move b exit Eb(conj Cb(conj Lb(conj(Held owns Ra)(conj (fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Cz & Lz & Rz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj Cz(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End)))))))))).
- pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia) High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qz29ac.

Module Qz29ad.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2420 Qz297d Qz2408 Qz2406 Qz238f Qz297a Qz2421 Qz2243 Qz22eb Qz269e Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qzde Qzd52 Qz18 Qz2ac Qz81 Qz54 Qze3 Qzf0d Qz5.
Import Qz182c Qz29ac Qz295e.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat en /\(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_catalog start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
catalog_nonce_entry start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Stored & Cp & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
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
destruct(gas_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path p en ev Fr G) Stored)as Storage.
pose proof(refund_catalog head p en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mp Cp
(gas_refund_path p en ev Fr G) ltac:(now rewrite(proj1 G)))as Ce.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj Storage(conj Ce(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End Qz29ad.

Module Qz29ae.
Import Qz8e9 Qz927.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bc Qz21bf Qz229a Qz24c5 Qz23b0 Qz240a Qz21ab Qz235a Qz2424 Qz20f7 Qz2244 Qz2243 Qz2362 Qz22eb Qz182f Qz240b Qz2685 Qz252f Qz2680 Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz188a Qz44f Qzde Qz23 Qzd52 Qz12bc Qz18 Qzdf7 Qz1c4d Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz1e Qz159 Qz68.
Import Qzd4 Qz4a Qz182c Qz1f3a Qz27c7 Qz184b Qz2990 Qz1631 Qz2ac.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Theorem catalog_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1e.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->Cat x ->
exists u last v,Cat u /\
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run PL O BA LowFloor FB SP Nib OriginHead CatX.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Key.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(created_key_reads g bs tx msg fence first addr Key (proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia) Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(key_facts_of_lookup g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get ltac:(lia) St RM Floor addr Kp Kb Addr). }
unshelve epose proof(nonce_to_commit x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
assert(Cu:Cat u).
{
pose proof Layout as(_ & _ & catalogItems & _ & _ & _ & _ & _ & _ & Seed).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _).
pose proof(Rows catalogItems Seed)as Rg.
destruct(row_transfer_tables g bs pl rows n bo arr tx log buf address msg fence first lo catalogItems Rg Ix Fields Links)as(Tables & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
pose proof(transfer_getter_catalog input ctxt s0 k head cell dir floor packet limit sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo catalogItems addr
D Sys Path U P Get (N.le_trans _ _ _ Time T) Floor Before After Tables Addr
(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode) Rg
PL O BA LowFloor SP Nib OriginHead (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit x g E CatX))as Gz.
destruct Out as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
pose proof(proj1 Iy)as RM.
pose proof RM as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MT & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(runtime_world head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(mapped_preserved _ _ _ _ Get (path_mapped _ _ _ _ M Visit)) Ptr EndU Al Growth Dom Byte _ Before ltac:(lia) LowFloor O BA FB _ _ _ RM Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
enough(Band:setter_band g z ws bs)by exact(Band q0 ltac:(lia) High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get (N.le_trans _ _ _ Time T) Work Floor addr Kp Kb Addr Low Top (proj1(proj1 Ix))).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
exists u,last,v;split;[exact Cu|].
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qz29ae.

Module Qz29af.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cfd Qz3c9 Qz1aff Qz4a Qzde Qz188a Qz1895 Qzd4.
Import Parameters.
Import Qz295f Qz222a Qz21bf Qz1b44 Qz2243 Qz21bb Qzf21 Qz2064 Qz269e Qz1576 Qz8b7 Qzdde.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2960 Qz200d Qz27cc Qz184b Qz1303 Qz1899 Qze93 Qz8b1 Qz12ab Qz2109 Qz1765 Qzd7b Qz6f5 Qz1848 Qzf0c.

Lemma nonce_rejoin (origin u t:S) bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:
let builder:=BuilderKeyBuffer buf in
frame_record ev ->w2n rec+104<=w2n ev ->
paid_context origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first ->
executing_stack_state t ev rec ->
(forall q,scratchStart<=w2n q ->memory t q=memory u q) ->
message_warm_order t msg ->replay_extension u t bs tx msg ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros builder Fr Gap Live (Tables & _) St High Order Re.
pose proof(executing_stack_floor t ev rec St)as Lo.
pose proof(paid_context_joint origin u bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Lo Gap Live)as Joint.
destruct(Re(joint_to_reads u bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Keep).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Lo Gap (proj1 St) _).
destruct Live as((_ & (_ & aa & ak & _ & _ & A & B) & _) & _).
assert(E:forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell u ev i).
{ intros i I;apply High;destruct Fr as(L & H & _);change scratchEnd with 2965299200 in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_message_links;unfold load_table in *;unfold gas_cell in E,Keep;split;rewrite E,Keep by auto;assumption.
Qed.

Lemma rejection_head (pre t:S) bs pl rows n bo arr tx log builder msg fence first ev rec:
executing_stack_state pre ev rec ->
read_head bs pl rows n bo arr tx log builder msg fence first pre ->
rejection_tail pre t ev ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros St (Tables & c & r & aa & ak & Fr & Low & Gap & (E & R & _) & Linked) Tail.
pose proof(proj1 St)as(E0 & R0 & _);unfold active_child in *.
rewrite E0 in E;injection E as <-;rewrite R0 in R;injection R as <-.
pose proof(rejection_access pre t ev rec 168 bs tx msg fence first Fr Gap St (or_introl eq_refl) Tail)as(A & New & Path).
pose proof(proj1(rejection_access pre t ev rec 176 bs tx msg fence first Fr Gap St (or_intror eq_refl) Tail))as B.
destruct(refund_read_frame pre t Path)as(D & Byte & K).
pose proof(refund_below_scratch pre t Path)as Keep.
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(lookup_handles_heap_words pre t _ _ _ _ _ _ _ _ _ _ _ _ Tables Keys D Byte Keep).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj (proj1 New) _)))).
exact(linked_driver_heap_words pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i [->| ->];assumption)).
Qed.
End Qz29af.

Module Qz29b0.
Import Qz8e9 Qz927.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21de Qz2373 Qz238f Qz2983 Qz2617 Qz2618 Qz24c5 Qz2421 Qz2985 Qz2986 Qz1cfe Qz2243 Qz2531 Qz22eb Qz182f Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qzde Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2.
Import Qz182c Qz184b Qz29ad Qz29ae Qz27c9 Qz1631.
Import Qz2064 Qz29af.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,Cat after /\ read_head bs pl rows n bo arr tx log builder msg fence first after /\
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_catalog_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
catalog_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
exists hit,catalog_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Ce & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End) L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(catalog_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia) BA ltac:(lia) FB SP Nib OriginHead Ce)
as(u & t & v & Cu & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t /\replay_extension u t bs tx msg).
{ refine(transfer_commit_replay input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v
D M0 (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)) Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_ & _ & items & _ & _ & _ & _ & _ & _ & (prior & (rn & State) & Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct & Reads).
exists hit,u,after,stop,addr;split.
{ exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(read_frame bs pl rows n bo arr tx log builder msg fence first t after E
(nonce_rejoin s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High (proj1(proj1(proj2 Ct))) Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split;[exact(storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1cfe.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qz29b0.

Module Qz29b1.
Import Qze2e.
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
Import Qz21bf Qz20b0 Qz238a Qz2375 Qz2376 Qz297e Qz297f Qz2980 Qz181e Qz2981 Qz21ad Qz235a Qz20f8 Qz2243 Qz21bb Qz2389 Qz252a Qz2515 Qz2351 Qz1f39 Qz21a8 Qz2352 Qz1649 Qz8b7 Qz3 Qz1c1f Qz188a Qz44f Qz1a9 Qz2c2 Qzde Qz8b1 Qz480 Qz1aac Qzd52 Qz473 Qz133e Qz1c1d Qzf45 Qze0 Qz18 Qz1da Qz2c Qz2ac Qz5d5 Qz15af Qze93 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz68.
Import Qz22eb.
Import Qz2353 Qz1374 Qz3d1.
Import Qz477 Qz182c Qz184b Qz29a2 Qz29a3 Qz1631.
Import Qz20fa Qz269b.
Import Qz2064 Qz295f Qz2953.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_read_case (head:S) cell dir floor packet stop (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y.

Theorem creation_dispatch_reads cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
input_nibble_order start pl ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
creation_read_case head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_dispatch_reads s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->launch_flow result ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz68.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(creation_catalog_prefix s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root Path) PL FL O BA FB Gs). }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & _).
pose proof(paid_context_joint s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exact(conj(proj1 Jy)(proj1(proj2 Jy))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
pose proof(paid_context_joint s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
exact(read_frame bs pl rows n bo arr tx log builder msg fence first pre y Y (conj(proj1 J)(proj1(proj2 J)))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz68.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _ (Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz29b1.

Module Qz29b2.
Import Qz8e9 Qz927.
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
Import Qz2426 Qz26c6 Qz297d Qz23f3 Qz241f Qz2376 Qz2982 Qz23f8 Qz229a Qz2979 Qz297a Qz2438 Qz2983 Qz26c7 Qz2984 Qz2428 Qz2978 Qz297c Qz2617 Qz2353 Qz2421 Qz2987 Qz2530 Qz22eb Qz269e Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz450 Qz188f Qz188a Qz1386 Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz3d1 Qz8b1 Qz480 Qzd52 Qz473 Qz1be1 Qz41a Qz477 Qz18 Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz15af Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz3ca.
Import Qz182c Qz299e Qz29a4 Qz29a5 Qz29a6 Qz29a8 Qz29a9 Qz29ab Qz29ac Qz29ad Qz29b0 Qz295e Qz17c Qz107e Qz1051 Qz1631.
Import Qz2064 Qz29af Qz2960 Qz264a Qz264c Qz29b1.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_open_read_case (head:S) cell dir floor packet limit (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first after ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y.

Theorem creation_read_warm head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->creation_open_read_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_read_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold creation_read_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit) Gpre.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
pose proof(creation_sender_catalog s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_packet _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exact(rejection_reads s _ y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep LivePost
(creation_packet_exit u en mid y _ last ev r Me F Out Exit Reject)).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(contract_allocation h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
pose proof(reach_alive_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(reach_warm_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Warm ltac:(lia) ltac:(lia) Gpost) PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead)as Alive.
destruct(reach_deploy_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Gv & ToV & Rec & Handles & Reject & Path & TailR)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exact(rejection_reads s v y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Lv
(creation_packet_exit u en mid y v last ev r Me F Out Exit TailR)). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(reach_checks_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead)as Checks.
pose proof(reach_collision_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia) BA ltac:(lia) FB SP Nib OriginHead)as Collision.
pose proof(reach_nonce_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(reach_catalog_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)
as(hit & entry & after & stop & sender & Gaft & ReadA & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exact(rejection_head after y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec St ReadA
(creation_packet_exit u en mid y after last ev r Me F Out Exit
(packet_reject_join after stop last ev (collision_packet after stop ev o Ma Flow RunA)
(packet_reject_frame _ _ _ Final)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step ReadA Gaft).
+ intros l L;rewrite Hi,Slots,(Fields 88 (or_intror eq_refl))in L by lia;exact(log_between_switch _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
* unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links s after ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q0 ([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End Qz29b2.

Module Qz29b3.
Import Qz8e9 Qz927.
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
Import Qz242d Qz245d Qz2977 Qz26cf Qz2988 Qz243f Qz2447 Qz2663 Qz24c5 Qz21a8 Qz2c5 Qze50 Qz1c23 Qzf5e Qz8b8 Qz55 Qz1828 Qz1cf9 Qz1c7.
Import Qz2998 Qz299d Qz182c Qz184b Qz1631.
Import Qz2426 Qz26c6 Qz297d Qz23f3 Qz241f Qz2376 Qz2982 Qz23f8 Qz229a Qz2979 Qz297a Qz2438 Qz2983 Qz26c7 Qz2984 Qz2428 Qz2978 Qz297c Qz2617 Qz2353 Qz2421 Qz2987 Qz2530 Qz22eb Qz269e Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz450 Qz188f Qz188a Qz1386 Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qz3d1 Qz8b1 Qz480 Qzd52 Qz473 Qz1be1 Qz41a Qz477 Qz18 Qzdf7 Qz1374 Qz2c Qz2ac Qz5d5 Qz15af Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz3ca.
Import Qz2064 Qz29b2 Qz2912 Qz2109 Qze93.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_read_case (head:S) cell dir floor packet stop (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
gas_cell z m 152=gas_cell z ev 168 ->gas_cell z m 160=gas_cell z ev 176 ->
(exists e c,startup_stack last e c) ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first last.

Theorem creation_open_reads head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
(exists e c,startup_stack t e c) ->
creation_launch_read_case head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_read_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold creation_open_read_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ra Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
pose proof(guard_catalog head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz & Replay).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
pose proof(guard_reads a z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec
Ra (proj1(proj1 Stack)) (proj1 Tz) Ready Fr Lo Gap Hi (proj1(proj1(proj2 Gz))) Replay)as Rz.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
exact(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z y E Rz). }
apply(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first last y (eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold gas_cell;rewrite (Hi (ev+n2w 168)%w) by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold gas_cell;rewrite (Hi (ev+n2w 176)%w) by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];[|congruence].
destruct Post as(e & c & S0).
exists e,c;exact(startup_stack_frame_eq t last e c (eq_sym(eq_trans (End w Ret)(eq_trans Back Exit))) S0). }
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz29b3.

Module Qz29b4.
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
Import Qzd4 Qz3 Qz1 Qzf2 Qz4a Qz2c2 Qzde Qz18 Qzdbc Qz2c4 Qze91 Qze86 Qz49e Qze43 Qz5 Qz159 Qz63.
Import Qz60f Qz1b62 Qz172f Qz172e Qz4eb.
Import Qz81 Qzd81 Qz1b61 Qz284b Qz6f5 Qzd7b Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Lemma creation_open_handles input ctxt s0 k (s opened entry:S) m ev child cr aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0)(function_body guestFn_frame_open)s ->
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->has_word s(strlit "msg")m ->has_word s(strlit "kind")(n2w 2) ->
gas_cell s m 152=panSem.Word aa ->gas_cell s m 160=panSem.Word ak ->
w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
frame_record child ->w2n cr+104<=w2n child ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
gas_cell entry child 168=panSem.Word aa /\gas_cell entry child 176=panSem.Word ak.
Proof.
intros D Site M (hp & fp & sp & (Hp & Fp & Sp) & Ord) Ev Ptr Room Msg Kind AA AK BA BK Open Fr Gap Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:arena_pointers s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
pose proof(returned_frame_open_length s opened ev m fp m _ _ M Ev Msg Fp Ptr Low (or_intror(N.le_refl _)) Room (load_cell_word s m 120) Open)as CodeRoom.
assert(LA:load_table(memory s)m 152=aa)by(unfold load_table;unfold gas_cell in AA;rewrite AA;reflexivity).
assert(LK:load_table(memory s)m 160=ak)by(unfold load_table;unfold gas_cell in AK;rewrite AK;reflexivity).
destruct(older_opened_snapshots input ctxt s0 k s opened m (n2w 2) (ValWord child) hp fp m D Site Kind Msg P Ord (N.le_refl _) Room CodeRoom
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Open)as(c & [= <-] & _ & (CA & CK) & _ & _).
assert(Above:forall i,i=168 \/i=176 ->gas_cell entry child i=gas_cell opened child i).
{ intros i I;apply Keep;intros(j & J & Eq);apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Above by auto;rewrite !load_cell_word,CA,CK,LA,LK;auto.
Qed.
End Qz29b4.

Module Qz29b5.
Import Qz8e9 Qz927.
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
Import Qz2373 Qz229a Qz2458 Qz2617 Qz2618 Qz24c5 Qz26c0 Qz26bd Qz23e6 Qz26bc Qz22eb Qz182f Qz1f39 Qz26be Qz8b7 Qzd4 Qz3 Qz60f Qz1218 Qz150a Qz172e Qz44f Qz4a Qzde Qz8b1 Qz23 Qzd52 Qz3de Qz18 Qz186f Qz2ac Qz5d5 Qz1ec9 Qze1 Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e.
Import Qz2963 Qz2993 Qz2994 Qz2996 Qz182c Qz184b Qz2951 Qz1631 Qz21ad.
Import Qz1848 Qz2965 Qz2968 Qz2967.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma creation_child_reads head cell dir floor packet stop parent sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
active_child origin parent ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->input_floor_before start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->
beacon_reads entry bs tx msg ->paid_read_heap pre bs pl rows n bo arr tx log builder msg fence first final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Gentry Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_read_start pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(transfer_switch_catalog head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Layout Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key) Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(paid_prologue_reads pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ Low
(paid_read_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E (conj Init Reads)) Body Flow Cut _).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(proj2(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz29b5.

Module Qz29b6.
Import Qz8e9 Qz927.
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
Import Qz2373 Qz26cd Qz26ce Qz2450 Qz2989 Qz2451 Qz2452 Qz244f Qz2618 Qz21ab Qz21ad Qz20f7 Qz26ba Qz2534 Qz182f Qz2680 Qz26b9 Qz2151 Qz17c Qzdbc Qz15af Qz54 Qz159 Qz63.
Import Qz229a Qz242d Qz245d Qz2977 Qz26cf Qz2988 Qz243f Qz2447 Qz2663 Qz2617 Qz24c5 Qz2353 Qz22eb Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz188a Qz44f Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz3d1 Qz1c23 Qzd52 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qzf5e Qz81 Qz8b8 Qz55 Qze3 Qz1828 Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2 Qz1c7.
Import Qz23 Qz298a Qz182c Qz2951 Qz2997 Qz1631 Qz1576 Qz107e.
Import Qz29b3 Qz29b4 Qz2912 Qz29b5 Qz2975 Qz2965 Qz284b Qz2520 Qz184b Qz27b5 Qz1321 Qz8b1 Qz1b61 Qzd7b Qz6f5 Qz3de.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst guest_table.
Theorem creation_launch_reads head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->input_floor_before boot pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_launch_read_case head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _) L0 PL Out BA FL Nib OriginHead Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_read_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior) AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Qz298a.creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Ge0:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) _ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(run_keeps_key key opening_calls _ (function_body guestFn_frame_open,op) (proj1 Mop) _ _ _ Open);
destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(run_keeps_key (builder_index_name true) opening_calls _ (function_body guestFn_frame_open,op) (proj1 Mop) _ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(head_linked z bs pl rows n bo arr tx log builder msg fence first ev ReadZ Ez)as(aa & ak & Linked).
destruct(linked_warm_bound z bs pl rows n bo arr tx log builder msg fence first ev aa ak Linked)as(BA0 & BK0).
destruct(creation_open_handles input ctxt s0 k op opened entry m ev child cr (load_table(memory z)ev 168) (load_table(memory z)ev 176) D
(reached_trans _ _ _ _ _ _ Site Path) Mop ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Ptr) Bound Msg Tag
ltac:(unfold gas_cell;rewrite Me;exact(eq_trans AA(load_cell_word z ev 168)))
ltac:(unfold gas_cell;rewrite Me;exact(eq_trans AK(load_cell_word z ev 176)))
BA0 BK0 Open Fc Gap Other)as(AddrA & AddrK).
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Root (or_introl eq_refl))as Emp.
destruct(paid_start_debit input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call)
as(Ef & Cf & _ & KeepF).
assert(Reads:replay_extension z entry bs tx msg).
{ destruct(proj1 Tbl)as(p & old0 & fresh0 & warm0 & Lay).
pose proof(proj1 Lay)as Ptr0;unfold heap_ptr_at in Ptr0,H;rewrite H in Ptr0;injection Ptr0 as <-.
refine(layout_replay z entry bs pl rows n bo arr tx log builder msg fence first hp hp old0 fresh0 warm0 Lay (Hp hp H)
(N.le_refl _) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) _).
intros q I;apply Lower;pose proof(lookup_layout_below z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I);lia. }
pose proof(creation_child_reads z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead Input FP FB Ge0 (proj1(Reads(head_reads z bs pl rows n bo arr tx log builder msg fence first ReadZ))))as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(L:forall i,i=168 \/i=176 ->gas_cell last child i=gas_cell entry child i).
{ intros i I;destruct(handle_outside_handler child cr i Fc Gap I)as(Away & Hi).
unfold gas_cell;rewrite(f_equal fst End:memory last=memory final).
apply KeepF;first[lia|now right|left;right;exists i;auto|exact Away]. }
refine(paid_rejoin z last bs pl rows n bo arr tx log builder msg fence first ev child cr _
(proj1(proj1(proj2 Gz))) (proj2(proj2 Linked)) _ _ Fc Bottom Gap
(eq_trans(L 168 (or_introl eq_refl))AddrA)(eq_trans(L 176 (or_intror eq_refl))AddrK)Post).
- refine(paid_read_data z bs pl rows n bo arr tx log builder msg fence first final last End _ _ Final).
+ rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
+ rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- unfold active_child;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
Qed.
End Qz29b6.

Module Qz29b7.
Import Qze2e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz266b Qz28c0 Qz28c7 Qz2092 Qz28df Qz28cd Qz28ce Qz28cb Qz28ca Qz205f Qz1f39 Qz1f4d Qz3 Qz450 Qz138d Qz44f Qz1b3 Qz1b4 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz5d5 Qz10 Qz81 Qz6f6 Qze3 Qz5 Qz1e Qzc Qz8f2 Qz1631 Qz63.
Import Qz8b7 Qz2064 Qz289f Qz28e2.
Import Qz2ac Qz28e3 Qz2911 Qzdf7 Qz1b9.
Import Qz2950 Qz1736.
Import Qz20fa Qz20f8 Qz20b0 Qz2951 Qz21a8 Qz2962 Qz181e Qz2515 Qz133e Qz1b65 Qz22de Qz3d1 Qz159 Qz54 Qz1a9 Qz2e5 Qz1b0.
Import Qz184b Qz2976 Qz21ae Qz21ad Qz2109 Qz182c.
Import Qz29b6 Qz29b3 Qz29b2 Qz29b1 Qz15af.
Import Qz1be6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).


Lemma launch_boundary_reads input ctxt s0 k lower sys cut x y kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
storage_key_order bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->input_floor_before start pl ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->past_meter head cut ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
reserved_full_head start y bs tx msg fence first ->banked_buffer_head start y ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
switch_writer after_destruct_reads (dec_clock x)y j ->
(cleanup_step (dec_clock x)y j ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y) ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Sep Bank Run W Case Rest.
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Ma.
destruct(switch_launch (dec_clock x)y j Ma Run W Case)as[Finish|(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End)].
{ exact(Rest Finish). }
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:layout_funding start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
all:apply(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first u y End).
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)as J.
pose proof(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n sponge_frontier<=w2n bs)by lia.
refine(creation_dispatch_reads cell dir floor packet stop (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
L H SP PL ltac:(lia) ltac:(lia) BA Bo Nib
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G) _).
refine(creation_read_warm head cell dir floor packet stop (w2n b) input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Sys Path) SP Bo _).
refine(creation_open_reads head cell dir floor packet stop (w2n b) input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Sys Path) SP Bo
(ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y u ev rec (eq_sym End) St))) _).
refine(creation_launch_reads head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Sys Path) Input Pl Bo).
destruct J as(_ & (c & r & a & d & Fr & Lo & Gap & Stack & _) & _).
exists c,r;auto. }
2:{
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
exact(paid_dispatch_head_reads cell dir floor packet stop (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path (reached_trans _ _ _ _ _ _ Iter Site) Time Fund ltac:(lia) KeyGap Paid Fetch Call After B
(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)
SP eq_refl PL O BA Low Nib Input Pl Bo
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)
(ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y u ev rec (eq_sym End) St)))). }
destruct Bank as(ev & rec & tail & root & stack & ((E & R & _) & _) & Nest & Spill & _).
destruct(proj2 Sep ev rec tail(conj E(conj R Spill)))as(owns & (hp & _ & _ & _ & Ptr & Al & Cap & _) & _).
assert(Hp:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);rewrite <-End;exact Ptr).
exact(quiet_dispatch_reads (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path (reached_trans _ _ _ _ _ _ Iter Site) Time Fund ltac:(lia) KeyGap Quiet Fetch Call After B
(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) SP
(ex_intro _ hp(conj Hp(conj Al Cap))) PL Input).
Qed.
End Switch.
End Qz29b7.

Module Qz29b8.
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

Import Qz28cc Qz253f Qz292b Qz292a Qz184b Qz1f4d Qz18 Qzd4 Qzde Qz4f Qz188a Qz15af Qz1be6 Qz1b65 Qz189f Qz292c Qz20a8 Qz54 Qz1899 Qz46c.

Import Qz292d Qz28e6 Qz188e Qz292e Qz1597.
Definition resumed_payload (s t:S):Prop:=
forall child rec p r tail,current_chain s child rec ((p,r)::tail) ->
startup_stack t p r /\ bank_excludes_record t p r /\full_packet t p r /\tail_full t tail /\
exists l,bank_placement t p r l /\gas_cell t p 88=panSem.Word l.

Lemma return_partition (start s en z t:S) child top ev rec tail bs tx msg fence first hp:
reserved_full_head start s bs tx msg fence first ->
resumed_payload s t ->
current_chain s child top ((ev,rec)::tail) ->epilogue_protected s en ->
readable_launcher bs tx msg fence first s ->ordered_head s ->heap_ptr_at s hp ->
w2n msg+176<=scratchStart ->mapped z ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
saved_exit en z ev rec bs tx msg fence first ->
(return_view z ev rec ->return_origin s z ev hp) ->packet_state t ev rec tail.
Proof.
intros (((c & r & frames & root & stack & Live & Nest & Ch & _) & X) & CR)
Next Current (High & _) Read Old Hp Low M End Exit Origin.
destruct(Next child top ev rec tail Current)as(New & Ex & Full & Tail & l & Place & Slot).
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold active_child in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(chain_determined s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((old & _ & (_ & Tl & _) & _) & _).
pose proof(parked_below s c r _ bs tx msg fence first hp Current Read (CR c r _ Current) Hp)as Below.
inversion Nest as[|root' stack0 p' pr' tl ch rc NP Frc BelowC Gapc];subst.
destruct(nested_frame_geometry _ _ _ NP)as((Fr & Gap & _) & _).
pose proof(proj1 Frc)as Bottom.
assert(St:driver_stack_placed t).
{ exists ev,rec;refine(conj Fr(conj _ (conj Gap New)));lia. }
destruct(saved_exit_suffix en z t ev rec bs tx msg fence first Low M St End Exit)as((_ & Obs & _) & _).
assert(Post:forall a,return_observed ev rec a ->memory t a=memory z a).
{ intros a Watch.
destruct End as[F|(h & u & H & Run & U)].
- now rewrite(f_equal (@memory 64 _) F:memory t=memory z).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(L:startup_stack u ev rec)by(change(startup_stack(state_frame u)ev rec);now rewrite <-U).
rewrite(f_equal (@memory 64 _) U:memory t=memory u),<-(f_equal (@memory 64 _) H:memory h=memory z).
exact(proj2(proj2(catch_observed h u ev rec Mh Fr Gap L Run)) a Watch). }
specialize(Origin(ex_intro _ t(ex_intro _ l(conj Full(conj Slot(conj Place Post)))))).
split;[exact Full|split;[exact Tail|]].
refine(ordered_active_sep t ev rec tail _ Full Tail).
refine(ordered_advance s t ev rec tail hp (proj1(proj1(Old c r _ Current))) _ _ _).
- intros p q I;exact(Below p q(or_intror I)).
- intros p q I.
destruct(nested_records_above _ _ _ _ _ NP p q I)as(Above & Fp).
refine(parked_allocations_high s t ev p q _ Fp Above (Tl p q(or_intror I))).
intros a A;rewrite Obs;[apply High;change(w2n heap_limit)with scratchStart;lia|].
split;[now right|intro Bad;subst a;rewrite frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia].
- intros b len Alloc;apply Origin.
exact(proj1(packet_header_band_back z t ev rec Fr Full (fun a W=>Post a(or_introl W))) b len Alloc).
Qed.
End Qz29b8.

Module Qz29b9.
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
Import SourceSemantics.
Import Qze6b Qz2548 Qz4c4 Qzd4 Qz3 Qz4a Qzde Qz8b1 Qz473 Qz7 Qz18 Qz4b7 Qze6f Qze93 Qz81 Qz71b Qze66 Qz5 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1597.

Definition resumed_slots (s t:S) ev:Prop:=
(forall i,i=8 \/ i=88 \/ i=232 ->gas_cell t ev i=gas_cell s ev i) /\
exists sp cap,gas_cell t ev 16=panSem.Word sp /\gas_cell t ev 232=panSem.Word cap /\w2n sp<=w2n cap.

Lemma push_slots (s t:S) ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->parent_push_fits s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
(exists rv,r=Some(panSem.Return rv)) /\globals t=globals s /\resumed_slots s t ev.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top) Fit Width Run Flow.
unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(Full & _);lia. }
destruct(room_push_bank_fields s t ev base sp cap fp top rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit) Low Gap Hi Lo Floor Ordered Top Width Run)as(G & _).
split;[now exists rv|split;[exact G|split]].
- intros i I;unfold gas_cell;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ unfold outside_interval;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in *;change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]];discriminate Eq.
- destruct(room_push_placed s t ev base sp cap fp top rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit) Low Gap Hi Lo Floor Ordered Top Width Run)
as(b & h & c & _ & _ & _ & H & C & L & _).
exists h,c;auto.
Qed.

Lemma discard_push_slots (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
parent_push_fits s ev ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
r=None /\globals t=globals s /\resumed_slots s t ev.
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
split;[reflexivity|exact(proj2(push_slots en z ev _ M Fr Ev Stack Bank Width Body Logic.I))].
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv & Bad) & _);discriminate Bad.
Qed.
End Qz29b9.

Module Qz29ba.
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
Import panSem.
Import lemmas.
Import SourceSemantics Parameters.
Import asm.
Import alignment.
Import ffi.
Import Qz1597 Qz188e Qzd4 Qz1893 Qz188f Qz195a Qz4a Qz3d1 Qz8b1 Qz18 Qz1374 Qz1b67 Qz188c Qz5d5 Qz1b66 Qz2068 Qze93 Qz5 Qz1e Qz3b9 Qz1958.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma resume_packet {F}(start s y:state 64 F) lower ev rec parent prev rest:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock s ->clock y<=clock s ->
packet_full_head start s ->current_chain s ev rec ((parent,prev)::rest) ->
observed_equal s y parent prev ->
startup_stack y parent prev ->bank_excludes_record y parent prev ->
packet_state y parent prev rest ->
(exists l,bank_placement y parent prev l /\gas_cell y parent 88=panSem.Word l) ->
packet_full_head start y.
Proof.
intros M Base U0 P0 Low Clk ((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & L & PB) & X)
Chain Obs St Ex Packet (l & Place & Slot).
assert(U:unpaired_releases_from Qz1e.entry_call start(lower+1)).
{ intros p s0 f args b ls sh Ok At C Q Time;exact(U0 p s0 f args b ls sh Ok At C Q ltac:(lia)). }
assert(P:saved_pair_words Qz1e.entry_call start(lower+1)).
{ intros tag a scratch frame At Time;exact(P0 tag a scratch frame At ltac:(lia)). }
pose proof St as(Act & Cur & _).
destruct(X ev rec _ Chain)as((old & _ & (_ & Tl & _) & _) & _ & _ & Parked).
destruct Chain as(E & R & Chain).
unfold active_child in E,Ec;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst frames.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_ & V & _);unfold gas_cell in *;congruence. }
subst p1.
destruct(nested_frame_geometry _ _ _ NP)as((FrP & GapP & _) & _).
assert(Obs16:forall i,List.In i[16;48;56] ->gas_cell y prev i=gas_cell s prev i).
{ intros i I;unfold gas_cell;apply Obs;apply(band_observes_link parent prev prev i GapP(or_introl eq_refl));
[destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(executing_resumed_parent start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(preserve_driver_chains start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY & LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro Collision;subst a;rewrite frame_slot_offset in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in *;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(parked_banks_observed s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_ & Ok);exact Ok. }
split.
- exists parent,prev,rest,root,stack0.
exact(conj(conj St(conj Ex Rec))(conj NP(conj SpY(conj LY PBy)))).
- intros q v tail (Q & V & Ch).
unfold active_child in Q,Act;rewrite Act in Q;injection Q as <-;rewrite Cur in V;injection V as <-.
pose proof(chain_determined _ _ _ _ Ch _ SpY)as Eq1;injection Eq1 as ->.
split;[exists l;exact(conj(conj St(conj Ex Rec))(conj Packet(conj Place Slot)))|].
exact(parked_packets_frame s y root stack0 parent prev rest NP (fun p b I=>Tl p b(or_intror I)) Parked High).
Qed.
End Qz29ba.

Module Qz29bb.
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

Import Qz1597 Qz188e Qz27f5 Qz2512 Qz1736 Qz182c Qz184b Qz29ba Qz253f Qz21f7 Qz1f4d Qzd4 Qz46c Qz325 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz3d1 Qzd52 Qzf Qz18 Qz1b67 Qz188c Qz5d5 Qz15af Qze93 Qz54 Qz5 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz29b9 Qz2540 Qz2548 Qzf2 Qz1884 Qz17c Qz2048 Qz1881 Qz2c2 Qz8b1 Qzde Qz3b9 Qz189f Qz6f5.

Lemma resumed_stack_shape (start x en z:S) child rec parent prev kind message rest rv bs pl rows n bo arr tx log buf msg fence first:
packet_full_head start x ->return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en ->
return_bank en parent prev ->
mapped en ->evaluate(Qz325.finish_body,en)=(Some(panSem.Return rv),z) ->
active_child z parent ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
w2n(load_table(memory x)rec 48)<=w2n prev ->resumed_slots en z parent ->
startup_stack z parent prev /\bank_excludes_record z parent prev /\
exists l,bank_placement z parent prev l /\gas_cell z parent 88=panSem.Word l.
Proof.
intros (_ & All) (Chain & Link & NZ & Fc & Lo & Gap & Above & Fr & Room & Act & Cur & EnLink)
(High & Keys & _) (_ & e & q & p & r & tag & m & (Ev & R & (ew & Empty) & _) & L & _ &
(base & old & cap & B & _ & C & _ & Limit & Bottom & End) & _)
(_ & Apart) M Run A Rc Mark (Keep & sp & cap' & H & Cp & Size).
unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-;rewrite Cur in R;injection R as <-.
destruct L as(Eq & _);rewrite(proj1 EnLink)in Eq;injection Eq as <-.
rewrite Keep,C in Cp by auto;injection Cp as <-.
destruct(All child rec _ Chain)as((l0 & ((_ & _ & a & b & E & D & _ & _ & _ & Tag) & _) ) & (l & Place & Slot) & _).
unfold active_child in E;rewrite (proj1 Chain) in E;injection E as <-;rewrite (proj1(proj2 Chain))in D;injection D as <-.
destruct Tag as[Bad|Valid];[rewrite(proj1(proj2(proj2 Link)))in Bad;injection Bad as Eq;contradiction|].
destruct(saved_words_valid _ _ Valid)as(_ & _ & Low & Ordered & _).
destruct(finish_frame_ptr en z rec rv (proj1 M) Cur Run)as(Fp & Top).
assert(Word:forall i,i<=56 ->load_table(memory en)rec i=load_table(memory x)rec i).
{ intros i Sm;unfold load_table;rewrite High;[reflexivity|].
change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia. }
rewrite Word in Fp,Top by lia.
assert(Bz:gas_cell z parent 8=panSem.Word base)by(rewrite Keep by auto;exact B).
assert(Cz:gas_cell z parent 232=panSem.Word cap)by(rewrite Keep by auto;exact C).
split.
- split;[exact A|split;[exact Rc|split]].
+ exists ew;rewrite(run_keeps_key _ _ empty_key_call_graph (Qz325.finish_body,en)(proj1 M) eq_refl _ _ Run);exact Empty.
+ exists base,sp,cap,(load_table(memory x)rec 56),(load_table(memory x)rec 48).
refine(conj Bz(conj H(conj Cz(conj Size(conj Limit(conj Bottom(conj End(conj Top(conj Fp(conj Low(conj Ordered _)))))))))));lia.
- split.
+ exists base,cap,(load_table(memory x)rec 48);exact(conj Bz(conj Cz(conj Top(conj Mark(Apart base cap B C))))).
+ assert(Q:forall i,i=8 \/ i=88 \/ i=232 ->gas_cell z parent i=gas_cell x parent i).
{ intros i I;rewrite Keep by exact I;unfold gas_cell;apply High;change(w2n heap_limit)with scratchStart.
pose proof(proj1 Fr);pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in *.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split;[intros b c;rewrite !Q by auto;apply Place|rewrite Q by auto;exact Slot].
Qed.
End Qz29bb.

Module Qz29bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1372 Qz253f Qz21f7 Qz325 Qz4a Qz1376 Qz8b1 Qz18 Qz1374 Qz2c Qz1b67 Qz1377 Qz1646 Qz5 Qz670 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition parked_words (s t:S) p:Prop:=
forall b len,relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a.

Lemma returned_tail_full (start x en z:S) child rec parent prev rest kind message bs tx msg fence first rv:
packet_full_head start x ->
return_parent x en child rec parent prev kind message rest ->
mapped en ->evaluate(Qz325.finish_body,en)=(Some(panSem.Return rv),z) ->
saved_exit en z parent prev bs tx msg fence first ->
tail_full en ((parent,prev)::rest) ->
(forall p r,List.In(p,r)rest ->parked_words en z p) ->
tail_full z rest.
Proof.
intros ((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & _) ((E & R & Chain) & _) M Run Exit Packets Keep.
unfold active_child in Ec,E;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
pose proof(Packets parent prev (or_introl eq_refl))as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(tail_full_reserved en z root stack0 parent prev rest hp NP (fun p r I=>Packets p r (or_intror I)) H
(proj1(evaluate_invariants _ _ _ _ Run)) _ _ (fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(resuming_marked_heap_floor Qz325.finish_body en z low _ (proj1 M) _ _ _ A Run Logic.I);
vm_compute;reflexivity.
- intros a Above;apply(proj1(proj2(proj2 Exit))).
split;[now right|];intro Eq;subst a.
destruct(nested_frame_geometry _ _ _ NP)as((_ & Gap & _) & _).
rewrite frame_slot_offset in Above by(pose proof(w2n_lt parent);lia);lia.
Qed.
End Qz29bc.

Module Qz29bd.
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

Import Qz1597 Qz188e Qz27f5 Qz2512 Qz1736 Qz182c Qz2540 Qz184b Qz29b8 Qz29b9 Qz29bb Qz2548 Qz21f7 Qz1f4d Qzd4 Qz46c Qz325 Qz464 Qz1bc Qz1b9 Qz1b3 Qz1b4 Qz1376 Qz3d1 Qzd52 Qzf Qz18 Qze93 Qz81 Qz54 Qz6f5 Qz1be6 Qz5 Qz3b9.
Import Qz28ca Qz28c9.
Import Qz29bc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem payload_cleanup (x y:S) j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
ordered_head x ->

finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz325.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_bank en p r /\parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
(exists rv,result=panSem.Return rv) /\resumed_slots en z p /\full_packet z p r /\
tail_full en ((p,r)::tail) /\(forall q pr,List.In(q,pr)tail ->parked_words en z q)) ->resumed_payload x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Ord Credit Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
2:{ destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_intror(ex_intro _ exn eq_refl)))as(_ & _ & (rv & Bad) & _);discriminate Bad. }
pose proof(Credit mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Exit & _).
destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Room & Entry & _ & Slots & PacketZ & AllEn & Keep).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1 & R1 & Sp).
pose proof Current as(C2 & R2 & Sp2).
rewrite C1 in C2;injection C2 as <-;rewrite R1 in R2;injection R2 as <-.
pose proof(chain_determined _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as <- <- <-.
assert(Older:tail_full y tail).
{ change(tail_full (state_frame y) tail);rewrite End,Back.
exact(returned_tail_full start x en z child rec p r tail kind m bs tx msg fence first rv
(proj1 Full) Parent Me Call Exit AllEn Keep). }
assert(Packet:full_packet y p r).
{ change(full_packet (state_frame y) p r);rewrite End,Back;exact PacketZ. }
pose proof(saved_mark_bound x rec p r kind m
(proj2(Ord child rec _ Current) child rec (or_introl eq_refl))
(proj1(proj2 Parent))(proj1(proj2(proj2 Parent))))as Mark.
pose proof(resumed_stack_shape start x en z child rec p r kind m tail rv bs pl rows n bo arr tx log buf msg fence first
(proj1 Full) Parent Protection Entry Room Me Call (proj1 Exit) (proj1(proj2 Exit)) Mark Slots)as Shape.
assert(Post:startup_stack y p r /\bank_excludes_record y p r /\exists l,bank_placement y p r l /\gas_cell y p 88=panSem.Word l).
{ change(startup_stack (state_frame y) p r /\bank_excludes_record (state_frame y) p r /\
exists l,bank_placement (state_frame y) p r l /\gas_cell (state_frame y) p 88=panSem.Word l).
rewrite End,Back;exact Shape. }
destruct Post as(St & Ex & L).
exact(conj St(conj Ex(conj Packet(conj Older L)))).
Qed.
End Cleanup.
End Qz29bd.

Module Qz29be.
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
Import Qz1f50 Qz21f2 Qz1f46 Qz21f1 Qz8b7 Qz2b5 Qz1 Qz2b2 Qz156b Qz184e Qz200f Qz1f4a Qzde Qz1376 Qz1305 Qzd52 Qz1ba Qz1323 Qz1321 Qz18 Qz1364 Qzed2 Qz1981 Qze99 Qz5 Qz670 Qzc08 Qz134c.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma frozen_from_rows {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->apart_from(packet_allocations x parent)r) ->
packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & (rn & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor) Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q & I & E).
destruct Rt as(h & old & fresh & warm & Lay).
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(reusable_address_unique s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.

Theorem success_frozen_rows {F}(x s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf address msg fence first lo p:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
w2n log+journal_bytes<=w2n tx ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
evaluate(incorporate_success_call,s)=(None,t) ->
packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Current Older E.
destruct(packet_live_rows s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Current)
as(L0 & R0 & A0).
destruct(packet_live_rows x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Older)
as(L1 & R1 & A1).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 L1 R0 R1)
as(L & Rows & Sub).
assert(RowAway:forall r,List.In r L ->apart_from(packet_allocations s parent)r)
by(intros r I;exact(A0 r(proj1(Sub r I)))).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Ix))as(hp & old & fresh & warm & Lay & _).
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
intros base0 k Alloc;pose proof(Away base0 k b len Alloc Seg)as Clear;unfold segment_apart in Clear;lia. }
refine(frozen_from_rows x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r I;exact(A1 r(proj2(Sub r I))). }
refine(success_rows_post s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _ (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) _ Pt Al Span).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros a [[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
* apply Early;unfold contained_word in B;lia.
* apply Early;unfold contained_word in T;lia.
* apply LK;right;right;now left.
* apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r (RowAway r Inner)b len a S W(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S)))).
* apply Early;unfold contained_word in J;lia.
Qed.
End Qz29be.

Module Qz29bf.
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
Import Qz21ee Qz1682 Qz29be Qz1c32 Qz1f39 Qz21a9 Qz8b7 Qzef6 Qzf0c Qz48b Qz3 Qz1 Qzf18 Qz184e Qz200f Qzde Qzd52 Qz18 Qz48c Qz54 Qz5 Qz159 Qzddd.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Section Storage.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Local Abbreviation frozen:=(fun x s:state 64 F=>fun p=>packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).

Lemma frozen_heap (x s t:state 64 F) p hp top:
table_heap_frame s t hp top ->
(forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
frozen x s p ->frozen x t p.
Proof.
intros Frame Keys Live.
destruct(packet_live_rows x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & Rows & Sep).
exact(frozen_from_rows x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(rows_heap_step s t hp top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Rows Frame Keys Before After) Sep).
Qed.

Lemma frozen_frame (x s t:state 64 F) p:
state_frame t=state_frame s ->frozen x s p ->frozen x t p.
Proof.
intros Frame Live.
destruct(packet_live_rows x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & Rows & Sep).
exact(frozen_from_rows x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(rows_frame_step s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Before After Frame Rows) Sep).
Qed.

Lemma rollback_frozen (x s t:state 64 F) child bound account storage p:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->
frozen x s p ->frozen x t p.
Proof.
intros M Ch Fr Access Links Call Live.
destruct(packet_live_rows x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & R0 & Sep).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

pose proof(child_access_rows_frame s en bound child account storage eq_refl Access)as Ra.
assert(R1:floored_rows en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L)
by exact(rows_frame_step s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
refine(frozen_from_rows x (set_locals(locals s)last) p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L _ Sep).
refine(rows_frame_step last (set_locals(locals s)last) bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(access_rollback_rows en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After R1 Name Fr Ra Links Body).
Qed.

Lemma frozen_high (x s t:state 64 F) p:
memaddrs t=memaddrs s ->be t=be s ->
(forall key,List.In key storage_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
frozen x s p ->frozen x t p.
Proof.
intros D B G W Live.
pose proof Live as(_ & (_ & _ & _ & _ & _ & _ & (h & _ & _ & _ & H & A & Cap & _) & _) & _).
refine(frozen_heap x s t p h h _ _ Live).
- constructor;[exact H|unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|
apply G;cbn;tauto|apply G;cbn;tauto|exact D|exact B|].
intros;apply W;change(w2n h<=scratchStart)in Cap;lia.
- intros k I;apply G;cbn in I|-*;tauto.
Qed.
End Storage.
End Qz29bf.

Module Qz29c0.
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
Import Qze6b Qz4c4 Qzd4 Qz3 Qz492 Qz713 Qz131b Qz2b4 Qzde Qz131f Qz4c0 Qzf24 Qz8b1 Qz1305 Qz473 Qz7 Qz18 Qz1326 Qz716 Qz494 Qzf23 Qze6f Qz48c Qz1327 Qz1b6b Qze93 Qz81 Qz1b6a Qze66 Qz5 Qz1331 Qz4f.
Import Qz2916.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz238c Qz293a Qz29bf Qz2548 Qz25a9 Qz21a9 Qz8b7 Qzd4 Qz492 Qz2b5 Qz1317 Qz131b Qz2b4 Qz200f Qz4a Qzde Qz8b1 Qz1305 Qzd52 Qz477 Qz18 Qz494 Qz48c Qze93 Qz5 Qz1577 Qz238b Qz1331.
Import Qz29b9 Qz71b Qz3b9 Qz54.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma slot_prefix (s u t:S) ev:
(forall i,i=8 \/ i=88 \/ i=232 ->gas_cell u ev i=gas_cell s ev i) ->
resumed_slots u t ev ->resumed_slots s t ev.
Proof. intros Keep (H & Z);split;[intros i I;rewrite H,Keep by exact I;reflexivity|exact Z]. Qed.

Lemma retdata_slots {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intros i I;unfold gas_cell;set(a:=(ev+n2w i)%w).
assert(Above:w2n ev<=w2n a)by(unfold a;rewrite frame_offset by(first[exact Fr|lia]);lia).
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;unfold a in Eq;cbn in J;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[right;change(w2n heap_limit<=w2n ev)in Low;lia|exact Sep].
Qed.

Theorem message_result_slots (s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
parent_push_fits s ev ->r=None /\resumed_slots s t ev.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I (or_introl V) SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(retdata_slots s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:parent_push_fits u ev)by(unfold parent_push_fits,cell_nat in *;rewrite !Keep by auto;exact Fit).
assert(Paid:r=None /\globals t=globals u /\resumed_slots u t ev).
{ destruct Q as[->| ->].
- exact(discard_push_slots u t [message_flag_argument 0] ev rec r Mu Fr (proj1 Iu) Fu Push Flow).
- exact(discard_push_slots u t [message_flag_argument 1] ev rec r Mu Fr (proj1 Iu) Fu Push Flow). }
split;[exact(proj1 Paid)|exact(slot_prefix s u t ev (fun i J=>Keep i ltac:(tauto))(proj2(proj2 Paid)))].
Qed.

Theorem creation_result_slots (s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in

mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
r=None /\resumed_slots s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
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
destruct(discard_push_slots x z [Var Local(strlit "av")] ev rec r Mx Fr Sx (proj1 Bk) Push Flow)as(E & _ & Z).
split;[exact E|].
change(resumed_slots s (state_frame t) ev);rewrite End.
refine(slot_prefix s x z ev _ Z).
intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz29c0.

Module Qz29c1.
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
Import Qz266b Qz21ad Qz182c Qz204b Qz184b Qz2677 Qz2935 Qz29b9 Qz29c0 Qz2548 Qz1f46 Qz107e Qz8b7 Qzf0c Qzd4 Qz1 Qz131b Qz2b4 Qz2b2 Qzf2 Qz4a Qzde Qz1376 Qz3d1 Qz8b1 Qz127b Qz1305 Qzd52 Qz133e Qz1323 Qz18 Qz1311 Qz487 Qz494 Qz48c Qz135c Qz10 Qz1364 Qz54 Qz1576 Qz1981 Qz5 Qzdde Qzc Qz12c1 Qz1347.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem failed_arm_slots (s u v:S) child parent previous o:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\resumed_slots s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu (or_introl Zero) View Roll W)as(_ & Ja & Ia & _ & High & _).

destruct(message_result_slots c v failed_message_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) Mc Fr Ic FC Tail Flow (proj1 Bc))as(NoneR & Done).
split;[exact NoneR|refine(slot_prefix s c v parent _ Done)].
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
pose proof(failed_accounting_frame a c parent None (proj1 Ma)(proj1(proj1 Ia)) Account)as Keep.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros j J;unfold gas_cell;rewrite Keep.
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma success_slots (u c:S) child parent previous:
let builder:=BuilderKeyBuffer buf in
frame_record parent ->mapped u ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->

reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,c) ->
forall i,i=8 \/ i=88 \/ i=232 ->gas_cell c parent i=gas_cell u parent i.
Proof.
intros builder Fr Mu Above Ch Iu Cu Pu Logs Fu Succ.
assert(Site:Qz135c.owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L (fun _=>False) _ _ _ _ _).
- intros q H;left;now left.
- intros q [].
- intros l d k T U V W X q [].
- intros base len Seg q []. }
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch (proj1 Iu) L (Site _ _ _ _ L) Succ)as(top & _ & _ & _ & Fields & _).
pose proof(proj1 L)as(H & Al & Max & _).
destruct(return_collection u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch H Max Al Pu Succ)as(_ & l & Sl & Sc & _).
intros i [->|[->| ->]];[apply Fields;cbn;tauto|congruence|apply Fields;cbn;tauto].
Qed.
Theorem accounting_slots (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\resumed_slots s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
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
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(failed_arm_slots s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

destruct(message_result_slots c v cleanup_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl) Mc Fr Ic FC Tail Flow (proj1 Bc))as(NoneR & Done).
split;[exact NoneR|refine(slot_prefix s c v parent _ Done)].
intros i I;rewrite(success_slots u c child parent previous Fr Mu Above Ch Iu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Succ i I).
unfold gas_cell;now rewrite Mem.
Qed.
End Return.
End Qz29c1.

Module Qz29c2.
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
Import Qz1372 Qz2b5 Qz2b4 Qz4a Qzde Qz2c8 Qz1376 Qz1b3f Qz17b Qz8b1 Qz18 Qz1894 Qz81 Qz5 Qz1314 Qz159 Qz17a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma copy_release_full (x s t:S) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child s ev ->
w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->full_packet x ev rec ->full_packet t ev rec.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(mapped_preserved _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK1:FLOOKUP(globals s)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr")).
{ exact(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 8) cleanup_copy
ltac:(vm_compute;reflexivity) x s _ (proj1 Mx) Copy). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 8) cleanup_release
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run). }
refine(full_packet_frame x t ev rec Gi (eq_trans Dom Dx) _ _).
- intros low(h & Ph & B);exists h;split;[unfold heap_ptr_at;rewrite HK2,HK1;exact Ph|exact B].
- pose proof Gi as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros a A;rewrite HK.
+ apply K;destruct(active_cell_classify x ev rec hp a (full_pair _ _ _ Gi) Fe H A);lia.
+ destruct(parent_cells_low x ev rec hp a (full_pair _ _ _ Gi) Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qz29c2.

Module Qz29c3.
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
Import Qz182f Qz1f4a Qzf0d Qz5 Qz670.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition older_interval (s:S) parent bs tx msg fence first q:Prop:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\w2n msg+176<=w2n b /\contained_word b len q /\
forall d k,packet_allocations s parent d k ->w2n b+len<=w2n d.

Definition keeps_older (s t:S) parent bs tx msg fence first:Prop:=
forall q,older_interval s parent bs tx msg fence first q ->memory t q=memory s q.

Lemma older_low (s:S) parent bs tx msg fence first q:
older_interval s parent bs tx msg fence first q ->w2n q+8<=scratchStart.
Proof.
intros(owns & b & len & (h & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
& Held & _ & (Lo & Hi) & _).
destruct(Bounds b len Held)as(_ & _ & Limit);change(w2n h<=scratchStart)in Max;lia.
Qed.

Lemma older_compose (s u t:S) parent bs tx msg fence first:
preserves_reservations s u bs tx msg fence first ->
(forall b len,packet_allocations u parent b len ->packet_allocations s parent b len) ->
keeps_older s u parent bs tx msg fence first ->keeps_older u t parent bs tx msg fence first ->
keeps_older s t parent bs tx msg fence first.
Proof.
intros Pass Back First Second q Old.
rewrite <-(First q Old);apply Second.
destruct Old as(owns & b & len & R & Held & High & Cell & Gap).
exists owns,b,len;split;[exact(Pass owns R)|split;[exact Held|split;[exact High|split;[exact Cell|]]]].
intros d k A;exact(Gap d k (Back d k A)).
Qed.
End Qz29c3.

Module Qz29c4.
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
Import Qz2b4 Qz4a Qzde Qz2c8 Qz17b Qz8b1 Qz18 Qz81 Qz5 Qz1314 Qz17a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_older (s t:S) ev r:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(cleanup_release,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
intros;apply HK;lia.
Qed.

Lemma copy_release_older ( x s t:S) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child s ev ->
w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory x a.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(mapped_preserved _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
intros a Low;rewrite(release_older s t ev r M Fe Ev Run a Low);apply K;now left.
Qed.
End Qz29c4.

Module Qz29c5.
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
Import Qz29b9 Qzd4 Qz492 Qz17c Qz1 Qz3e4 Qz325 Qz148 Qz2b4 Qz2b2 Qz4a Qzde Qz2c8 Qz17b Qz8b1 Qz48a Qz18 Qz494 Qz48c Qz81 Qz5 Qz489 Qz1314 Qz17a Qzf0.
Import Qz1376 Qz29c2.
Import Qz29c3 Qz29c4.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma slots_after (base0 x t:S) ev:
resumed_slots base0 x ev ->
(forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->gas_cell t ev i=gas_cell x ev i) ->
resumed_slots base0 t ev.
Proof.
intros (K & h & c & H & C & L) Keep;split.
- intros i I;rewrite Keep by tauto;apply K;exact I.
- exists h,c;rewrite !Keep by auto;auto.
Qed.

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma copy_release_slots (base0 x s t:S) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child s ev ->
w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->resumed_slots base0 x ev ->resumed_slots base0 t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(mapped_preserved _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
refine(slots_after base0 x t ev Gi _).
intros i I;unfold gas_cell;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.

Lemma message_dispatch_slots (en s last:S) result parent prev kind bs tx msg fence first:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached Qz325.finish_body en finish_dispatch s ->
frame_record parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
(forall p v o,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\resumed_slots en v parent /\full_packet v parent prev /\keeps_older en v parent bs tx msg fence first) ->
(exists rv,result=panSem.Return rv) /\resumed_slots en last parent /\full_packet last parent prev /\keeps_older en last parent bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=failed_message_arm \/p=returned_message_arm) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm;now split;[left|].
- exists returned_message_arm;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u (Some q) Pick Flow)as(p & Which & Arm).
pose proof(proj1(Account p u _ Which Arm Flow))as Bad;discriminate Bad.
- destruct(Transfer u None Pick (or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }

destruct(Account p u None Which Arm (or_introl eq_refl))as(_ & Slots & Packet & Keep).
split;[now exists rv|split].
2:{ split.
2:{ intros q Old;rewrite(copy_release_older u t last parent prev _ (mapped_preserved _ _ _ _ Pick M)
Fr Ev Gap (Range p u Which Arm) Run Release (q:word 64) (older_low en parent bs tx msg fence first q Old)).
exact(Keep q Old). }
exact(copy_release_full u t last parent prev _ (mapped_preserved _ _ _ _ Pick M)
Fr Ev Gap (Range p u Which Arm) Run Release Packet). }
exact(copy_release_slots en u t last parent prev _ (mapped_preserved _ _ _ _ Pick M)
Fr Ev Gap (Range p u Which Arm) Run Release Slots).
Qed.
End Qz29c5.

Module Qz29c6.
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
Import SourceSemantics.
Import Qz1372 Qze6b Qz1597 Qz188e Qz29b9 Qzd4 Qz3 Qz4a Qzde Qz1376 Qz8b1 Qz7 Qz18 Qz4b7 Qze6f Qz188c Qz1894 Qze93 Qz81 Qz71b Qze66 Qz5 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition return_log (s:S) ev rec:=exists l,gas_cell s ev 88=panSem.Word l /\bank_placement s ev rec l.

Lemma push_full (s t:S) ev rec rv:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->parent_push_fits s ev ->
return_log s ev rec ->full_packet s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->full_packet t ev rec.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top) Fit
(l & Slot & Place) Full Width Run.
unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(room_push_bank_fields s t ev base sp cap fp top rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit) Low Gap Hi Lo Floor Ordered Top Width Run)as(G & _).
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
pose proof(full_pair s ev rec Full)as Pair.
refine(full_packet_frame s t ev rec Full (proj1(evaluate_invariants _ _ _ _ Run)) _ _).
- intros low;rewrite G;auto.
- intros a Own.
apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ assert(Apart:(forall q,gas_cell s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as <-;exact Bound. }
destruct(bank_misses_packet s ev rec base (w2n cap) hp Pair Fr H Low Gap Apart a Own);unfold outside_interval;lia.
+ destruct(active_cell_classify s ev rec hp a Pair Fr H Own)as[Below|(_ & Away)];[|apply Away;cbn;auto].
intro Eq;subst a;destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Pf.
rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma discard_push_full (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
full_packet t ev rec.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bank Place Full Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz81.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
pose proof(push_full en z ev rec _ M Fr Ev Stack Bank Place Full Width Body)as Post.
refine(full_packet_frame z _ ev rec Post eq_refl _ _);intros;assumption || reflexivity.
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv & Bad) & _);discriminate Bad.
Qed.
End Qz29c6.

Module Qz29c7.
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
Import Qz1372 Qz238c Qz29c0 Qz29c6 Qz2548 Qz25a9 Qz8b7 Qz1b08 Qzd4 Qz492 Qz713 Qz131b Qz2b4 Qz4a Qzde Qz131f Qz1376 Qz1b3f Qz8b1 Qz1305 Qz18 Qz1326 Qz716 Qz494 Qz48c Qz136c Qz1327 Qze93 Qz54 Qz71b Qz1b6a Qz5 Qz3b9 Qz238b Qz159 Qz1331 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma log_slots (s t:S) ev rec:
(forall i,i=8 \/ i=88 \/ i=232 ->gas_cell t ev i=gas_cell s ev i) ->
return_log s ev rec ->return_log t ev rec.
Proof.
intros Keep (l & Slot & Pl);exists l;split;[rewrite Keep by auto;exact Slot|].
intros base cap;rewrite !Keep by auto;apply Pl.
Qed.

Lemma data_apart (s:S) ev rec hp a:
full_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w.
Proof.
intros F Fr Hp A j J Eq;subst a.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct(parent_cells_low s ev rec hp _ (full_pair _ _ _ F) Fr Hp A)as[E|[E|E]];
try apply(f_equal w2n)in E;cbn in J;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma retdata_full (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
full_packet s ev rec ->full_packet t ev rec.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intro Full.
refine(full_packet_frame s t ev rec Full (proj1(evaluate_invariants _ _ _ _ Run)) _ _).
- intros low(h & Ph & B);unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
exists top;split;[exact Hst|lia].
- intros a Own.
pose proof(data_apart s ev rec hp a Full Fr Ptr Own)as Sep.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
+ destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
+ pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[|exact Sep].
destruct(active_cell_shape_hp s ev rec hp a (full_pair _ _ _ Full) Fr Ptr Own)as[H|[H|[->| ->]]].
* now left.
* right;change scratchStart with (w2n heap_limit)in H;lia.
* right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit<=w2n ev)in Low;lia.
* right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit<=w2n ev)in Low;lia.
Qed.

Theorem message_result_full (s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->full_packet t ev rec.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I (or_introl V) SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(retdata_slots s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:parent_push_fits u ev)by(unfold parent_push_fits,cell_nat in *;rewrite !Keep by auto;exact Fit).
intros Log Full.
pose proof(log_slots s u ev rec (fun i J=>Keep i ltac:(tauto)) Log)as L.
pose proof(retdata_full s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData Full)as F.
destruct Q as[->| ->].
- exact(discard_push_full u t [message_flag_argument 0] ev rec r Mu Fr (proj1 Iu) Fu L F Push Flow).
- exact(discard_push_full u t [message_flag_argument 1] ev rec r Mu Fr (proj1 Iu) Fu L F Push Flow).
Qed.

Theorem creation_result_full (s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in

mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_log s ev rec ->full_packet s ev rec ->full_packet t ev rec.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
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
intros Log Full.
assert(Lx:return_log x ev rec).
{ refine(log_slots s x ev rec _ Log);intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Fx:full_packet x ev rec).
{ pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(full_packet_frame s x ev rec Full Dx _ _);[intros low;rewrite G;auto|].
intros a A;exact(Clear a(data_apart s ev rec hp a Full Fr H A)). }
change(full_packet (state_frame t) ev rec);rewrite End.
exact(discard_push_full x z [Var Local(strlit "av")] ev rec r Mx Fr Sx (proj1 Bk) Lx Fx Push Flow).
Qed.
End Qz29c7.

Module Qz29c8.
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
Import Qz1372 Qz2b5 Qz2b4 Qz4a Qzde Qz2c8 Qz1376 Qz1b3f Qz17b Qz8b1 Qz18 Qz81 Qz5 Qz159 Qz17a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_full (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(cleanup_release,s)=(r,t) ->full_packet s ev rec ->full_packet t ev rec.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 8) cleanup_release
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run). }
refine(full_packet_frame s t ev rec Gi Dom _ _).
- intros low(h & Ph & B);exists h;split;[unfold heap_ptr_at;rewrite HK2;exact Ph|exact B].
- pose proof Gi as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros a A;apply HK.
destruct(parent_cells_low s ev rec hp a (full_pair _ _ _ Gi) Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qz29c8.

Module Qz29c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz711 Qz3 Qz17c Qz1 Qz3e4 Qz2b2 Qzde Qz1376 Qz8b1 Qz18a0 Qz5f3 Qz18 Qz2ac Qze1 Qz1351 Qz81 Qz479 Qz54 Qz55 Qz491 Qz1d0 Qz707 Qz5 Qz6a5 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
(* The scratch deletion table can lie below the parent. Growth allocates
   only below scratchStart, so the parent address is unnecessary here. *)

Lemma full_data {F}(x y:state 64 F) parent prev:
mapped x ->mapped y ->memory_globals y=memory_globals x ->
full_packet x parent prev ->full_packet y parent prev.
Proof.
intros M N Data Full.
refine(full_packet_frame x y parent prev Full (mapped_addrs x y M N) _ _).
- intros low;rewrite(f_equal snd Data:globals y=globals x);auto.
- intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.

Theorem returned_log_full {F}(start s t:state 64 F)parent prev hp:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
reached incorporate_success_call start log_while s ->full_packet s parent prev ->
evaluate(log_while,s)=(None,t) ->full_packet t parent prev.
Proof.
intros M Fr Ev Hp Limit At Initial Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(I:=fun u:state 64 F=>forall x:state 64 F,mapped x ->memory_globals x=memory_globals u ->full_packet x parent prev).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->I x ->I y).
{ intros x y Data Old a Ma E;apply Old;[exact Ma|now rewrite E]. }
refine(preserves_ordinary_while incorporate_success_call start I log_loop_guard log_loop_body Same eq_refl _ s None t At _ Run Logic.I t (mapped_preserved _ _ _ _ Run Ms) eq_refl).
2:{ intros a Ma E;exact(full_data s a parent prev Ms Ma E Initial). }
unfold log_loop_body,log_parts_after_repayment;cbn[fst snd];apply preserves_seq.
- apply preserves_plain_call;[exact Same|reflexivity|].
intros x body ls rt r z Site Before Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check Site)) Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _ [_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x (Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x (strlit "log_append")(strlit "e")(strlit "log")(function_body guestFn_log_append) _ body ls rt ltac:(discriminate) Fn (proj1 Mx) Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached incorporate_success_call start (function_body guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(reached_success_cursor start _ _ hp M Hp Limit AtBody (proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:has_word en(strlit "e")parent)by(unfold en,has_word;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(full_log_append en z parent prev entry cursor rv (Before en Mx eq_refl) Mx Fr H Hi Earg Lg Body)as Post.
intros a Ma E;exact(full_data z a parent prev (mapped_preserved _ _ _ _ Body Mx) Ma E Post).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(evm_safe_callee_sound 18 (strlit "log_append")(proj2(proj2(proj2 repayment_syntax))) v _ _ _ Def (set_locals ls(dec_clock x)) z exn (proj1 Mx) Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@read_only_observation F _ memory_globals (fun _=>false) _ _ _ x z r (path_code _ _ (proj1 M) _ _ Site) Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qz29c9.

Module Qz29ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz18d Qz1867 Qz1c6 Qz29c9 Qz711 Qzd4 Qzd2 Qz3 Qz17c Qz1366 Qz3e4 Qz2b2 Qz4a Qzde Qz1376 Qz8c Qz1b3f Qz8b1 Qz5f3 Qz18 Qz2ac Qz10 Qz1b42 Qze1 Qz81 Qz55 Qz6f5 Qz1b3e Qz1d0 Qz5 Qzc Qz6a5 Qz134c Qzd3 Qz159 Qz8f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match log_loop_tail with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F) f args:
evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.

Lemma repayment_full (start s t:S) parent previous hp rv:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
reached incorporate_success_call start after_repayment s ->heap_ptr_at s hp ->aligned 3 hp ->full_packet s parent previous ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->full_packet t parent previous.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(decl_full _ _ _ _ _ _ _ _ _ At Run)as(x1 & u1 & A1 & B1 & Me1 & G1 & D1 & E1).
destruct(decl_full _ _ _ _ _ _ _ _ _ A1 B1)as(x2 & u2 & A2 & B2 & Me2 & G2 & D2 & E2).
destruct(decl_full _ _ _ _ _ _ _ _ _ A2 B2)as(x3 & u3 & A3 & B3 & Me3 & G3 & D3 & E3).
destruct(decl_full _ _ _ _ _ _ _ _ _ A3 B3)as(x4 & u4 & A4 & B4 & Me4 & G4 & D4 & E4).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached incorporate_success_call start(Seq log_while log_loop_tail)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(seq_return_after log_while log_loop_tail _ _ _ ltac:(intros a b v E;exact(byte_flow_sound log_while eq_refl a b _ E)) B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.

pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(return_after_store _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check ATail)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(returning_sequence union_site (panLang.Return(Const(n2w 0))) _ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply return_zero_state in End;subst u4.
destruct(source_work_total statement_steps union_site b)as(j & W).
destruct(discard_returned_grade _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:Qz81.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[] end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(function_body guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b (strlit "htab_union_into")(strlit "dst")(strlit "src") _ _ _ _ _ ltac:(discriminate) Fn (path_code _ _ (proj1 M) _ _ AU) Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached incorporate_success_call start (function_body guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).

assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(deletion_destination start en parent dst (proj1 M) Ev AUbody D)as(caller & _ & Mem & _ & Eq).
assert(Target:gas_cell en parent 136=panSem.Word dst).
{ unfold gas_cell;rewrite Eq,Mem;apply Qz6f5.loaded_word. }
assert(Fe:full_packet entry parent previous).
{ refine(full_packet_frame s entry parent previous Full eq_refl _ _);intros;assumption || reflexivity. }

pose proof(returned_log_full start entry mid parent previous hp M Fr Ev Hp Hi ALoop Fe Loop)as Pmid.
destruct(checked_success_heap_growth log_while entry mid hp None ltac:(vm_compute;reflexivity) Men H Al Hi Loop Logic.I)
as(cursor & Ptr & Align & Span).
assert(Fen:full_packet en parent previous).
{ refine(full_packet_frame mid en parent previous Pmid De _ _).
- intros low;rewrite Ge;auto.
- intros a Own;apply Cell.
destruct(parent_cells_low mid parent previous cursor a(full_pair _ _ _ Pmid)Fr Ptr Own)as[->|[->|Low]].
+ intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+ intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+ intro Eq0;subst a;pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(path_mapped _ _ _ _ M AUbody)as Me.
pose proof(union_keeps_active en fin parent previous dst val Me Fr D Target Fen Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
refine(full_data fin t parent previous (mapped_preserved _ _ _ _ Body Me) (mapped_preserved _ _ _ _ Run Mu) _ Post).
unfold memory_globals;now rewrite Mt,Gt.
Qed.
End Qz29ca.

Module Qz29cb.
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
Import Qz18d Qz29c9 Qz29ca Qz10ff Qzd4 Qz3 Qz1 Qz2b2 Qz4a Qzde Qz1376 Qz1b3f Qz18 Qz136c Qz2ac Qz10 Qz3d2 Qz81 Qz55 Qz3ab Qz1b3e Qze3 Qz5 Qz489 Qzc Qz1b40 Qz486 Qzd3 Qz159 Qz1c7 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem returned_collection_full (s t:S) parent prec hp0 child:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
heap_ptr_at s hp0 ->w2n hp0<=w2n heap_limit ->aligned 3 hp0 ->full_packet s parent prec ->
evaluate(incorporate_success_call,s)=(None,t) ->full_packet t parent prec.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(success_call_entered incorporate_success_call s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & Lk & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=success_entry s child)in *;change(evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:has_word en(strlit "child")child)by(unfold has_word,en,success_entry;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(success_merge_cut_g en z parent child rv(proj1 Me)Evc Chc Sep)as(u & last & Cut & Mz & Gz & Dz & Bz & Cu & _ & At & _).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(scalar_frame_access en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(success_prefix_good s u parent child after_repayment(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep & G & _ & _).
pose proof(reached_domain _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.

pose proof Fr as(Pf & _ & _);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->outside_refund parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:outside_refund parent(parent+n2w 136)%w /\outside_refund parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals u))by(intros low Lw;unfold allocated_through in *;rewrite G;exact Lw).

assert(KO:forall a,owned_packet_cell s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(parent_cells_low s parent prec hp0 a(full_pair _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(full_packet_frame s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:heap_ptr_at u hp0)by(unfold heap_ptr_at;rewrite G;exact H0).
pose proof(repayment_full s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as Post.
refine(full_data last _ parent prec (mapped_preserved _ _ _ _ Cut (path_mapped _ _ _ _ Ms Au)) (mapped_preserved _ _ _ _ Run Ms) _ Post).
unfold memory_globals;cbn [set_locals memory globals];rewrite Mz,Gz;reflexivity.
Qed.
End Qz29cb.

Module Qz29cc.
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
Import Qzd65 Qz238c Qz293a Qz2548 Qz25a9 Qz8b7 Qzef6 Qzf0c Qz48b Qzd4 Qz3 Qz492 Qz1b0b Qz1 Qzf18 Qz1317 Qz131b Qz2b4 Qz4a Qzde Qz8b1 Qz1305 Qz477 Qz18 Qz494 Qz48c Qz1b41 Qz10 Qze93 Qze97 Qz1828 Qzf0d Qz5 Qz670 Qzc Qz1577 Qz238b Qz159 Qz1331 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem result_older (s t:S) p ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a h,heap_ptr_at s h ->w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(retdata_heap_step s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp & top & Step & Saved).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

intros a h H Bound.
destruct Step as[Ptr _ _ Span _ _ _ _ Older].
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
change(w2n heap_limit)with scratchStart in Span.
rewrite(Keep a ltac:(lia));exact(Older a Bound).
Qed.

Theorem creation_result_older (s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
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
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite frame_slot_offset in A by lia;lia. }
intros a Fit;rewrite(f_equal (@memory _ _) End:memory t=memory z);exact(W a Fit).
Qed.

Lemma rollback_call_older {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call L owns Rt b len a Held Cell.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).
set(R:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(combine_runtime_regions s bs tx msg fence first owns R Rt L)as Rc.
destruct(owned_access_rollback en last bs tx msg fence first _ child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(runtime_tables_heap_frame s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
ltac:(right;left;left;left;split;reflexivity) ltac:(right;left;right;split;reflexivity) ltac:(right;right;split;reflexivity) Body Debit)
as(_ & Post & Keep & _).
exact(Keep b len a (or_introl Held) Cell).
Qed.
End Qz29cc.

Module Qz29cd.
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
Import Qz291a Qz182c Qz29c1 Qz29c5 Qz29b9 Qz29c0 Qz2548 Qz25a9 Qz1f45 Qz1f46 Qz8b7 Qzd4 Qz492 Qz17c Qz1 Qz131b Qz495 Qz3e4 Qz325 Qz148 Qz2b4 Qz2b2 Qz4a Qzde Qz2c8 Qz1376 Qz17b Qz8b1 Qz1305 Qz48a Qz18 Qz48c Qz1364 Qz81 Qz54 Qz1981 Qz5 Qz134d Qz238b Qzf0.
Import Qz29c6 Qz29c7 Qz29c8 Qz29cb Qz1323.
Import Qz29c3 Qz29c4 Qz29cc Qz21f1 Qz670 Qz159.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma creation_dispatch_slots (en s last:S) result parent prev child empty bs tx msg fence first (Q:word 64->Prop):
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qz325.finish_body en finish_dispatch s ->
frame_record parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p x v o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result)) ->
reached Qz325.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\resumed_slots en v parent /\full_packet v parent prev /\(forall q,older_interval en parent bs tx msg fence first q ->Q q ->memory v q=memory en q)) ->
(exists rv,result=panSem.Return rv) /\resumed_slots en last parent /\full_packet last parent prev /\(forall q,older_interval en parent bs tx msg fence first q ->Q q ->memory last q=memory en q).
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(creation_arm_at Qz325.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
pose proof(Account p (set_var(strlit "empty")(ValWord empty)s) v r eq_refl C CasesP Site Arm Flow)as(E0 & Live & Packet & Keep).
destruct Cases as[(-> & Release & rv & Return)|(E & -> & _)];[|congruence].
split;[now exists rv|].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
split;[refine(slots_after en v last parent Live _)|].
2:{ split.
2:{ intros q Old Sel;rewrite(release_older t last parent _ Mt Fr Ev Release q (older_low en parent bs tx msg fence first q Old)).
rewrite(f_equal memory Frame:memory t=memory v);exact(Keep q Old Sel). }
refine(release_full t last parent prev _ Mt Fr Ev Release _).
change(full_packet (state_frame t) parent prev);rewrite Frame;exact Packet. }
intros i I;unfold gas_cell;rewrite <-(f_equal memory Frame:memory t=memory v).
refine(run_memory_cell cleanup_release t _(proj1 Mt)_ (cleanup_release,t)(reached_root _ _)release_writes_checked _ last Release).
destruct release_checked as(Calls & Glob & Checked).
apply(frame_slots_separate _ _ _ _ _ _(proj1 Mt)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Checked).
intros j[<-|[]] Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem creation_success_slots (head u v:S) child parent previous o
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
return_log u parent previous ->o=None /\resumed_slots u v parent /\full_packet v parent previous /\keeps_older u v parent bs tx msg fence first.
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
pose proof(mapped_preserved _ _ _ _ Succ Mu)as Mc.
intro L.
pose proof(success_slots bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu Logs Fu Succ)as S0.
destruct(creation_result_slots c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok)as(E & End).
split;[exact E|split;[exact(slot_prefix u c v parent S0 End)|]].
split.
2:{ intros q Old.
rewrite(creation_result_older c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok q
(older_low u parent bs tx msg fence first q Old)).
destruct Old as(owns & b & len & (h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
& Held & _ & (Lo & Hi) & BeforeParent).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(H & _).
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(Bounds b len Held)as(_ & _ & Limit).
refine(protected_success_word u c child parent previous bs pl rows n bo arr tx log builder msg fence first _
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm Lay Succ q _).
right;split;[lia|];intros d k Alloc;left;specialize(BeforeParent d k Alloc);lia. }
refine(creation_result_full c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok
(log_slots u c parent previous S0 L) _).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(H & Al & Max & _).
exact(returned_collection_full u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch H Max Al Pu Succ).
Qed.
End Qz29cd.

Module Qz29ce.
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
Import Qzd65 Qz1372 Qz1b08 Qzef6 Qzf0c Qz48b Qz3 Qz1b0b Qz2b5 Qz1 Qzf18 Qz4a Qzde Qz1376 Qz18 Qz48c Qz1b41 Qz10 Qz1981 Qz1377 Qze97 Qz1828 Qz5 Qzc Qz159.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Lemma rollback_call_full {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall p r,frame_record p ->full_packet s p r ->reserved_chain s bs tx msg fence first [(p,r)] ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->full_packet t p r.
Proof.
intros M Ch Fr Access Links Call L p r Fp Full (owns & Rt & Res) High.
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
assert(Heap:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 10) rollback_child_call
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Call). }
refine(full_packet_frame s t p r Full (proj1(evaluate_invariants _ _ _ _ Call)) _ _).
- intros low(h & Ph & B);exists h;split;[unfold heap_ptr_at;rewrite Heap;exact Ph|exact B].
- intros a Own.
pose proof(full_pair s p r Full)as Pair.
destruct(active_cell_shape_hp s p r hp a Pair Fp H Own)as[Old|[Band|[->| ->]]].
2:{ apply High;lia. }
2,3:apply High;pose proof Fp as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
destruct(packet_heap_reserved s p r hp a Pair Fp H Own Old)as(b & len & Seg & Cell).
pose proof(proj1(Res p r (or_introl eq_refl) b len Seg))as Held.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).
set(R:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(combine_runtime_regions s bs tx msg fence first owns R Rt L)as Rc.
destruct(owned_access_rollback en last bs tx msg fence first _ child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(runtime_tables_heap_frame s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
ltac:(right;left;left;left;split;reflexivity) ltac:(right;left;right;split;reflexivity) ltac:(right;right;split;reflexivity) Body Debit)
as(_ & Post & Keep & _).
exact(Keep b len a (or_introl Held) Cell).
Qed.
End Qz29ce.

Module Qz29cf.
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
Import Qz1372 Qz21ad Qz2677 Qz29c6 Qz29c7 Qz29ce Qz2548 Qz8b7 Qzef6 Qzf0c Qzd4 Qz1 Qz131b Qz4a Qzde Qz1376 Qz1b3f Qz8b1 Qz127b Qz1305 Qz133e Qz18 Qz48c Qz10 Qz1981 Qz5 Qzc Qz1347 Qz159 Qzebc.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem failed_arm_full (s u v:S) child parent previous o:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->return_log u parent previous ->
full_packet u parent previous ->full_packet v parent previous.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu (or_introl Zero) View Roll W)as(_ & Ja & Ia & _ & High & _).

intros Res Log Full.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p).
{ injection View as Mem Dom Be;intros;rewrite Mem;now apply High. }
assert(Fa:full_packet a parent previous).
{ injection View as Mem Dom Be.
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
exact(rollback_call_full u a bs pl rows n bo arr tx log builder msg fence first child bound x y
Mu Ch Fc Ru (child_message_links_frame s u child msg Mem Links) Roll (proj1(proj1(proj2 Iu)))
parent previous Fr Full Res Keep). }
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
pose proof(failed_accounting_frame a c parent None (proj1 Ma)(proj1(proj1 Ia)) Account)as Wc.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Ord:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
refine(message_result_full c v failed_message_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) Mc Fr Ic FC Tail Flow (proj1 Bc) _ _).
- refine(log_slots u c parent previous _ Log).
intros j J;unfold gas_cell;rewrite Wc.
+ apply Keep;rewrite Ord by lia;lia.
+ intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Ord in Eq by lia;lia.
- refine(full_packet_frame a c parent previous Fa (proj1(evaluate_invariants _ _ _ _ Account)) _ _).
+ intros low(h & Ph & B);exists h;split;[unfold heap_ptr_at;rewrite(failed_accounting_key a c None _ (proj1 Ma) Account);exact Ph|exact B].
+ pose proof Fa as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Own;apply Wc;intros i I Eq;subst q.
destruct(parent_cells_low a parent previous hp _ (full_pair _ _ _ Fa) Fr H Own)as[E|[E|E]];
try apply(f_equal w2n)in E;cbn in I;rewrite !Ord in E by lia;lia.
Qed.
End Return.
End Qz29cf.

Module Qz29d0.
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
Import Qz266b Qz21ad Qz182c Qz204b Qz184b Qz2677 Qz29c1 Qz29cb Qz29cf Qz29c6 Qz29c7 Qz1f46 Qz107e Qz8b7 Qzd4 Qz1 Qz2b4 Qzf2 Qz4a Qz1376 Qz3d1 Qz8b1 Qz127b Qz1305 Qzd52 Qz1323 Qz18 Qz1311 Qz487 Qz494 Qz48c Qz1364 Qz54 Qz1576 Qz1981 Qz5 Qzdde Qz12c1 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem accounting_full (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
full_packet v parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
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
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
assert(Lu:return_log u parent previous).
{ pose proof(proj1(proj1(proj1 Bx)))as(_ & All).
destruct(All child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(log_slots x u parent previous _ (ex_intro _ l(conj Slot Place))).
intros i J;unfold gas_cell;rewrite Mem;apply(proj1 Prot).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Which as[->| ->].
- exact(failed_arm_full bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow Cu Lu Pu).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

refine(message_result_full c v cleanup_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl) Mc Fr Ic FC Tail Flow (proj1 Bc) _ _).
+ refine(log_slots u c parent previous _ Lu).
exact(success_slots bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Succ).
+ destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Max & _).
exact(returned_collection_full u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch H Max Al Pu Succ).
Qed.
End Return.
End Qz29d0.

Module Qz29d1.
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
Import Qz21ad Qz2677 Qz29cc Qz2548 Qz8b7 Qzef6 Qzf0c Qzd4 Qz2b5 Qz1 Qz131b Qzde Qz8b1 Qz127b Qz1305 Qz133e Qz18 Qze67 Qz48c Qz10 Qzf0d Qz5 Qz670 Qzc Qz1347 Qz159 Qzebc.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem failed_arm_word (s u v:S) child parent previous o:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
forall owns,runtime_tables_owning u bs tx msg fence first owns ->
forall b len q,owns b len ->contained_word b len q ->memory v q=memory u q.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu (or_introl Zero) View Roll W)as(_ & Ja & Ia & _ & High & _).

intros owns Rt b len q Held Cell.
pose proof Rt as(h & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds b len Held)as(_ & _ & Limit).
assert(Below:w2n q+8<=w2n h)by(unfold contained_word in Cell;lia).
change(w2n h<=scratchStart)in Max.
assert(Keep:memory a q=memory u q).
{ injection View as Mem Dom Be.
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
exact(rollback_call_older u a bs pl rows n bo arr tx log builder msg fence first child bound x y
Mu Ch Fc Ru (child_message_links_frame s u child msg Mem Links) Roll (proj1(proj1(proj2 Iu)))
owns Rt b len q Held Cell). }
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
assert(Hc:heap_ptr_at c h).
{ unfold heap_ptr_at;rewrite(failed_accounting_key a c None _ (proj1 Ma) Account).
rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 10) rollback_child_call
ltac:(vm_compute;reflexivity) u a _ (proj1 Mu) Roll);exact H. }
rewrite(result_older c v failed_message_result parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow q h Hc Below).
rewrite <-Keep;apply(failed_accounting_frame a c parent None (proj1 Ma)(proj1(proj1 Ia)) Account).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia].
Qed.
End Return.
End Qz29d1.

Module Qz29d2.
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
Import Qz266b Qz21ad Qz2944 Qz182c Qz204b Qz184b Qz2677 Qz29d1 Qz29cc Qz1f46 Qz21f1 Qz107e Qz8b7 Qzd4 Qz1 Qz2b4 Qz1f4a Qzf2 Qz1376 Qz3d1 Qz8b1 Qz127b Qz1305 Qzd52 Qz1323 Qz18 Qz1311 Qz487 Qz494 Qz48c Qz1364 Qz54 Qz1576 Qz1981 Qz1828 Qzf0d Qz5 Qz670 Qzdde Qz12c1 Qz134c Qz159.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem accounting_word (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
forall b len q,owns b len ->contained_word b len q ->
(forall d k,packet_allocations s parent d k ->w2n b+len<=w2n d) ->
memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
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
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
intros owns Rt b len q Held Cell BeforeParent.
assert(Ru:runtime_tables_owning u bs tx msg fence first owns).
{ refine(runtime_tables_heap_frame s u _ _ _ _ _ _ Rt Dom Byte _ (fun a _=>ltac:(now rewrite Mem))).
intros k I;apply Keys;right;exact I. }
rewrite <-Mem.
destruct Which as[->| ->].
- exact(failed_arm_word bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow owns Ru b len q Held Cell).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Max & _).
destruct(success_heap_growth u c hp Mu H Al Max Succ)as(top & Pt & _ & Span).
assert(Below:w2n q+8<=w2n hp).
{ destruct Ru as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(Bounds b len Held)as(_ & _ & Limit);unfold contained_word in Cell;lia. }
rewrite(result_older c v cleanup_result parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow q top Pt ltac:(lia)).
refine(protected_success_word u c child parent previous bs pl rows n bo arr tx log builder msg fence first _
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu hp old fresh warm L Succ q _).
right;split;[exact Below|];intros d k Alloc;left.
specialize(BeforeParent d k (allocations_same u s parent d k (eq_sym Mem) Alloc)).
unfold contained_word in Cell;lia.
Qed.
End Return.
End Qz29d2.

Module Qz29d3.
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
Import Qz266b Qz291d Qz182c Qz204b Qz184b Qz29c1 Qz29c5 Qz29b9 Qz21f7 Qz325 Qzd52 Qz18 Qz204f Qz54 Qz5.
Import Qz1376 Qz29d0.
Import Qz29c3 Qz29d2.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem message_finish_slots (start head x en z:S) child rec parent prev kind message rest result cell dir floor packet stop:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
return_parent x en child rec parent prev kind message rest ->epilogue_protected x en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->G en ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(exists rv,result=panSem.Return rv) /\resumed_slots en z parent /\full_packet z parent prev /\keeps_older en z parent bs tx msg fence first.
Proof.
intros G Bx (Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn) H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).

change((exists rv,result=panSem.Return rv) /\resumed_slots en (state_frame z) parent /\full_packet (state_frame z) parent prev /\keeps_older en (state_frame z) parent bs tx msg fence first).
rewrite <-End.
refine(message_dispatch_slots en u last result parent prev kind bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(finish_output_window head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
destruct(accounting_slots bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm)as(N & Slots).
split;[exact N|split;[exact Slots|]].
split.
+ exact(accounting_full bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
+ intros q (owns & b & len & R & Held & _ & Cell & Gap0).
exact(accounting_word bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm owns R b len q Held Cell Gap0).
Qed.
End Return.
End Qz29d3.

Module Qz29d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz1f0a Qz1c09 Qz2342 Qz2542 Qz233e Qz1833 Qz1736 Qz20f7 Qz182c Qz182f Qz184b Qz1f31 Qz1f39 Qz21ea Qz8b7 Qzd4 Qz17c Qz1 Qz499 Qz467 Qz1684 Qz184e Qz1729 Qz1466 Qzd52 Qz1ba Qz18 Qz54 Qzed2 Qz11fb Qze97 Qz5 Qz670 Qzc08 Qz889 Qz159.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R := (fun s prior=>rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Lemma registered_creation_replay prior e w:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame e=state_frame x ->witer Qz1ba.journal_guard Qz1ba.journal_body e w ->state_frame y=state_frame w ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Fe W Fw Rm.
apply(rollback_live_p_frame w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(rollback_live_p_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.

End Replay.

Import Parameters.
Theorem storage_creation_replay {F}(start x y e w:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
state_frame e=state_frame x ->witer Qz1ba.journal_guard Qz1ba.journal_body e w ->state_frame y=state_frame w ->
be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
epilogue_protected x y ->group_pass x y log ->
preserves_reservations x y bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
exists ws item,live_cache x ws item /\live_cache y ws item /\cache_locations pl bs msg item.
Proof.
intros M Low Before After Ord Fe W Fw Byte Key (_ & _ & Dom & Mono) Pass Preserve
(ws & item & L & Work & PW & Placed & Loc & C & Gap & prior & (rn & State) & Floor).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(registered_creation_replay x y bs pl rows n bo arr tx log address builder msg fence first prior e w M ltac:(lia) Ord Low Reg Before After Fe W Fw Rx)as Ry.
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
refine(cache_regions_frame x y hp stop ws item Cache Grow Key Dom Byte _).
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

Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem creation_restore_layout(start x y:state 64 F) kb p:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
(p=failed_create_restore \/
(p=creation_finish_prefix /\exists child,has_word x(strlit "kind")(n2w 2) /\
has_word x(strlit "child")child /\gas_cell x child 160<>panSem.Word(n2w 0))) ->
evaluate(p,x)=(None,y) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb /\
exists ws item,live_cache x ws item /\live_cache y ws item /\cache_locations pl bs msg item.
Proof.
intros M Gx Lx Fit Before After Low Ord Which Run Layout.
assert(Path:exists e w,state_frame e=state_frame x /\
witer Qz1ba.journal_guard Qz1ba.journal_body e w /\state_frame y=state_frame w).
{ destruct Which as[->|(-> & child & K & Ch & Flag)].
- exact(handler_replay_path x y M Run).
- exact(failed_replay_path x y child M K Ch Flag Run). }
destruct Path as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x y e w M Gx Lx Fit Before After Low Ord E W T)as((_ & Pres) & Prot & _ & _ & Pass).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(storage_creation_replay start x y e w bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
M Low Before After Ord E W T Byte _ Prot Pass Pres Layout).
refine(run_keeps_key _ _ (proj1 decoder_keeps_ws) (p,x)(proj1 M) _ _ _ Run).
destruct Which as[->|(-> & _)];vm_compute;reflexivity.
Qed.
End Restore.
End Qz29d4.

Module Qz29d5.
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
Import Qzd65 Qz2342 Qz29d4 Qz1833 Qz2011 Qz1c32 Qz3 Qz156b Qz184e Qz200f Qz1f4a Qzde Qz1466 Qzd52 Qz1ba Qz18 Qz54 Qzed2 Qz11fb Qzf0d Qz5 Qz670 Qzc08 Qz159.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.
Lemma fixed_packet_journal {F}(p x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_allocations p parent b len ->journal_separated x tx log b len.
Proof.
intros(prior & Rm & Fl & Clear) Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & SlotO) & _) & _) & Hist & _).
rewrite Name in N;injection N as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite Slot in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.

(* Reconstitute separation for the same row identifiers at the new heap. *)
Lemma fixed_packet_from_rows {F}(p s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->apart_from(packet_allocations p parent)r) ->
packet_live p s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & (rn & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor) Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q & I & E).
destruct Rt as(h & old & fresh & warm & Lay).
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(reusable_address_unique s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.

Lemma packet_restore {F}(p x en e w:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame e=state_frame x ->witer Qz1ba.journal_guard Qz1ba.journal_body e w ->
state_frame en=state_frame w ->group_pass x en log ->
(forall b len,packet_allocations p parent b len ->
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns b len) ->
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live p en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\
(forall b len,packet_allocations p parent b len ->forall a,contained_word b len a ->memory en a=memory x a).
Proof.
intros M Tx Ord Low Regs Before After E W T Pass Own (prior & Rm & Fl & Clear).
assert(Keep:forall b len,packet_allocations p parent b len ->
tracked_group en log b len (registered_storage_table prior) /\
forall a,contained_word b len a ->memory en a=memory x a).
{ intros b len Old.
destruct(Own b len Old)as(owns & Rt & O).
pose proof Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Lo & Size & Fit).
assert(Sep:journal_separated x tx log b len).
{ apply(fixed_packet_journal p x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(registered_storage_table prior) Rm Rt O Sep (fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,heap_ptr_at x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit. }
exact(Pass b len _ Lo Size FitAll G). }
split;[|intros b len A;exact(proj2(Keep b len A))].
exists prior;split;[|split;[exact Fl|]].
- exact(registered_creation_replay x en bs pl rows n bo arr tx log address builder msg fence first prior e w
M Tx Ord Low Regs Before After E W T Rm).
- intros hp r Hp Ready Reg b len c k Alloc Seg.
exact(tracked_apart en log b len _ hp r (proj1(Keep b len Alloc)) Hp Ready Reg c k Seg).
Qed.

Lemma packet_recovery {F}(p x y:state 64 F)parent child bs pl rows n bo arr tx log address builder msg fence first lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record child ->recovery_change x y child ->
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros Before After Fr R Live.
pose proof R as(G0 & D & B & W).
destruct(packet_live_rows p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)
as(L & Rx & Apart).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & ws & H & Al & Cap & _) & _) & _).
refine(fixed_packet_from_rows p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ Apart).
refine(rows_heap_step x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Rx _ ltac:(intros;now rewrite G0) Before After).
constructor;[exact H|unfold heap_ptr_at;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(recovery_low _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.
End Qz29d5.

Module Qz29d6.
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
Import Qzd65 Qz2342 Qz2542 Qz29d5 Qz233e Qz2543 Qz2544 Qz2341 Qz1736 Qz182c Qz8b7 Qzd4 Qz3 Qz1 Qz1e83 Qz2340 Qz499 Qz493 Qz467 Qz325 Qz200f Qz1f4a Qzde Qz8b1 Qz2dd Qzd52 Qz18 Qz81 Qz54 Qz3ab Qzf0d Qz5 Qz670.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Context (origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96).
Let Own:=fun v:state 64 F=>runtime_tables_owning v bs tx msg fence first (packet_allocations origin parked).
Local Lemma journal_region:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.

Let LowFrame:=fun x y:state 64 F=>
(forall low,allocated_through low(globals x) ->allocated_through low(globals y)) /\
(forall b len,packet_allocations origin parked b len ->forall a,contained_word b len a ->
w2n a+8<=scratchStart ->memory y a=memory x a).

Theorem caught_deposit_low(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
Good s ->Own s ->LowFrame s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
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
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }
assert(Rt:runtime_tables_owning h bs tx msg fence first(packet_allocations origin parked)).
{ exact(proj1(recover_records head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs) _ O). }
pose proof(proj2(packet_restore origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
Mh ltac:(lia) Ord Low journal_region Before After E W T Pass
(fun b len A=>ex_intro _ _ (conj Rt A))
(packet_recovery origin s h parked child bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) Before After Fr Fee Prior)))as Words.
split.
- rewrite(proj1 Change),<-(proj1 Fee);exact(proj2(proj2(proj2 High))).
- intros b len A a Cell L;rewrite(recovery_low _ _ _ Fr Change a L),(Words b len A a Cell).
exact(recovery_low _ _ _ Fr Fee a L).
Qed.

Theorem deposit_low_frame (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
Good en ->Own en ->returned_deposit s en mid child message \/LowFrame en mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(failed_replay_path en mid child Me K Ch Fail Pre)as(e & w & E0 & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_ & High & _ & _ & Pass).
split;[exact(proj2(proj2(proj2 High)))|].
intros b len Alloc a Cell L.
exact(proj2(packet_restore origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
Me ltac:(lia) Ord Low journal_region Before After E0 W T Pass (fun c k T=>ex_intro _ _ (conj O T)) La) b len Alloc a Cell). }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_deposit_low en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qz29d6.

Module Qz29d7.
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
Import Qz1597 Qz21de Qz266b Qz25b3 Qz2545 Qz27f8 Qz1736 Qz2804 Qz280e Qz182c Qz2540 Qz200d Qz22eb Qz2344 Qz1f47 Qz184b Qz29c1 Qz29cd Qz29d3 Qz29b9 Qz29c0 Qz253f Qz2548 Qz25a9 Qz21f7 Qz1f4d Qz107e Qz8b7 Qzd4 Qz3 Qz325 Qz44f Qz4a Qz8b1 Qz127b Qz1305 Qz133e Qz18 Qz1311 Qz487 Qzdf7 Qz5d5 Qze93 Qz81 Qz3ab Qz1576 Qz5 Qzdde Qz1e Qz12c1 Qz1631 Qz4f.
Import Qz1376.
Import Qz29d6 Qz29c6 Qz29c7 Qz29cf Qz29bf Qz25ff Qz182f Qz2544 Qz1867 Qz1b67 Qz188c Qz200f Qz1f39 Qzd52 Qz54.
Import Qz29c3 Qz29d1 Qz205d Qz1f4a Qzf0d Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition parked_source (s:S) (rest:list(word 64*word 64)) bs tx msg fence first q:Prop:=
exists p pr b len,List.In(p,pr)rest /\runtime_tables_owning s bs tx msg fence first (packet_allocations s p) /\
packet_allocations s p b len /\contained_word b len q.

Definition keeps_parked (s z:S) parent rest bs tx msg fence first:Prop:=
forall q,older_interval s parent bs tx msg fence first q ->parked_source s rest bs tx msg fence first q ->
memory z q=memory s q.

Theorem failed_creation_slots (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
metered_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
tail_separated s ((parent,prev)::rest) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
return_log s parent prev ->
(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_parked s z parent rest bs tx msg fence first.
Proof.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink) Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed) Fail Fit Before After LogLow Addr Tail LogPlace.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj (proj1 Initial)(conj (proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
assert(Me:mapped en)by(change(mapped(state_frame en));now rewrite Frame).
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
pose proof(reserve_active_packet s bs tx msg fence first parent prev [] Chain Rlog)as Own0.
destruct(deposit_low_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parent
s en mid child message ew (proj1 M) Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s s en parent Frame
(Tail parent prev(or_introl eq_refl)))
(preserve_reservations_frame s en bs tx msg fence first Frame _ Own0))as[Bad|(Grow & LowCells)];[contradiction|].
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

change((exists rv,result=panSem.Return rv) /\resumed_slots s (state_frame z) parent /\full_packet (state_frame z) parent prev /\keeps_parked s (state_frame z) parent rest bs tx msg fence first);rewrite <-End.
refine(creation_dispatch_slots s u last result parent prev child ew bs tx msg fence first (parked_source s rest bs tx msg fence first) Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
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

destruct(failed_arm_slots bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(E0 & Slots).
split;[exact E0|split].
2:{ pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
split.
2:{ intros q Old (park & pr0 & b & len & InRest & Own & Alloc & Cell).
destruct(deposit_low_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s park
s en mid child message ew (proj1 M) Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s s en park Frame
(Tail park pr0 (or_intror InRest)))
(preserve_reservations_frame s en bs tx msg fence first Frame _ Own))as[Bad|(_ & Cells0)];[contradiction|].
rewrite(failed_arm_word bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok _ ((proj1(proj2(proj2(proj2 Ix0)))) _ Own)
b len q Alloc Cell).
rewrite MemX,(Cells0 b len Alloc q Cell (older_low s parent bs tx msg fence first q Old)).
now rewrite(f_equal memory Frame:memory en=memory s). }
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;rewrite(f_equal globals Frame:globals en=globals s)in Grow.
destruct(Grow low Bound)as(h & H & B);exists h;split;[|exact B].
rewrite(f_equal globals X:globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
assert(Dx:memaddrs x=memaddrs s)by exact(eq_trans (f_equal (@memaddrs _ _)X)
(eq_trans(proj1(evaluate_invariants _ _ _ _ Pre))(f_equal (@memaddrs _ _)Frame))).
assert(KeepLow:forall b len,Qz1377.relocated_segment s parent b len ->
forall a,Qz670.contained_word b len a ->Qz136c.owned_packet_cell s parent a ->memory x a=memory s a).
{ intros b len Rel a C W;rewrite MemX,(LowCells b len (or_introl Rel) a C).
- now rewrite(f_equal memory Frame:memory en=memory s).
- destruct(reserved_allocated s parent prev b len a (full_pair _ _ _ Pk) Rel C)as(h & _ & Bound & Cap).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr Dx GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia) KeepLow)as(Cx & Px & _).
refine(failed_arm_full bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Cx _ Px).
refine(log_slots s x parent prev _ LogPlace);intros i I;unfold gas_cell;rewrite MemX;apply Slot;lia. }
refine(slot_prefix s mid y parent _ Slots).
intros i I;apply Slot;lia.
Qed.

Theorem normal_finish_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
return_log s parent prev ->
(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_parked s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow LogPlace.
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

change((exists rv,result=panSem.Return rv) /\resumed_slots s (state_frame z) parent /\full_packet (state_frame z) parent prev /\keeps_parked s (state_frame z) parent rest bs tx msg fence first);rewrite <-End.
refine(creation_dispatch_slots s u last result parent prev child ew bs tx msg fence first (parked_source s rest bs tx msg fence first) Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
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

assert(Lx0:return_log x parent prev).
{ refine(log_slots s x parent prev _ LogPlace);intros i I;unfold gas_cell;rewrite MemX;apply Slot;lia. }
destruct(creation_success_slots head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok Lx0)as(E0 & Slots & PacketY & KeepY).
split;[exact E0|split;[refine(slot_prefix s x y parent _ Slots)|split;[exact PacketY|]]].
2:{ intros q Old _.
refine(older_compose s x y parent bs tx msg fence first (proj1(proj2(proj2(proj2 Ix0)))) _ _ KeepY q Old).
- refine(parked_allocations_high s x child parent prev _ Fr Ahead Pk).
intros a Bound;rewrite MemX;apply Hi;[destruct Fc as(Pf & _);lia|exact Bound].
- intros a (owns & b & len & Rt & O & H & C & _);rewrite MemX;exact(LowCells owns Rt b len O H a C). }
intros i I;unfold gas_cell;rewrite MemX;apply Slot;lia.
Qed.

Theorem normal_selection_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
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
return_log s parent prev ->
(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_parked s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LogPlace.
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
refine(normal_finish_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow LogPlace).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.

Theorem selected_finish_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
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
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
tail_separated s ((parent,prev)::rest) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_parked s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary Tail.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ enough(H:(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_older s z parent bs tx msg fence first).
{ destruct H as(Rv & Sl & Pk & W);split;[exact Rv|split;[exact Sl|split;[exact Pk|]]].
intros q Old _;exact(W q Old). }
refine(message_finish_slots bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start head before s z
child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J & e & r & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite (proj1(proj2(proj2 EnLink))) in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
assert(LogPlace:return_log s parent prev).
{ pose proof(proj1(proj1(proj1 Boundary)))as(_ & All).
pose proof Return as(Chain & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(All child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(log_slots before s parent prev _ (ex_intro _ l(conj Slot Place))).
intros i J;unfold gas_cell;apply(proj1 Protection).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(normal_selection_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow LogPlace).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(epilogue_chain start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(failed_creation_slots before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail Fit Before After Low Addr Tail LogPlace).
exact(metered_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qz29d7.

Module Qz29d8.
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
Import Qzf64 Qzd65 Qz28c8 Qz1833 Qz1736 Qz2060 Qz205f Qz2012 Qz205d Qz182c Qz2515 Qz25ff Qz184b Qz21f7 Qz1f4d Qz8b7 Qz464 Qz1f4a Qz1bc Qz3d1 Qz8b1 Qzd52 Qz133e Qz18 Qz1b65 Qz54 Qz1981 Qz5 Qz3b9 Qz1375 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem cleanup_tail_live (pre x ep en:S) child rec parent prev kind message rest:
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
return_parent pre en child rec parent prev kind message rest ->
tail_separated en ((parent,prev)::rest) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
destruct Target as((Act & Cur & Chain) & _ & _ & _ & Floor & Gap & Above & Fp & _).
assert(Ch:current_chain x child rec ((parent,prev)::rest)).
{ unfold current_chain;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(spill_chain_memory pre x _ _ _ (f_equal memory X) Chain))). }
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold active_child in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ (proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros p pr I.
destruct(saved_parent_index p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof(pass_end x ep en log Same Pass)as PassEnd.
assert(Single:reserved_chain x bs tx msg fence first [(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros q h [Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(reserve_active_packet x bs tx msg fence first p pr [] Single Logx)as Own.
destruct(nested_records_above _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:above_active_frame x en child).
{ intros a H;apply(proj1 Hentry);change(w2n heap_limit)with scratchStart;lia. }
pose proof(parked_allocations_high x en child p pr Hi Fr AboveP (Tl p pr I))as Back.
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(packet_replay x ep en p bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)
M ltac:(lia) Addr Low Reg Before After Epi Same PassEnd _ Live).
intros b len Alloc;pose proof(Back b len Alloc)as Old.
split;[exact Old|exists(packet_allocations x p);auto].
Qed.
End Entry.
End Qz29d8.

Module Qz29d9.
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
Import Qz1833 Qz2011 Qz1736 Qz2060 Qz205f Qz2012 Qz182c Qz2515 Qz184b Qz21f7 Qz1f4d Qz8b7 Qz46d Qz464 Qz1f4a Qz1376 Qz3d1 Qz8b1 Qz1466 Qzd52 Qz133e Qz18 Qz1b65 Qz54 Qz1377 Qz5 Qz3b9 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import alignment.

Local Opaque evaluate guest_table.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem epilogue_packets (pre x ep en:S) child rec parent prev kind message rest:
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
return_parent pre en child rec parent prev kind message rest ->
tail_full en ((parent,prev)::rest).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
destruct Target as((Act & Cur & Chain) & _ & _ & _ & Floor & Gap & Above & Fp & _).
assert(Ch:current_chain x child rec ((parent,prev)::rest)).
{ unfold current_chain;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(spill_chain_memory pre x _ _ _ (f_equal memory X) Chain))). }
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold active_child in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ (proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R).
pose proof Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct Hentry as(H & _ & D & Grow).
refine(tail_full_reserved x en root stack child rec _ h N Tl Ph D Grow _ _).
- intros a A;apply H;change(w2n heap_limit)with scratchStart;lia.
- intros p pr b len I Rel.
destruct(R p pr (or_intror I) b len Rel)as(O & _).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof Live as(prior & Rm & Fl & Clear).
assert(Old:packet_allocations x p b len)by(now left).
destruct(Bounds b len O)as(Lo & Size & Fit0).
pose proof(packet_journal x p bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) b len Live Old)as Apart.
pose proof(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(registered_storage_table prior) Rm Rt O Apart (fun _ T=>T) (fun top q P Ready0 Q d m S0=>Clear top q P Ready0 Q b len d m Old S0))as Group.
assert(FitAll:forall u,heap_ptr_at x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit0. }
exact(proj2(pass_end x ep en log Same Pass b len _ Lo Size FitAll Group)).
Qed.
End Entry.
End Qz29d9.

Module Qz29da.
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
Import Qzf64 Qzd65 Qz28c8 Qz1833 Qz1736 Qz2060 Qz205f Qz2012 Qz205d Qz182c Qz2515 Qz25ff Qz184b Qz21f7 Qz1f4d Qz8b7 Qz464 Qz1f4a Qz1bc Qz3d1 Qz8b1 Qzd52 Qz133e Qz18 Qz1b65 Qz54 Qz1981 Qz5 Qz3b9 Qz1375 Qz4f.
Import Qz4a Qz29d7 Qz29bc Qz28ca Qz29c3 Qz1376 Qz1377 Qzd4 Qzde.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1659 Qzf0d Qz182f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma parked_relocated {F}(s t:state 64 F)ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->
forall b len,relocated_segment t parent b len ->relocated_segment s parent b len.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(relocated_back_five s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma returned_parked (start x en z:S) child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
readable_launcher bs tx msg fence first x ->
return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->preserves_reservations x en bs tx msg fence first ->
ordered_head x ->keeps_parked en z parent rest bs tx msg fence first ->
forall p pr,List.In(p,pr)rest ->parked_words en z p.
Proof.
intros (Head & _) Ready Target Hentry Pass.
destruct(readable_same bs tx msg fence first x x eq_refl Ready)as(_ & _ & Fields & _).
pose proof(proj1 Target)as Ch.
destruct Target as(_ & _ & _ & _ & Floor & Gap & Above & Fp & _).
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold active_child in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ (proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros Order Kept p pr InRest b len Rel q Cell.
assert(I:List.In(p,pr)((parent,prev)::rest))by now right.
destruct(saved_parent_index p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
assert(Single:reserved_chain x bs tx msg fence first [(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros other h [Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(reserve_active_packet x bs tx msg fence first p pr [] Single Logx)as Own.
destruct(nested_records_above _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:above_active_frame x en child).
{ intros a H;apply(proj1 Hentry);change(w2n heap_limit)with scratchStart;lia. }
pose proof(parked_allocations_high x en child p pr Hi Fr AboveP (Tl p pr I))as Back.
pose proof(runtime_table_restriction en bs tx msg fence first _ _ Back (Pass _ Own))as Re.
assert(Alloc:packet_allocations en p b len)by now left.
apply Kept.
- exists (packet_allocations en p),b,len;split;[exact Re|split;[exact Alloc|split]].
+ destruct Single as(o & Rt & R).
exact(proj2(R p pr (or_introl eq_refl) b len (parked_relocated x en child p pr Hi Fr AboveP (Tl p pr I) b len Rel))).
+ split;[exact Cell|].
intros d k ParentAlloc.
exact(proj2(proj1(proj1(Order child rec _ Ch))) d k
(parked_allocations_high x en child parent prev Hi Fp Above (Tl parent prev (or_introl eq_refl)) d k ParentAlloc)
p pr InRest b len (Back b len Alloc)).
- exists p,pr,b,len;exact(conj InRest(conj Re(conj Alloc Cell))).
Qed.
End Qz29da.

Module Qz29db.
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
Import Qz21de Qz266b Qz2338 Qz25e6 Qz2812 Qz2813 Qz1736 Qz182c Qz2515 Qz184b Qz29b8 Qz29bd Qz29d7 Qz3 Qz44f Qz1b9 Qz1b3 Qz1b4 Qzd52 Qzf Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz1631.
Import Qz28ca Qz28c9.
Import Qz29d8 Qz31b.
Import Qz22eb Qzd4 Qz29d9 Qz29da.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_payload input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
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
w2n msg+176<=scratchStart ->
ordered_head pre ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->resumed_payload pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Ord Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
refine(payload_cleanup start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank (proj1 Sep) Ord Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(path_clock_bound _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(cleanup_tail_live start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest (path_mapped _ _ _ _ Mp Site)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same Return)as Tail.
pose proof(epilogue_packets start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest (path_mapped _ _ _ _ Mp Site)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same Return)as Packets.
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
refine(conj Room(conj Entry _)).
assert(Loc:kind=n2w 2 ->readable_target bs tx msg fence first pre child /\gas_cell pre child 112=panSem.Word message).
{ intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct(selected_finish_slots input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary Tail)as(Rv & Sl & Pk & Keep).
refine(conj Rv(conj Sl(conj Pk(conj Packets _)))).
exact(returned_parked start pre en z child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Sep Ready Return Protection Pass Ord Keep).
Qed.
End Qz29db.

Module Qz29dc.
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

Import Qz1597 Qz188e Qz27f5 Qz2512 Qz1736 Qz182c Qz184b Qz29ba Qz253f Qz21f7 Qz1f4d Qzd4 Qz46c Qz325 Qz4a Qz1b9 Qz1b3 Qz1b4 Qz3d1 Qzd52 Qzf Qz18 Qz1b67 Qz188c Qz5d5 Qz15af Qze93 Qz54 Qz5 Qz1e Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition resumed_packet (x y:S):Prop:=
forall child rec p r tail,current_chain x child rec ((p,r)::tail) ->
startup_stack y p r /\ bank_excludes_record y p r /\packet_state y p r tail /\
exists l,bank_placement y p r l /\gas_cell y p 88=panSem.Word l.

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem resume_cleanup (x y:S) lower j:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock x ->
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->packet_full_head start x ->
resumed_packet x y ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
packet_full_head start y.
Proof.
intros Mstart Base U0 P0 Time M Gx Lx Fit Small Before After Low Addr Bank Full Next Credit Run On Clean.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->packet_full_head start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
pose proof Parent as(Chain & _ & _ & _ & Lo & ChildGap & Above & Fr & Gap & _).
destruct(Next child rec p r tail Chain)as(St & Ex & Pk & Slot).
assert(Placed:driver_stack_placed y)by(exists p,r;refine(conj Fr(conj _ (conj Gap St)));lia).
destruct(saved_exit_suffix en z y p r bs tx msg fence first Small (mapped_preserved _ _ _ _ Call Me) Placed Suffix Exit)
as((_ & Obs & _) & _).
refine(resume_packet start x y lower child rec p r tail Mstart Base U0 P0 Time _ Full Chain _ St Ex Pk Slot).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock y<=clock x-1)in Ct;lia.
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n heap_limit)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt p);lia)|];lia. }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz29dc.

Module Qz29dd.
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

Import Qz2093 Qz27eb Qz2512 Qz1736 Qz2092 Qz182c Qz184b Qz253f Qz21f7 Qz1f4d Qzd4 Qz46c Qz1899 Qz325 Qz1bc Qz1b9 Qz1b3 Qz1b4 Qzd52 Qzf Qz18 Qz1374 Qz15af Qz81 Qz54 Qz5 Qz3c3.
Import Qz464.
Import Qz266b Qz292e Qz292d Qz27f5 Qz28ca Qz2515 Qz1be6 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz29b8 Qz29dc Qz3d1 Qz3b9 Qz8b1.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem partition_cleanup (x y:S) hp j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
resumed_payload x y ->
readable_launcher bs tx msg fence first x ->ordered_head x ->heap_ptr_at x hp ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz325.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z p r ->return_origin x z p hp) ->resumed_packet x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->resumed_packet x y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1 & R1 & Sp).
pose proof Current as(C2 & R2 & Sp2).
rewrite C1 in C2;injection C2 as <-;rewrite R1 in R2;injection R2 as <-.
pose proof(chain_determined _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as <- <- <-.
destruct(Next child rec p r tail (proj1 Parent))as(St & Ex & _ & _ & Slot).
refine(conj St(conj Ex(conj _ Slot))).
exact(return_partition start x en z y child rec p r tail bs tx msg fence first hp
Full Next (proj1 Parent) Protection Read Old Heap Small (mapped_preserved _ _ _ _ Call Me) Suffix
Exit
(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz29dd.

Module Qz29de.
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
Import Qz2813 Qz294d Qz294e Qz294f Qz28ca Qz2512 Qz1b9 Qz1b4 Qzf Qz4f Qz159.
Import Qz2937 Qz182f.
Import Qz29b8 Qz29dc Qz29dd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_partition input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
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
w2n msg+176<=scratchStart ->ordered_head pre ->
resumed_payload pre post ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->resumed_packet pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp & o & f & w & Ptr & _ & Cap & _).
refine(partition_cleanup start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j
Mp Gp Lp Fit Small Before After Low Addr Bank (proj1 Sep) Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(epilogue_origin start pre en z child rec parent prev kind message rest bs tx msg fence first hp (proj1 Sep) Return Protection Ptr Cap _).
intros h H.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
apply (forget_backing en z parent h bs tx msg fence first).
refine(selected_finish_origin input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0 & _ & _ & _ & H0 & _ & Limit & _);unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qz29de.

Module Qz29df.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1b6d Qz182f Qz184b Qz253d Qz21f7 Qzd4 Qz1893 Qz188f Qz4a Qzde Qz1376 Qz8b1 Qz2c Qz1b67 Qz1be6 Qz1981 Qz1377 Qz5 Qz3b9 Qz3ca Qz1375 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma parked_segment_back {F}(s t:state 64 F)ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->
forall b len,relocated_segment t parent b len ->relocated_segment s parent b len.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }

apply(relocated_back_five s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.

Lemma return_ancestors (start x en y:S) child rec parent prev rest kind message bs tx msg fence first:
reserved_full_head start x bs tx msg fence first ->packet_full_head start y ->
return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->preserves_reservations x en bs tx msg fence first ->
saved_return_fields en y parent prev bs tx msg fence first ->
reserved_chain y bs tx msg fence first [(parent,prev)] ->
reserved_full_head start y bs tx msg fence first.
Proof.
intros ((B & Per) & All) Next Par (High & _) Pass ((A & Cur & _) & Obs & Pres & _) (own & Rt & Single).
pose proof Par as(Cs & _ & _ & _ & Lo & Gap & CAbove & Fr & Room & _).
destruct(Per child rec _ Cs)as((l & _ & (_ & Full & _) & _) & _).
destruct(All child rec _ Cs)as(X & Old & Reg).
split;[exact Next|].
intros p b others (Ep & Rp & Sp1).
destruct B as(c & r & tail & root & stack & ((Ec & Rc & _) & _) & N & Sp & _).
pose proof Cs as(E & R & Chain).
unfold active_child in Ec,E,A,Ep;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
assert(O:observed_equal x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n heap_limit)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(nested_link_cells _ _ _ _ _ NP)as(Links & _).
pose proof(transport_spill_links x y parent prev _ _ SpP Links O)as Sy.
pose proof(chain_determined _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists(fun a n=>own a n \/ X a n);split.
- exact(join_reservations y bs tx msg fence first own X Rt (Pres X(Pass X Old))).
- intros q v [Same|I] base len Rel.
+ destruct(Single q v (or_introl Same) base len Rel);auto.
+ destruct(nested_records_above _ _ _ _ _ NP q v I)as(Above & Fq).
assert(Hi:above_active_frame x y parent).
{ intros a H;apply O;split;[now right|intro Bad;subst a].
rewrite frame_slot_offset in H by(pose proof(w2n_lt parent);lia);lia. }
destruct(Reg q v (or_intror(or_intror I)) base len
(parked_segment_back x y parent q v Hi Fq Above (Full q v (or_intror I)) base len Rel));auto.
Qed.
End Qz29df.

Module Qz29e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1b6d Qz182f Qz184b Qz253d Qz21f7 Qzd4 Qz1893 Qz188f Qz4a Qzde Qz1376 Qz8b1 Qz2c Qz1b67 Qz1be6 Qz1981 Qz1377 Qz5 Qz3b9 Qz3ca Qz1375 Qz4f.
Import Qz3d1 Qz28e5 Qz2515 Qz22e0 Qzf0d Qz1f4a Qz2937 Qz1f47 Qz253f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.


Lemma unique_segment (s:S) ev b len d size:
relocated_segment s ev b len ->relocated_segment s ev d size ->b=d /\len=size.
Proof.
intros(t & k & n & o & c & P & K & N0 & O & C & Small & _ & -> & End)
(v & x & y & z & q & V & X & _ & Z & Q & Bound & _ & -> & Last).
rewrite P in V;injection V as <-.
rewrite K in X;injection X as <-.
rewrite O in Z;injection Z as <-.
rewrite C in Q;injection Q as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|lia].
Qed.

Lemma reserve_single (s z t:S) child top ev rec tail bs tx msg fence first hp:
current_chain s child top ((ev,rec)::tail) ->
readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((child,top)::(ev,rec)::tail) ->
full_packet t ev rec ->
preserves_reservations s t bs tx msg fence first ->
preserves_reservations z t bs tx msg fence first ->
(forall b len,packet_allocations t ev b len ->packet_allocations z ev b len) ->
backed_origin s z ev hp bs tx msg fence first ->
reserved_chain t bs tx msg fence first [(ev,rec)].
Proof.
intros Chain (_ & _ & Saved & _) (X & Rt & Old) (tab & k & n & o & c & size & stride & Sl & Ready & _) Pass Last Back Origin.
destruct(classic(exists b len,relocated_segment t ev b len))as[(b & len & Seg)|None].
2:{ exists X;split;[exact(Pass X Rt)|].
intros p r [E|[]] b len Rel;injection E as <- <-;exfalso;apply None;now exists b,len. }
assert(One:w2n msg+176<=w2n b /\exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns b len).
{ destruct(Origin b len (Back b len (or_introl Seg)))as[[Del|(l & cap & Slot & D & C & Sm & Low & ->)]|(_ & New)].
- destruct(Old ev rec (or_intror(or_introl eq_refl)) b len Del)as(O & H).
split;[exact H|exists X;exact(conj(Pass X Rt)O)].
- destruct(Saved top ev ltac:(exists child,top,((ev,rec)::tail);split;[exact Chain|now left]))as((_ & _ & Logs) & _).
destruct(Logs l b cap Slot D C Sm Low)as(H & Y & R & O).
split;[exact H|exists Y;exact(conj(Pass Y R)O)].
- destruct(Pass X Rt)as(h & _ & _ & _ & Ptr & _).
destruct(New(proj1(ready_extent t ev tab k n o c size stride Sl Ready h Ptr b len Seg)))as(H & Y & R & O).
split;[exact H|exists Y;exact(conj(Last Y R)O)]. }
destruct One as(H & Y & R & O);exists Y;split;[exact R|].
intros p r [E|[]] d width Rel;injection E as <- <-.
destruct(unique_segment t ev b len d width Seg Rel)as[<- <-];auto.
Qed.
End Qz29e0.

Module Qz29e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1b6d Qz28ca Qz205d Qz2515 Qz1893 Qz188f Qz1f4a Qz4a Qz1376 Qz3d1 Qz8b1 Qz1374 Qz2c Qz188c Qze93 Qz1981 Qz5 Qz3b9 Qz3ca Qz159 Qz1375.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Qz28cc Qz253f Qz292b Qz292a Qz184b Qz1f4d Qz18 Qzd4 Qzde Qz4f Qz188a Qz15af Qz1be6 Qz1b65 Qz189f Qz292c Qz20a8 Qz54 Qz1899 Qz46c.


Import Qz29df Qz29e0 Qz21f7 Qz2937 Qz182f Qz253d Qz1b67 Qz2233.
Lemma reserve_return (start s en z t:S) child top ev rec tail bs tx msg fence first hp kind message:
reserved_full_head start s bs tx msg fence first ->
packet_full_head start t ->
return_parent s en child top ev rec kind message tail ->epilogue_protected s en ->
readable_launcher bs tx msg fence first s ->
w2n msg+176<=scratchStart ->mapped z ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
saved_exit en z ev rec bs tx msg fence first ->
preserves_reservations s en bs tx msg fence first ->
backed_origin en z ev hp bs tx msg fence first ->
reserved_full_head start t bs tx msg fence first.
Proof.
intros Old Next Parent Prot Read Low M End Exit Pass Origin.
pose proof Next as((e & q & rest & rt & st & Post & Nt & Sp & _) & Xt).
pose proof(proj1 Post)as(E & R & _).
destruct(nested_frame_geometry _ _ _ Nt)as((Fr & Gap & _) & _).
assert(St:driver_stack_placed t).
{ exists e,q;exact(conj Fr(conj(executing_stack_floor t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt & T) & _).
pose proof(proj1(saved_exit_suffix en z t ev rec bs tx msg fence first Low M St End Exit))as Fields.
refine(return_ancestors start s en t child top ev rec tail kind message bs tx msg fence first Old Next Parent Prot Pass Fields _).
pose proof Fields as(New & Obs & Pres & _).
pose proof New as(A & B & _);unfold active_child in A,E.
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(proj1 Parent)as Current.
destruct Old as((_ & Per) & All).
refine(reserve_single s z t child top ev rec tail bs tx msg fence first hp Current Read (All child top _ Current)
(proj1(proj1(proj2 T))) (preserve_reservations_trans s en t _ _ _ _ _ Pass Pres) _ _ _).
- assert(Id:saved_exit z z ev rec bs tx msg fence first).
{ refine(conj(proj1 Exit)(conj(proj1(proj2 Exit))(conj _(conj _(conj _ _)))));[intros a W;reflexivity|intros owns Rt;exact Rt|intros;reflexivity|intros;reflexivity]. }
exact(proj1(proj2(proj2(proj1(saved_exit_suffix z z t ev rec bs tx msg fence first Low M St End Id))))).
- intros b len Alloc.
refine(proj1(packet_header_band_back z t ev rec Fr (proj1(proj1(proj2 T))) _) b len Alloc).
intros a Watch.
destruct End as[F|(h & u & H & Run & U)].
+ now rewrite(f_equal (@memory 64 _) F:memory t=memory z).
+ assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(L:startup_stack u ev rec)by(change(startup_stack(state_frame u)ev rec);now rewrite <-U).
rewrite(f_equal (@memory 64 _) U:memory t=memory u),<-(f_equal (@memory 64 _) H:memory h=memory z).
exact(proj2(proj2(catch_observed h u ev rec Mh Fr Gap L Run)) a (or_introl Watch)).
- intros b len Alloc;destruct(Origin b len Alloc)as[Prev|Fresh];[left|now right].
destruct(Per child top _ Current)as((l & _ & (_ & Tail & _) & _) & _).
refine(packet_headers_preserved s en ev rec Fr (Tail ev rec (or_introl eq_refl)) _ b len Prev).
intros p _ W;exact(proj1 Prot p W).
Qed.
End Qz29e1.

Module Qz29e2.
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

Import Qz2093 Qz27eb Qz2512 Qz1736 Qz2092 Qz182c Qz184b Qz253f Qz21f7 Qz1f4d Qzd4 Qz46c Qz1899 Qz325 Qz1bc Qz1b9 Qz1b3 Qz1b4 Qzd52 Qzf Qz18 Qz1374 Qz15af Qz81 Qz54 Qz5 Qz3c3.
Import Qz464.
Import Qz266b Qz292e Qz292d Qz27f5 Qz28ca Qz2515 Qz1be6 Qz159.
Import Qz1b67 Qz2937 Qz182f Qz29e1 Qz188e Qz292b Qz1376 Qz8b1 Qze93.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_view (start y z:S):
packet_full_head start y ->
(state_frame y=state_frame z \/
exists (h u:S),mapped h /\state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
forall ev rec,active_child z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros ((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv) Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev & Cur & _).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l & _ & (Full & _) & Bank & Slot) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Obs:active_child z e /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\
forall a,return_observed e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h & u & M & H & Run & Y)].
- unfold active_child;rewrite <-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:startup_stack u e r)by(change(startup_stack(state_frame u)e r);rewrite <-Y;exact St).
destruct(catch_observed h u e r M Fr Gap Su Run)as(Ah & Ch & Words).
unfold active_child;rewrite <-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae & Cr & Words);unfold active_child in Ae,A;rewrite A in Ae;injection Ae as <-;rewrite C in Cr;injection Cr as <-.
exists y,l;auto.
Qed.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem cleanup_reservation (x y:S) j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
packet_full_head start y ->
readable_launcher bs tx msg fence first x ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz325.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z p r ->preserves_reservations x en bs tx msg fence first /\exists hp,backed_origin en z p hp bs tx msg fence first) ->reserved_full_head start y bs tx msg fence first.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->reserved_full_head start y bs tx msg fence first).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
assert(View:return_view z p r).
{ refine(packet_view start y z
Next _ p r (proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h & u & H & Catch & U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Call Me). }
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)
as(Pass & hp & Back).
exact(reserve_return start x en z y child rec p r tail bs tx msg fence first hp kind m Full Next Parent Protection Read
Small (mapped_preserved _ _ _ _ Call Me) Suffix Exit Pass Back). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz29e2.

Module Qz29e3.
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

Import Qz29bf Qz107e Qz8b7 Qz46c Qz17c Qz2ee Qz3c8 Qz200f Qz2c2 Qz8b1 Qzd52 Qz18 Qz15af Qz54 Qz1576 Qz5 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Catch.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Context (origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo).

Lemma frozen_catch (s t:state 64 F):
mapped s ->driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
Frozen s ->Frozen t.
Proof.
intros Ms Stack Run Storage.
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
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _).
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s (set_locals(locals s)u) parked D Bt _ (fun a L=>Words a ltac:(lia)) Storage).
intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.

Lemma frozen_suffix (z t:state 64 F):
mapped z ->driver_stack_placed t ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
Frozen z ->Frozen t.
Proof.
intros M Pl [E|(h & u & H & Run & U)] Live.
- exact(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z t parked E Live).
- refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked U _).
refine(frozen_catch h u _ _ Run (frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z h parked H Live)).
+ change(mapped(state_frame h));now rewrite H.
+ change(driver_stack_placed(state_frame u));now rewrite <-U.
Qed.
End Catch.
End Qz29e3.

Module Qz29e4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1b6d Qz182f Qz184b Qz253d Qz21f7 Qzd4 Qz1893 Qz188f Qz4a Qzde Qz1376 Qz8b1 Qz2c Qz1b67 Qz1be6 Qz1981 Qz1377 Qz5 Qz3b9 Qz3ca Qz1375 Qz4f.
Import Qz1374 Qz205d Qz1f4a Qz200f Qz8b7 Qz3d1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma parked_allocations_forward {F}(s t:state 64 F)ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->
forall b len,packet_allocations s parent b len ->packet_allocations t parent b len.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' & c & P & Data & Cap & Small & Heap & ->)].
- left;apply(relocated_back_five t s parent tab b len);[rewrite High by lia;exact Tab|symmetry;apply(High parent 136);lia| |exact T].
intros i Ii;symmetry;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite L in P;injection P as <-.
right;exists l,c;rewrite (High parent 88 ltac:(lia)ltac:(lia)), (High l 0 ltac:(lia)ltac:(lia)), (High l 16 ltac:(lia)ltac:(lia)).
auto 8.
Qed.

Lemma unfreeze_tail (start en y:S) parent prev tail bs pl rows n bo arr tx log buf address msg fence first lo:
packet_full_head start y ->current_chain y parent prev tail ->
observed_equal en y parent prev ->
(forall p r,List.In(p,r)tail ->
packet_live en y p bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo) ->
tail_separated y tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros ((ev & rec & rest & root & stack & ((A & C & _) & _) & N & Sp & _) & All) Ch Obs Frozen.
destruct(All parent prev tail Ch)as((l & _ & (_ & Tl & _) & _) & _).
destruct Ch as(E & R & Chain).
unfold active_child in E,A;rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst rest.
assert(Hi:above_active_frame y en parent).
{ intros a H;symmetry;apply Obs;split;[now right|intro Bad;subst a].
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros p r I.
destruct(Frozen p r I)as(prior & St & Fl & Apart).
exists prior;split;[exact St|split;[exact Fl|]].
destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
intros h q P Q Reg b len d k Alloc.
exact(Apart h q P Q Reg b len d k (parked_allocations_forward y en parent p r Hi Fr Above (Tl p r I) b len Alloc)).
Qed.
End Qz29e4.

Module Qz29e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1b6d Qz182f Qz184b Qz253d Qz21f7 Qzd4 Qz1893 Qz188f Qz4a Qzde Qz1376 Qz8b1 Qz2c Qz1b67 Qz1be6 Qz1981 Qz1377 Qz5 Qz3b9 Qz3ca Qz1375 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Qz29e3 Qz29e4 Qz253f Qz292b Qz1374 Qz18 Qz15af Qz188a Qz1899 Qz46c Qze93 Qz54 Qz1f4a Qz200f Qz8b7 Qz205d Qz3d1 Qzd52.

Lemma return_tail (start x en z y:S) child rec parent prev rest kind message bs pl rows n bo arr tx log buf address msg fence first lo:
packet_full_head start x ->packet_full_head start y ->
return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n msg+176<=scratchStart ->mapped z ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
saved_exit en z parent prev bs tx msg fence first ->
(forall q v,List.In(q,v)rest ->
packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo) ->
forall p b others,current_chain y p b others ->
tail_separated y others bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros (B & Per) Next Par (High & _) Before After Low M End Exit Frozen.
pose proof Next as((e & q & older & rt & st & Post & Nt & _ ) & _).
destruct(nested_frame_geometry _ _ _ Nt)as((F & Space & _) & _).
assert(St:driver_stack_placed y).
{ exists e,q;exact(conj F(conj(executing_stack_floor y e q Post)(conj Space(proj1 Post)))). }
pose proof(proj1(saved_exit_suffix en z y parent prev bs tx msg fence first Low M St End Exit))as ((A & Cur & _) & Obs & _).
clear e q older rt st Post Nt F Space.
pose proof Par as(Cs & _ & _ & _ & Lo & Gap & CAbove & Fr & Room & _).
intros p b others (Ep & Rp & Sp1).
destruct B as(c & r & tail & root & stack & ((Ec & Rc & _) & _) & N & Sp & _).
pose proof Cs as(E & R & Chain).
unfold active_child in Ec,E,A,Ep;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
assert(O:observed_equal x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n heap_limit)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(nested_link_cells _ _ _ _ _ NP)as(Links & _).
pose proof(transport_spill_links x y parent prev _ _ SpP Links O)as Sy.
pose proof(chain_determined _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
refine(unfreeze_tail start en y parent prev _ bs pl rows n bo arr tx log buf address msg fence first lo Next (conj A(conj Cur Sy)) Obs _).
intros f v I.
exact(frozen_suffix bs pl rows n bo arr tx log buf address msg fence first lo Before After en f z y M St End (Frozen f v I)).
Qed.
End Qz29e5.

Module Qz29e6.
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

Import Qz2093 Qz27eb Qz2512 Qz1736 Qz2092 Qz182c Qz184b Qz253f Qz21f7 Qz1f4d Qzd4 Qz46c Qz1899 Qz325 Qz1bc Qz1b9 Qz1b3 Qz1b4 Qzd52 Qzf Qz18 Qz1374 Qz15af Qz81 Qz54 Qz5 Qz3c3.
Import Qz464.
Import Qz266b Qz292e Qz292d Qz27f5 Qz28ca Qz2515 Qz1be6 Qz159.
Import Qz1b67 Qz2937 Qz182f Qz29e1 Qz188e Qz292b Qz1376 Qz8b1 Qze93.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz29e5 Qz205d Qz1f4a Qz200f Qz8b7 Qz3d1 Qz3b9 Qz1375.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Local Abbreviation Tails:=(fun y:S=>forall e c older,current_chain y e c older ->
tail_separated y older bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).
Theorem cleanup_tail (x y:S) j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
packet_full_head start y ->
readable_launcher bs tx msg fence first x ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz325.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(forall q v,List.In(q,v)tail ->
packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)) \/ Tails y) ->Tails y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->Tails y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as[Keep|Direct];[|exact Direct].
exact(return_tail start x en z y child rec p r tail kind m bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(proj1 Full) Next Parent Protection Before After Small (mapped_preserved _ _ _ _ Call Me) Suffix Exit Keep). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz29e6.

Module Qz29e7.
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
Import Qz238c Qz293a Qz29bf Qz2548 Qz25a9 Qz21a9 Qz8b7 Qzd4 Qz492 Qz2b5 Qz1317 Qz131b Qz2b4 Qz200f Qz4a Qzde Qz8b1 Qz1305 Qzd52 Qz477 Qz18 Qz494 Qz48c Qze93 Qz5 Qz1577 Qz238b Qz1331.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem result_frozen (origin s t:S) parked p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow Init.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(retdata_heap_step s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp & top & Step & Saved).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8)(message_result_push p) _ u t _ (proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked D B K Keep _).
exact(frozen_heap bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s u parked hp top Step
(fun k I=>Saved k (or_intror I)) Init).
Qed.

Theorem creation_result_frozen (origin s t:S) parked ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Init.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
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
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite frame_slot_offset in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals _ _) End:globals t=globals z),<-G.
refine(full_globals_sound k _ (preserves_key_sound k 8) push_address _ x z _ (proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked
(eq_trans(f_equal (@memaddrs _ _) End)(eq_trans D Dx)) (eq_trans(f_equal (@be _ _) End)(eq_trans B Bx)) K _ Init).
intros a Fit;rewrite(f_equal (@memory _ _) End:memory t=memory z);exact(W a Fit).
Qed.
End Qz29e7.

Module Qz29e8.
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

Import Qz29bf Qz21a9 Qz8b7 Qz2b5 Qz131b Qz2b4 Qz200f Qz4a Qzde Qz2c8 Qz17b Qz8b1 Qzd52 Qz18 Qze67 Qz81 Qz5 Qz1314 Qz17a.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Suffix.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Context (origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address
(Qz8b7.BuilderKeyBuffer buf) msg fence first lo).

Lemma refund_frozen (a c:state 64 F) parent:
frame_record parent ->mapped a ->active_child a parent ->evaluate(failed_accounting,a)=(None,c) ->
Frozen a ->Frozen c.
Proof.
intros Fr M A Account Live.
pose proof(failed_accounting_key a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k (proj1 M) Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin a c parked D B (fun k _=>Keys k) _ Live).
intros p Bound;apply(failed_accounting_frame a c parent None (proj1 M) A Account).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia].
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_frozen (s t:state 64 F) ev r:
mapped s ->frame_record ev ->active_child s ev ->evaluate(cleanup_release,s)=(r,t) ->Frozen s ->Frozen t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked Dom Be Keys _ Gi).
intros;apply HK;lia.
Qed.

Lemma copy_frozen (x s:state 64 F) (ev rec:word 64):
mapped x ->w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->Frozen x ->Frozen s.
Proof.
intros Mx Gap Range Copy Gi.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin x s parked Dx Bx _ _ Gi).
- intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ I) x s _ (proj1 Mx) Copy).
- intros;apply K;now left.
Qed.
End Suffix.
End Qz29e8.

Module Qz29e9.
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
Import Qz266b Qz2944 Qz182c Qz204b Qz184b Qz2677 Qz29e7 Qz29be Qz29bf Qz29e8 Qz1f46 Qz107e Qz8b7 Qzef6 Qzf0c Qzd4 Qz1 Qz131b Qz2b4 Qz200f Qzf2 Qzde Qz1376 Qz3d1 Qz8b1 Qz127b Qz1305 Qzd52 Qz133e Qz18 Qz1311 Qz487 Qz494 Qz48c Qz10 Qz1364 Qz54 Qz1576 Qz1981 Qz5 Qzdde Qzc Qz12c1 Qz1347 Qzebc.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma failed_frozen (origin s u a c:S) parked child parent previous:
let builder:=BuilderKeyBuffer buf in
let Good:=fun v:S=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
mapped u ->has_word u(strlit "child")child ->frame_record parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(rollback_child_call,u)=(None,a) ->evaluate(failed_accounting,a)=(None,c) ->
Good u ->Good c.
Proof.
intros builder Good BL LT Joint Ch M Name Fr Low Gap Parent Iu Buf Zero View Roll Account Gu.
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Iu Buf (or_introl Zero) View Roll W)as(_ & _ & Ia & _ & High & _).
injection View as Mem Dom Be.
refine(refund_frozen bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
a c parent Fr (mapped_preserved _ _ _ _ Roll M) (proj1(proj1 Ia)) Account _).
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
exact(rollback_frozen bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin
u a child bound x y parked M Name Fc Ru (child_message_links_frame s u child msg Mem Links) Roll Gu).
Qed.

Theorem accounting_frozen (start head x s u v:S) parked child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s s parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow Current Prior.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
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
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
assert(Move:forall p,packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s u p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ intros q I;refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After s s u q Dom Byte _ _ I).
- intros key InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite Mem. }
destruct Which as[->| ->].
- destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
refine(result_frozen s c v parked failed_message_result parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After (or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow _).
exact(failed_frozen s s u a c parked child parent previous Before After Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero View Roll Account (Move parked Prior)).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
refine(result_frozen s c v parked cleanup_result parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After (or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow _).
refine(success_frozen_rows s u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked
Mu Fr Above Ch Iu Cu Pu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu After _ (Move parked Prior) Succ).
destruct(Move parent Current)as(prior & St & Fl & Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h r P R Reg b len d k Alloc;exact(Apart h r P R Reg b len d k (allocations_same u s parent b len (eq_sym Mem) Alloc)).
Qed.
End Return.
End Qz29e9.

Module Qz29ea.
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
Import Qz266b Qz291d Qz182c Qz204b Qz184b Qz29e9 Qz29bf Qz29e8 Qz21f7 Qz8b7 Qz492 Qz17c Qz1 Qz3e4 Qz325 Qz148 Qz2b4 Qz2b2 Qz200f Qzde Qz8b1 Qzd52 Qz48a Qz18 Qz204f Qz494 Qz48c Qz81 Qz5 Qz489 Qz1314 Qzf0.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Local Abbreviation Frozen:=(fun origin v:S=>fun parked=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo).
Lemma message_dispatch_frozen (en s last origin:S) result parent prev kind parked:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached Qz325.finish_body en finish_dispatch s ->
frame_record parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
(forall p v o,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Frozen origin v parked) ->
Frozen origin last parked.
Proof.
intros BL LT M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=failed_message_arm \/p=returned_message_arm) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm;now split;[left|].
- exists returned_message_arm;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u (Some q) Pick Flow)as(p & Which & Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick (or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
refine(release_frozen bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
t last parent _ (mapped_preserved _ _ _ _ Prefix M) Fr Ev Release _).
exact(copy_frozen bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
u t parent prev (mapped_preserved _ _ _ _ Pick M) Gap (Range p u Which Arm) Run (Account p u None Which Arm (or_introl eq_refl))).
Qed.

Theorem message_finish_frozen (start head x en z:S) child rec parent prev kind message rest result cell dir floor packet stop parked:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
return_parent x en child rec parent prev kind message rest ->epilogue_protected x en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->G en ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
Frozen en en parent ->Frozen en en parked ->Frozen en z parked.
Proof.
intros G Bx (Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn) H Before After M Ge Entry Other Pl Bo Run Flow Current Prior.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After en last z parked (eq_sym End) _).
refine(message_dispatch_frozen en u last en result parent prev kind parked Before After Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(finish_output_window head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(accounting_frozen bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v parked child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm Current Prior).
Qed.
End Return.
End Qz29ea.

Module Qz29eb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz20f7 Qz182f Qz2680 Qz252e Qz1f31 Qzd4 Qz3 Qz1390 Qz3ab Qz5 Qz670 Qz159.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.
Lemma deposit_cache {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed x ws bs ->cache_locations pl bs msg item ->
setter_band x y ws bs ->setter_words x y bs tx msg fence first ->
preserves_reservations x y bs tx msg fence first ->
(forall low,allocated_through low(globals x) ->allocated_through low(globals y)) ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
memaddrs y=memaddrs x ->be y=be x ->
cache_placed y ws bs /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Placed Loc Band Words Pass Mono Key Dom Byte.
split.
{ refine(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
intros;apply Band;lia. }
pose proof(cache_owns x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(Pass owns Rt)as Target.
refine(cache_owned_return y ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C)))Target).
destruct Target as(stop & os & fs & wm & Ptr & Align & Bound & _).
destruct C as((hp & H & Al & Lim & Base & Cache) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(cache_regions_frame x y hp stop ws item Cache Grow Key Dom Byte _).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & Ready).
destruct Placed as(l & u & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
intros b len a Region Within.
destruct Region as[(-> & ->)|S].
- unfold contained_word in Within;apply Band;lia.
- destruct(Loc b len S)as[(Low & Hi)|Late].
+ pose proof(instance_segment_after_header x hp item Ready b len S).
unfold contained_word in Within;apply Band;lia.
+ exact(Words owns Rt b len (or_intror(or_intror S)) Late a Within).
Qed.
End Qz29eb.

Module Qz29ec.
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
Import Qz21de Qz2544 Qz2345 Qz1736 Qz182c Qz2343 Qz182f Qz184b Qz25ba Qz25bb Qz1c32 Qz8b7 Qzd4 Qz3 Qz1 Qz325 Qz184e Qz4a Qzde Qz8b1 Qzd52 Qz18 Qz81 Qzf0d Qz5 Qz159 Qzddd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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

Let Rows:=fun (s:state 64 F) L=>floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L.
Theorem deposit_rows_entry (s en mid:state 64 F) child message:
mapped en ->active_child en child ->frame_record child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s (function_body guestFn_set_code)x /\
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) /\mapped x /\G x /\Live x /\active_child x child /\
heap_ptr_at x (heap_next hp (len+n2w 8)%w) /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")len /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\w2n len<=65536 /\w2n hp+w2n len<=w2n heap_limit /\
preserves_reservations en x bs tx msg fence first /\call_records en x tx msg /\replay_extension en x bs tx msg /\
recovery_safe en x child /\gas_cell x child 160=panSem.Word(n2w 0) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L).
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp & os & fs & ws & H & Al & Cap & _).
destruct(returned_setter s en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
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
assert(Bridge:(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L)).
{ split.
- intros L Start.
refine(rows_heap_step en x hp _ bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96) L Start Step _ Before After).
intros k I;rewrite Gl,(proj1 Fee);destruct I as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros L End.
destruct Back as(MemG & Dom & Byte).
pose proof End as(prior & (rn & _ & _ & _ & _ & (p & old & fresh & warm & Ptr & Align & Lim & _) & _) & _).
assert(Globals:globals mid=globals y)by exact(f_equal snd MemG).
refine(rows_heap_step y mid p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96) L End _ ltac:(intros;now rewrite Globals) Before After).
constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Globals|exact Align|exact(conj(N.le_refl _)Lim)|
now rewrite Globals|now rewrite Globals|exact Dom|exact Byte|].
intros;now rewrite(f_equal fst MemG:memory mid=memory y). }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Bridge)))))))))))))))))).
Qed.
End Install.
End Qz29ec.

Module Qz29ed.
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
Import Qz229a Qz2544 Qz29ec Qz1736 Qz182c Qz22eb Qz2344 Qz25b6 Qz25df Qz1c32 Qz8b7 Qzd4 Qz3 Qz1 Qz325 Qz44f Qz184e Qzde Qzd52 Qz41a Qz18 Qzdf7 Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition setter_rows_loss (head s:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:Prop:=
let Rows:=fun (x:state 64 HostMemory.HostMemory) L=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L in
exists x y rv hp len key L,reached finish_body s (function_body guestFn_set_code)x /\
mapped x /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
setter_child x child rec bs tx msg /\frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\
readable_key bs tx msg fence first x key /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")len /\has_word x(strlit "addr")key /\
keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\Rows x L /\~Rows y L.

Theorem deposit_setter_loss input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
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
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
state_frame en=state_frame s ->
(exists L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L /\
~floored_rows mid bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L) ->
setter_rows_loss head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble Order
Loc Msg Fr Rlo Gap Sp Low Ret Frame (L & Start & Lost).
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_rows_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Front & Back).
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
exists x,y,rv,hp,len,key,L;do 13(split;[assumption|]).
split;[apply Front;exact(rows_frame_step s en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf)
msg fence first (w2n packet+96)L Before After Frame Start)|].
intro End;exact(Lost(Back L End)).
Qed.
End Qz29ed.

Module Qz29ee.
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
Import Qz25bd Qz1736 Qz182c Qz25bc Qz1c32 Qz8b7 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qz184e Qzd52 Qz18 Qz2ac Qz81 Qz54 Qz55 Qz1eb5 Qz5 Qzc08 Qz159.
Open Scope N_scope.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Lemma lookups:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Section Effects.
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

Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.

Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L.

Lemma rows_data (x y:state 64 F):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Rows x ->Rows y.
Proof.
intros Data D B Rx.
pose proof Rx as(prior & (rn & _ & _ & _ & _ & (p & old & fresh & warm & Ptr & Align & Lim & _) & _) & _).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
refine(rows_heap_step x y p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96) L Rx _ ltac:(intros;now rewrite Gl) Before After).
constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)Lim)|
now rewrite Gl|now rewrite Gl|exact D|exact B|].
intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.

Theorem commit_rows_rule (s t:state 64 F) key ret:
mapped s ->G s ->Live s ->Rows s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Rows x ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->Rows x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
Step s t /\Rows t.
Proof.
intros M Gs Ls Rs Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\Rows y).
assert(Lift:forall x,mapped x ->Step s x ->Rows x ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|exact(rows_data x y E D B Wx)].
exact(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\Rows y ->P(state_frame y)).
{ intros (Sy & Wy).
pose proof(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(mapped_preserved _ _ _ _ Eval Mx)St Wy). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Wx Eval).
- intros y E D B;split;[|exact(rows_data s y E D B Rs)];exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qz29ee.

Module Qz29ef.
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
Import Qz25d7 Qz25dd Qz25d4 Qz25da Qz25d5 Qz29ee Qz25bd Qz2626 Qz1736 Qz182c Qz25bc Qz1c46 Qz1861 Qz8b7 Qzd4 Qz3 Qz25db Qz16a Qz1684 Qz184e Qzd52 Qz18 Qzdf7 Qz81 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz6a5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear := (function_body guestFn_destroy_storage).

Theorem clear_rows_effects L input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L in
let Write:=fun x y=>Step x y /\gas_cell y tx 32=gas_cell x tx 32 /\Rows y in
mapped start ->mapped s ->reached Qz1e.entry_call start clear s ->G s ->Live s ->Rows s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->storage_key_order bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
Step s t /\Rows t.
Proof.
intros D start G Live Step Rows Write Ms M Site Gs Ls Rs PL Before After Output Array Floor Order Body.
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(clear_storage_key input ctxt s0 k s clear s bs tx log D Site (reached_root _ _) Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)Wy)). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia) x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
exact(rows_data bs pl rows n bo arr tx log buf msg fence first packet address Before After L x y E Dom B (proj2(proj2 W))). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
destruct(clear_buffer head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap K Run)as(S & Eq & _).
refine(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
pose proof Lx as(_ & (_ & _ & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & Top & Fit & _) & _) & _).
pose proof(w2n_lt hp)as Dim.
destruct Order as(Lo & Hi).
destruct(storage_key_range x y (block_key_address bs)v(proj1 Mx)K ltac:(lia)Run)as(Gl & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
exact(key_buffer_rows x y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first(w2n packet+96)L Lo Gap After Gl Dom B Keep(proj2(proj2 W))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _ & Rx).
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(S & Eq & _).
refine(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
exact(proj2(storage_mark_preserves head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L Mx After Order Gx Rx K Run)).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & Rx).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as At.
pose proof(eq_trans Eq Sl)as Slot.
destruct(clear_delete start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v
Ms Gx Lx PL Before After Output Array Floor Slot T K At Run)as(S & Keep & _).
refine(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(conj S(conj Keep _)))).
pose proof Rx as(_ & (_ & _ & _ & (h0 & outer & rws & _ & _ & Id & (_ & Slot0 & _) & _) & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(proj2 Slot0)as S0;rewrite Slot in S0;injection S0 as Eq0;subst tab.
pose proof(proj2(proj1(proj2 Gx)))as Fields.
pose proof(Fields (Build_record_table 32 20 24 8) _ ltac:(cbn;auto 10) Slot)as High.
rewrite Id in T,High.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(builder:=BuilderKeyBuffer buf).
destruct(directory_delete_facts x key bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
Mx Before After High T K (floored_live_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx))as(_ & _ & _ & Ext).
exact(jdel_directory_rows Qz1e.entry_call start x y key v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K Rx Ext).
- exact(Lift s M(conj(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl Rs))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End Qz29ef.

Module Qz29f0.
Import SourceSemantics SourceAllocation Parameters.
Import HostMemory.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c5b Qzd65 Qz662 Qz229a Qz2180 Qz25b9 Qz25be Qz1736 Qz2244 Qz182c Qz1848 Qz25ef Qz1839 Qz8b7 Qzf0c Qzd4 Qz3 Qz1 Qz44f Qz184e Qzde Qz127b Qz1ebf Qzd52 Qz12bc Qz18 Qzdf7 Qz1c42 Qz5d5 Qze93 Qz81 Qz8b8 Qz1379 Qze3 Qz1844 Qzf0d Qz5 Qz670 Qzc08 Qz1e Qz6a5 Qz159 Qzebc Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem hash_history_rows {F} L(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->Live origin ->G s ->floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1e.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L.
Proof.
intros G Live Ms (_ & (_ & _ & _ & _ & _ & _ & Orig & _) & _) (_ & (_ & Fields) & _)
(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pf) Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:runtime_tables_owning s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(bound_row_nth _ _ _ 5%nat (Build_record_table 48 32 32 8) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 48 32 32 8) tab ltac:(cbn;auto 10) Slot)as Gap.
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(owner_jset_rows start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot) Rows ltac:(lia))as Step.
assert(Query:forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->resident_read_key hp r key).
{ intros hp r H A Tr.
pose proof(hash_undo_key s bs tx msg fence first owns tab hp r key Rs (or_intror(conj eq_refl eq_refl)) Q Slot H A Tr)as K0.
pose proof(proj2(resident_tx_key_at s tab key hp r (resident_from_undo s tab key K0) H A (proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite <-A;exact(Query hp r H A Tr)))
as((next & (c & Post) & Bound) & _).
exists next;split;[exists c;exact Post|exact Bound].
Qed.

Theorem readable_setter_rows L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L ->beacon_reads s bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->has_word s(strlit "addr")key ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Rows Reads PL Before After Output Array Floor Sponge Nibble Order
Ready Addr Fr Rlo Gap St Buf Links Body.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct Ready as[Sep|Held].
- destruct Reads as(Cache & Idx & _).
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[LowKey|H];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key (conj RM(conj Cache Idx)) LowKey)|now left]. }
destruct(key_facts_of_lookup s bs tx key Idx Mode)as(Kp & Kb).
exact(get_account_rows input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L
D (reached_trans _ _ _ _ _ _ Sys Path) U P Body ltac:(lia) ltac:(lia) Before After key Kp Kb Addr Rows).
- destruct(created_key_reads s bs tx msg fence first key Held (proj1(proj2 Reads)))as(Tk & Bk).
exact(resident_getter_rows input ctxt s0 k lower sys s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L key ret
D Map Sys Path U P Rows Before After ltac:(lia) Tk Bk Addr Body ltac:(lia)).
Qed.
End Qz29f0.

Module Qz29f1.
Import Qz4a.
Import Qz44f Qz1824.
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
Import Qz662 Qz21de Qz25c6 Qz25c7 Qz25b9 Qz2170 Qz1736 Qz182c Qz2127 Qz184b Qz252e Qz1c32 Qz8b7 Qz3 Qz1 Qz19d2 Qz1386 Qz184e Qzd52 Qz41a Qz18 Qz2ac Qz81 Qz54 Qzf0d Qz5 Qz670 Qz1e85 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* First account for writes to the low hashing workspace with the old
   heap frontier, then advance the frontier without changing memory. *)
Lemma hash_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top L:
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=globals s |+ (strlit "heap_ptr",ValWord top) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W (prior & (rn & Facts) & Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,heap_ptr_at s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(heap_fold s hp p H P)in High;exact(W a Low High). }
destruct(beacon_interval_rows s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Before After (fun _ _=>eq_refl)(fun _ _=>eq_refl) D B (fun p a P Low High _=>Keep p a P Low High)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Post) & Floor).
- exists next;split;[exists count;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(rows_heap_step u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Lu _ _ Before After).
1:constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|
rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
intros k I;destruct I as[<-|[<-|[<-|[]]]];rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
Section Hash.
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

Theorem hash_rows_entry L (s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\G en /\Live en /\floored_rows en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_words s en bs tx msg fence first /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M Gs Ls Rows Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L0 U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(beacon_read_heap head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia) Output Array Floor H Top Align ltac:(lia) _ _ _ _ D B _).
5:{ intros a [Lo|[E|(_ & _ & Sfront & _)]] EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- apply W;[lia|now left]. }
all:try intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L0;apply Band;lia).
pose proof(hash_live s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next
Before After H Align ltac:(lia) Gl D B Above Ls)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
pose proof(hash_rows s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next L Before After H Align ltac:(lia) Gl D B Above Rows)as EnRows.
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj EnRows(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj (setter_words_heap s en bs tx msg fence first hp H Above)(conj Updates End)))))))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Code.
- unfold has_word;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold contained_word.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qz29f1.

Module Qz29f2.
Import Qz44f Qz1824.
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
Import Qz662 Qz29f1 Qz1736 Qz182c Qz25bc Qz25c9 Qz1c32 Qz8b7 Qzd4 Qz3 Qz1 Qz184e Qzd52 Qz41a Qz18 Qz2ac Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz670 Qzc08 Qz1e85.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Rule.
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

Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(function_body guestFn_set_code).

Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L.
Theorem setter_rows_rule (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->Rows s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Rows x ->Step x y /\Rows y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y /\Rows y) ->
Rows t.
Proof.
intros M Gs Ls InitialRows Code Len Addr Scratch Low Run Time Publish Account.
destruct(hash_rows_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor L s t ptr len key st pad frontier ret M Gs Ls InitialRows Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & EntryRows & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(setter_hash_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>Progress s x hp /\Rows x).
assert(Next:forall x y,I x ->Step x y /\Rows y ->I y).
{ intros x y (Px & X) (E & Y).
exact(conj(setter_advance head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)Y). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- exact(rows_frame_step x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L Before After E (proj2 Px)). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial EntryRows)).
- intros x (((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ refine(rows_heap_step x y p top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L (proj2 Px) Frame _ Before After).
intros name InK;apply Keys;destruct InK as[<-|[<-|[<-|[]]]];discriminate.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Publish x y v tab desc hp Site Mx (proj1 Px) Words T K V Slot Body Ty (proj2 Px))).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Account b x y v hp Which Site Mx (proj1 Px) (Inh key Key) Body Ty (proj2 Px))). }
destruct(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)as((Eff & _) & Last);auto.
Qed.

End Rule.
End Qz29f2.

Module Qz29f3.
Import Qz8e9 Qz927.
Import Qz44f Qz1824.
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
Import Qz229a Qz25c1 Qz1736 Qz25b5 Qz182c Qz25cc Qz25b6 Qz25bc Qz29f0 Qz29f2 Qz252d Qz8b7 Qz3 Qz1 Qz44f Qz184e Qzde Qz1ebf Qzd52 Qz41a Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_rows_commit L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->Rows s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y /\Rows y) ->
Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->setter_child x child rec bs tx msg).
{ intros x h ((_ & _ & Safe & _ & _ & Replay) & _);exact(setter_child_frame s x child rec bs tx msg Fr Safe Replay Child). }
refine(setter_rows_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) L s t ptr len key st pad frontier ret lower M Gs Ls Initial Code Len Addr Scratch Low Body (N.le_trans _ _ _ Time End) _ _).
- intros x y v tab desc hash Hit Mx ((Gx & Lx & _) & Hash) Q T K V Slot Run _ Rx.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(hash_publication start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(hash_history_rows L start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Rx Hash Q Before After Slot T K V At Run)as Ry.
pose proof Ry as(next & (rn & State) & Bound).
assert(Ly:Live y)by(exists next;split;[exists rn,L;exact State|exact Bound]).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros b x y v h Which Hit Mx Px Key Run Ty Rx.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty Rx)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(created_key_keep s x bs tx msg fence first key Pass K)]. }
split.
+ exact(proj1(readable_setter_get_account input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run)).
+ exact(readable_setter_rows L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Rx Reads PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End Qz29f3.

Module Qz29f4.
Import Qz8e9 Qz927.
Import Qz44f Qz1824.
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
Import Qzd65 Qz25d2 Qz29ee Qz229a Qz1736 Qz25b5 Qz182c Qz25d0 Qz25b6 Qz25bc Qz29f3 Qz252d Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz184e Qzde Qz1ebf Qzd52 Qz41a Qz18 Qzdf7 Qz5d5 Qz81 Qze3 Qz1844 Qz5 Qz1e Qz6a5 Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem account_rows_publication {F} L(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun u:state 64 F=>floored_rows u bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first(w2n packet+96)L in
mapped start ->G s ->Live s ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1e.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Live t.
Proof.
intros G Live Ms Gs
(prior & (rn & N & C & D & Tg & R & O & E & Cv) & Pf) Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0 & _ & fresh0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(bound_row_nth _ _ _ 1%nat (Build_record_table 16 20 24 32) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 16 20 24 32) tab ltac:(cbn;auto 10) Slot)as Gap.
destruct(query_jset_rows start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot) Rows ltac:(lia)
(fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))
as((last & (c & PostLive) & Bound) & _).
exists last;split;[exists c;exact PostLive|exact Bound].
Qed.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_rows_clear L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->Rows s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached main sys(function_body guestFn_destroy_storage)x ->
mapped x ->G x ->Live x ->Rows x ->setter_child x child rec bs tx msg ->
evaluate(function_body guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(setter_rows_commit L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me ((Ge & Le & _ & ToEntry & _) & _) Ce Ke Run _ Entry.
assert(Keep:forall x,Step en x ->setter_child x child rec bs tx msg).
{ intros x (_ & _ & Safe & _ & _ & Replay);exact(setter_child_frame en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_rows_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) L en fin key rv Me Ge Le Entry Ke Run _ _).
- intros x y v tab value Hit Mx Sx Rx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(created_key_keep en x bs tx msg fence first key ToJournal
(created_key_keep s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
pose proof(account_rows_publication L start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Rx Ready PL Before After Output Array Floor Slot T K V At Eval)as Ry.
destruct(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V At Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval)as(Safe & Replay & Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Rx Eval;pose proof Sx as(Gx & Lx & _).
exact(Destroy x y v (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx Rx (Keep x Sx)Eval).
Qed.
End Qz29f4.

Module Qz29f5.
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
Import Qz29ef Qz1736 Qz182c Qz29f4 Qz29ed Qz3 Qz325 Qz44f Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem no_setter_rows_loss input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
~setter_rows_loss head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Sys Path U P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
(x & y & rv & hp & len & key & L & At & Mx & Gx & Cx & Fr & Rlo & Gap & Ready & Code & Len & Addr & Scratch & Body & Rows & Lost).
pose proof Rows as(prior & (rn & State) & Bound).
assert(Lx:Live x)by(exists prior;split;[exists rn,L;exact State|exact Bound]).
apply Lost.
refine(setter_rows_clear L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key sponge_state_address sponge_pad_address sponge_frontier rv
D Map Sys (reached_trans _ _ _ _ _ _ Path At) U P Time Gx Lx Rows Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body _).
intros a b v Site M Ga La Ra _ Run.
exact(clear_rows_effects L input ctxt s0 k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map M (reached_trans _ _ _ _ _ _ Sys Site) Ga La Ra PL Before After Output Array Floor Order Run).
Qed.
End Qz29f5.

Module Qz29f6.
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
Import Qz1597 Qz1c09 Qz1f0d Qz1c13 Qz268a Qz29eb Qz25e1 Qz2544 Qz1f38 Qz1736 Qz20f7 Qz182c Qz2540 Qz200d Qz22eb Qz184b Qz21f7 Qz25b6 Qz252d Qz1f31 Qz1f39 Qz8b7 Qzd4 Qz3 Qz17c Qz467 Qz325 Qz44f Qz8b1 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz889 Qz1631.
Import Qz3ab.
Import Qz29ed Qz184e.
Import Qz29f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returned_rows input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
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
state_frame en=state_frame s ->
G s ->Live s ->returned_deposit s en mid child message ->
forall L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L ->
floored_rows mid bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
Frame Gs Ls Ret L Source.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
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
apply NNPP;intro Lost.
apply(no_setter_rows_loss input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec
D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(deposit_setter_loss input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret Frame
(ex_intro _ L(conj Source Lost))).
Qed.
End Qz29f6.

Module Qz29f7.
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
Import Qz291a Qz2930 Qz292d Qz292a Qz292b Qz292f Qz292e Qzd4 Qz492 Qz17c Qz1 Qz495 Qz3e4 Qz325 Qz148 Qz2b4 Qzde Qz2c8 Qz17b Qz8b1 Qz48a Qz18 Qz48c Qz81 Qz54 Qz5 Qzf0.
Import Qz2937 Qz182f Qz2938.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz188e Qz238c Qz2945 Qz2930 Qz292d Qz292b Qz2943 Qz292f Qz293b Qz292e Qz2548 Qz25a9 Qz1f45 Qz1f46 Qz8b7 Qzd4 Qz492 Qz1 Qz131b Qz495 Qz2b2 Qz4a Qzde Qz8b1 Qz1305 Qz18 Qze93 Qz5 Qz134d Qz238b Qz159 Qz1981 Qz1364 Qz21ad Qz15af Qz182c Qz1376.
Import Qz2937 Qz182f Qz2936 Qz25b1 Qz2200 Qz2201 Qz21de.
Import Qz29e8 Qz29e7 Qz29bf Qz29be Qz200f Qzd52.
Section Older.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Context (origin:S)(parked:word 64).
Local Abbreviation Good:=(fun t:S=>packet_live origin t parked bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo).

Lemma creation_dispatch_frozen (en s last:S) result parent prev child empty:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qz325.finish_body en finish_dispatch s ->
frame_record parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p x v o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result)) ->
reached Qz325.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good v) ->
Good last.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(creation_arm_at Qz325.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
pose proof(Account p (set_var(strlit "empty")(ValWord empty)s) v r eq_refl C CasesP Site Arm Flow)as Live.
pose proof(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin v t parked Frame Live)as Lt.
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|exact Lt].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(release_frozen bs pl rows n bo arr tx log buf address msg fence first lo Before After origin parked
t last parent _ (mapped_preserved _ _ _ _ Run M) Fr Ev Release Lt).
Qed.

Theorem creation_success_frozen (head u v:S) child parent previous o
cell dir floor packet stop:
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
packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
Good u ->Good v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok Current Prior.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(mapped_preserved _ _ _ _ Succ Mu)as Mc.
refine(creation_result_frozen origin c v parked parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After Mc Fr Low Gap Bc Ic Tail Ok _).
exact(success_frozen_rows origin u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked
Mu Fr Above Ch Iu Cu Pu Logs Fu After Current Prior Succ).
Qed.
End Older.
End Qz29f7.

Module Qz29f8.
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
Import Qz1c09 Qz1c13 Qz2341 Qz1f38 Qz21ab Qz2084 Qz2540 Qz2344 Qz21f7 Qz1f31 Qz1f39 Qz8b7 Qzd4 Qz184e Qz200f Qz1f4a Qz4a Qzde Qz1376 Qz8b1 Qz1981 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma deposit_packet_back {F}(s mid:state 64 F) parent prev:
frame_record parent ->full_packet s parent prev ->
(forall a,w2n prev+104<=w2n a ->memory mid a=memory s a) ->
forall b len,packet_allocations mid parent b len ->packet_allocations s parent b len.
Proof.
intros(Floor & Roof & _)
(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Keep b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n prev+104<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell mid p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' & z & P & Data & Cap & Small & Heap & ->)].
- left;refine(relocated_back_five s mid parent tab b len Tab _ _ T).
+ apply(High parent 136);lia.
+ intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite High in P by lia;rewrite L in P;injection P as <-.
rewrite High in Data,Cap by lia;right;exists l,z;auto 8.
Qed.

Lemma deposit_rows_join {F}(start s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb parent:
let builder:=BuilderKeyBuffer buf in
let Rows:=fun y L=>floored_rows y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
Layout s ->Packet s ->
(exists ws item,live_cache s ws item /\cache_placed mid ws bs /\cache_locations pl bs msg item /\
cache_prefix mid ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
(forall b len,packet_allocations mid parent b len ->packet_allocations s parent b len) ->
(forall L,Rows s L ->Rows mid L) ->
Layout mid /\Packet mid.
Proof.
intros builder Rows Layout Packet (ws & item & L & Work & PW & Placed & Loc & C & Gap & Old)
Live (w & q & Cache & P & _ & New) Back Step.
destruct(live_cache_unique s ws item w q (proj1 C) Cache)as(-> & ->).
split.
- exists ws,item,L;exact(conj Work(conj PW(conj P(conj Loc(conj New(conj Gap(Step L Old))))))).
- destruct(packet_live_rows s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)
as(R & RR & Away).
refine(packet_from_rows mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R (Step R RR) _).
intros r I b len c k A;exact(Away r I b len c k (Back b len A)).
Qed.

Lemma deposit_rows_failure {F}(start before s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb
child rec parent prev message rest:
let builder:=BuilderKeyBuffer buf in
let Rows:=fun y L=>floored_rows y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) ->
Layout s ->Packet s ->
(exists ws item,live_cache s ws item /\cache_placed mid ws bs /\cache_locations pl bs msg item /\
cache_prefix mid ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
~(Layout mid /\Packet mid) ->
exists L,Rows s L /\~Rows mid L.
Proof.
intros builder Rows Layout Packet Parked Return High LayoutS Live Cache Lost.
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
apply NNPP;intro None;apply Lost.
refine(deposit_rows_join start s mid bs pl rows n bo arr tx log buf address msg fence first lo kb parent
LayoutS Live Cache (deposit_packet_back s mid parent prev Fr Pk _) _).
- intros a H;apply High;[lia|apply recovery_away;[exact Fc|right;lia]].
- intros L At;apply NNPP;intro Bad;exact(None(ex_intro _ L(conj At Bad))).
Qed.
End Qz29f8.

Module Qz29f9.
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
Import Qz292d Qz292e Qz2939 Qz2944 Qz292a Qz2233 Qz159 Qzde Qz495 Qz148 Qz4f.
Import Qz2946.
Import Qz2937 Qz182f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz29f6 Qz29be Qz29f7 Qz29bf Qz29f8 Qz200f Qz1f4a.
Theorem normal_finish_frozen input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:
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
G s ->Live s ->
let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow Gs Ls Frozen Current Prior.
destruct(normal_switch_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & (sn & _ & Frame & _ & _ & _ & _ & Ret) & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
pose proof(returned_rows input ctxt s0 k lower sys head before s sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Frame Gs Ls Ret)as Rows.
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
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s last z parked (eq_sym End) _).
refine(creation_dispatch_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s parked s u last result parent prev child ew Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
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
assert(Move:forall p,Frozen p s ->Frozen p x).
{ intros q LiveQ.
destruct(packet_live_rows s s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LiveQ)as(L & Rq & Sep).
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s mid x q Dom Byte _ _
(frozen_from_rows s mid q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (Rows L Rq) Sep)).
- intros key InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX. }
refine(creation_success_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s parked
head x y child parent prev o cell dir floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok _ (Move parked Prior)).
destruct(Move parent Current)as(prior & St0 & Fl0 & Apart).
exists prior;split;[exact St0|split;[exact Fl0|]].
intros h0 q P0 Rq Reg b len d j Alloc.
refine(Apart h0 q P0 Rq Reg b len d j (deposit_packet_back s x parent prev Fr Pk _ b len Alloc)).
intros a W;rewrite MemX;apply Hi;lia.
Qed.
End Qz29f9.

Module Qz29fa.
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
Import Qz27f8 Qz2805 Qz2808 Qz2804 Qz2810.
Import Qz21de Qz2545 Qz1736 Qz280f Qz182c Qz2540 Qz22eb Qz184b Qz253f Qz2548 Qz21f7 Qz1f4d Qzd4 Qz3 Qz325 Qz44f Qz4a Qz8b1 Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qz5 Qz1e Qz3c3 Qz1631 Qz4f.
Import Qz2947 Qz2949 Qz294c Qz266b Qz204b Qz292d Qz292e Qz159.
Import Qz2937 Qz182f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz29f9 Qz200f Qz8b7.
Theorem normal_selection_frozen input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:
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
G s ->Live s ->
let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow Gs Ls Frozen Current Prior.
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
refine(normal_finish_frozen input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow Gs Ls Current Prior).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qz29fa.

Module Qz29fb.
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
Import Qzf64 Qzd65 Qz28c8 Qz1833 Qz1736 Qz2060 Qz205f Qz2012 Qz205d Qz182c Qz2515 Qz25ff Qz184b Qz21f7 Qz1f4d Qz8b7 Qz464 Qz1f4a Qz1bc Qz3d1 Qz8b1 Qzd52 Qz133e Qz18 Qz1b65 Qz54 Qz1981 Qz5 Qz3b9 Qz1375 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1659 Qzf0d Qz182f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma parked_owner (start x en:S) child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
readable_launcher bs tx msg fence first x ->
return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->preserves_reservations x en bs tx msg fence first ->
forall p pr,List.In(p,pr)((parent,prev)::rest) ->
runtime_tables_owning en bs tx msg fence first(packet_allocations en p).
Proof.
intros (Head & _) Ready Target Hentry Pass.
destruct(readable_same bs tx msg fence first x x eq_refl Ready)as(_ & _ & Fields & _).
pose proof(proj1 Target)as Ch.
destruct Target as(_ & _ & _ & _ & Floor & Gap & Above & Fp & _).
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold active_child in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ (proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros p pr I.
destruct(saved_parent_index p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
assert(Single:reserved_chain x bs tx msg fence first [(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros q h [Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(reserve_active_packet x bs tx msg fence first p pr [] Single Logx)as Own.
destruct(nested_records_above _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:above_active_frame x en child).
{ intros a H;apply(proj1 Hentry);change(w2n heap_limit)with scratchStart;lia. }
pose proof(parked_allocations_high x en child p pr Hi Fr AboveP (Tl p pr I))as Back.
exact(runtime_table_restriction en bs tx msg fence first _ _ Back (Pass _ Own)).
Qed.
End Qz29fb.

Module Qz29fc.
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
Import Qz292d Qz292e Qz2939 Qz2944 Qz292a Qz2233 Qz159 Qzde Qz495 Qz148 Qz4f.
Import Qz2948.
Import Qz2937 Qz182f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz29e9 Qz29f7 Qz29e7 Qz29bf Qz2677 Qz200f Qz1f39 Qzd52 Qz1 Qz467 Qz48c Qz2544 Qz81 Qz325.
Theorem failed_creation_frozen (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
metered_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let Good:=fun v:S=>packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
(forall en mid,reached Qz325.finish_body s creation_finish_prefix en ->state_frame en=state_frame s ->has_word en(strlit "kind")(n2w 2) ->has_word en(strlit "child")child ->
evaluate(creation_finish_prefix,en)=(None,mid) ->has_word en(strlit "msg")message -> ~returned_deposit s en mid child message ->Good mid) ->
Good z.
Proof.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _ & Pk & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink) Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed) Fail.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj (proj1 Initial)(conj (proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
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
intros Before After Good Prefix.
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s last z parked (eq_sym End) _).
refine(creation_dispatch_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s parked s u last result parent prev child ew Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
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
destruct(failed_arm_result_entry mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
refine(result_frozen s c y parked failed_message_result parent prev o bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Before After (or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Ok _).
refine(failed_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s mid x a c parked child parent prev Before After Jm (proj1 St) Mx Name Fr Low Gap Pm Ix Bx Zero View Roll Account _).
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s mid x parked
(f_equal (@memaddrs _ _)X) (f_equal (@be _ _)X) _ _ (Prefix en mid Path Frame K Ch Pre Ms NoDep)).
- intros key InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX.
Qed.
End Qz29fc.

Module Qz29fd.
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
Import Qz2342 Qz233e Qz29d4 Qz2543 Qz2544 Qz2341 Qz1736 Qz182c Qz1f39 Qz21a9 Qz8b7 Qzd4 Qz3 Qz1 Qz1e83 Qz2340 Qz499 Qz493 Qz467 Qz325 Qzde Qz8b1 Qz2dd Qzd52 Qz18 Qz81 Qz54 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Import Qz29d5 Qz2542 Qzd65 Qz200f Qz1f4a Qzf0d Qz2343.
Context (origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96).
Let Own:=fun v:state 64 F=>runtime_tables_owning v bs tx msg fence first (packet_allocations origin parked).
Local Lemma journal_region:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.

Theorem caught_frozen(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
Good s ->Own s ->Good t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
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
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }
refine(packet_recovery origin u t parked child bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) Before After Fr Change _).
refine(proj1(packet_restore origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
Mh ltac:(lia) Ord Low journal_region Before After E W T Pass _
(packet_recovery origin s h parked child bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) Before After Fr Fee Prior))).
intros b len A;exists(packet_allocations origin parked);split;[|exact A].
exact(proj1(recover_records head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs) _ O).
Qed.

Theorem deposit_frozen (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
Good en ->Own en ->returned_deposit s en mid child message \/Good mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(failed_replay_path en mid child Me K Ch Fail Pre)as(e & w & E0 & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_ & _ & _ & _ & Pass).
refine(proj1(packet_restore origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
Me ltac:(lia) Ord Low journal_region Before After E0 W T Pass _ La)).
intros b len I;exists(packet_allocations origin parked);auto. }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_frozen en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qz29fd.

Module Qz29fe.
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
Import Qz292d Qz292e Qz2939 Qz2944 Qz292a Qz2233 Qz159 Qzde Qz495 Qz148 Qz4f.
Import Qz2948.
Import Qz2937 Qz182f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz29e9 Qz29f7 Qz29e7 Qz29bf Qz2677 Qz200f Qz1f39 Qzd52 Qz1 Qz467 Qz48c Qz2544 Qz81 Qz325.
Import Qz29fb Qz29fc Qz29fd Qz1736 Qz182c Qz27f8 Qz266b Qz2515 Qz205d.
Lemma rolled_back_frozen (start before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked r0:
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
readable_launcher bs tx msg fence first before ->
epilogue_protected before s ->preserves_reservations before s bs tx msg fence first ->
mapped s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
evaluate(Qz325.finish_body,s)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tail_separated s ((parent,prev)::rest) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
List.In(parked,r0)rest ->
packet_live s z parked bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96).
Proof.
intros (Sep & Bank & _) Ready Protection Pass M Gs Ls Fit Low Addr Room Parked Return Run Flow Fail Before After Tail I.
pose proof Return as(Chain & _ & _ & Fr & Lo & _ & _ & _ & _ & A & _).
destruct(epilogue_chain start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(failed_creation_frozen before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked M Room Parked Return Flow _ Fail Before After _).
- exact(metered_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
- intros en mid Path Frame K Ch Pre Ms No.
pose proof(parked_owner start before s child rec parent prev (n2w 2) message rest bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Sep Ready Return Protection Pass parked r0 (or_intror I))as Own.
destruct Parked as(_ & e & r & p & pr & tag & m & (_ & _ & (ew & Empty) & _) & _).
assert(Me:mapped en)by(change(mapped(state_frame en));now rewrite Frame).
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
destruct(deposit_frozen head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parked
s en mid child message ew (proj1 M) Me
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)
Fit Before After Low Addr Fr Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s s en parked Frame (Tail parked r0(or_intror I)))
(preserve_reservations_frame s en bs tx msg fence first Frame _ Own))as[Bad|Ok];[contradiction|exact Ok].
Qed.
End Qz29fe.

Module Qz29ff.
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
Import Qz2813 Qz294d Qz294e Qz294f Qz28ca Qz2512 Qz1b9 Qz1b4 Qzf Qz4f Qz159.
Import Qz2937 Qz182f.
Import Qz1b67 Qz1be6 Qz29e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz29e6 Qz29d8 Qz29ea Qz3b9 Qz3d1 Qz205d Qz1f4a Qz31b Qzf2 Qz8b1 Qz4a.
Import Qz29fa Qz29fe Qz2545.
Theorem finish_tail input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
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
w2n msg+176<=scratchStart ->
packet_full_head start post ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->
forall e c older,current_chain post e c older ->
tail_separated post older bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
refine(cleanup_tail start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank (proj1 Sep) Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
left.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(path_clock_bound _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(cleanup_tail_live start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest (path_mapped _ _ _ _ Mp Site)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same Return)as Tail.
intros parked r I.
destruct(classic(kind=n2w 2))as[Is|Other].
{ subst kind.
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result))as[Normal|Fail].
2:{ exact(rolled_back_frozen start pre en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked r Boundary Ready Protection Pass M Gen Le Fit Low Addr Room Entry Return Run Flow Fail
Before After Tail I). }
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
refine(normal_selection_frozen input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
(proj1 Ready child (proj1(proj1 Return))) _ Entry Return Normal Room Pl Bo Flow Gen Le
(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Return as(Chain & Link & _).
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
refine(message_finish_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
start head pre en z child rec parent prev kind message rest result cell dir floor packet stop parked
Boundary Return Protection Before After M Gen _ Other Pl Bo Run Flow
(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Entry as(J & e & r1 & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite (proj1(proj2(proj2 EnLink))) in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))].
Qed.
End Qz29ff.
