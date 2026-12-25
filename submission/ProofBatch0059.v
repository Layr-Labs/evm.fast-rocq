From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0004 ProofBatch0003 ProofBatch0006 ProofBatch0007 ProofBatch0005 ProofBatch0001 ProofBatch0029 ProofBatch0021 ProofBatch0022 ProofBatch0036 ProofBatch0039 ProofBatch0023 ProofBatch0011 ProofBatch0031 ProofBatch0055 ProofBatch0044 ProofBatch0056 ProofBatch0040 ProofBatch0034 ProofBatch0024 ProofBatch0058 ProofBatch0053 ProofBatch0051 ProofBatch0054 ProofBatch0028 ProofBatch0014 ProofBatch0025 ProofBatch0027 ProofBatch0030 ProofBatch0010 ProofBatch0038 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0032 ProofBatch0013 ProofBatch0048 ProofBatch0050 ProofBatch0043 ProofBatch0041 ProofBatch0052 ProofBatch0012 ProofBatch0035 ProofBatch0009 ProofBatch0057 ProofBatch0020 ProofBatch0045 ProofBatch0049 ProofBatch0046 ProofBatch0033 ProofBatch0037 ProofBatch0042.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1000.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3.
Import Parameters.
(* process_message: the kind-0 base push, depth0_prepare under try/catch (whose handler may
   halt the frame and return), the cur_cont+24 record store, frame_start and run_frames. Every
   returning run keeps the low cells. Step lemmas peel one statement off a returning sequence
   while keeping the frame invariant and the low cells. *)
Definition pm_after_open:=match function_body guestFn_process_message with
Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ c))))=>c | _=>panLang.Skip end.
Definition pm_guard:=match function_body guestFn_process_message with Seq g _=>g | _=>panLang.Skip end.
Definition pm_depth:=match pm_after_open with Seq _(Seq d _)=>d | _=>panLang.Skip end.
Definition pm_rest:=match pm_after_open with Seq _(Seq _(Seq _ r))=>r | _=>panLang.Skip end.
Definition pm_try:=match pm_depth with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _ t)))_=>t | _=>panLang.Skip end.
Definition pm_handler:=match pm_try with panLang.Call(Some(_,Some(_,(_,h))))_ _=>h | _=>panLang.Skip end.
Definition pm_perr1:=match pm_handler with Seq(If _ a _)_=>a | _=>panLang.Skip end.
Definition pm_htail:=match pm_handler with Seq _ b=>b | _=>panLang.Skip end.
Definition ldl(k:string)(o:N):exp 64:=panLang.Load One(increment(strlit k)(n2w o)).
Definition pcall(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(None,None))(strlit f)args.
Example pm_shape:
function_body guestFn_process_message=Seq pm_guard(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)))) /\
pm_after_open=Seq panLang.Skip(Seq pm_depth(Seq panLang.Skip pm_rest)) /\
pm_depth=If(panLang.Cmp Equal(ldl "msg" 128)(panLang.Const(n2w 0)))(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]
(Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))panLang.Skip /\
pm_try=panLang.Call(Some(None,Some(evm_tag,(strlit "perr",pm_handler))))(strlit "depth0_prepare")[] /\
pm_handler=Seq(If(panLang.Cmp Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)))pm_perr1 panLang.Skip)pm_htail /\
pm_htail=Seq(pcall "state_restore"[Var Local(strlit "prep_snapshot")])(Seq(panLang.Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 200)])(panLang.Const(n2w 0)))(Seq(pcall "refill_frame_state_gas" [])
(Seq(pcall "frame_halt"[Var Local(strlit "perr")])(Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))
(Seq(Assign Global(strlit "cur_cont")(Var Local(strlit "parent_cont")))(panLang.Return(Var Local(strlit "child"))))))))) /\
pm_rest=DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq(panLang.Store(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 24)])(Var Local(strlit "snapshot")))
(Seq(pcall "frame_start" [])(Seq(pcall "run_frames" [])(panLang.Return(Var Local(strlit "child")))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_checks:
neutral_call_ok(strlit "state_snapshot")[]=true /\neutral_call_ok(strlit "depth0_prepare")[]=true /\
neutral_call_ok(strlit "state_restore")[Var Local(strlit "prep_snapshot")]=true /\neutral_call_ok(strlit "refill_frame_state_gas")[]=true /\
neutral_call_ok(strlit "frame_halt")[Var Local(strlit "perr")]=true /\neutral_call_ok(strlit "frame_start")[]=true /\
no_return pm_guard=true /\no_return pm_perr1=true /\no_return(While rf_guard rf_loop)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_guard_shape:pm_guard=If(panLang.Cmp Lower(panLang.Const(n2w 1024))(ldl "msg" 128))(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
Lemma base_marked_gen {F}(s:state 64 F) b r ev:framed_chain s b r ev ->r=b ->marked_chain s b r ev.
Proof.
intros Ch;pose proof(framed_base_kind s b r ev Ch)as K0.
destruct Ch as[ev' B R K|r e pa pr kd B R P V K Nz Gap Tl];intros Eq;[exact(marked_base s b ev' B R K)|].
exfalso;subst r;rewrite K0 in K;injection K as <-;apply Nz;reflexivity.
Qed.
Lemma base_marked {F}(s:state 64 F) b ev:framed_chain s b b ev ->marked_chain s b b ev.
Proof. intros Ch;exact(base_marked_gen s b b ev Ch eq_refl). Qed.
Fixpoint ends_out(p:prog 64):bool:=match p with Seq _ b=>ends_out b | panLang.Return _|Raise _ _=>true | _=>false end.
Lemma ends_out_sound {F} p(s t:state 64 F):ends_out p=true ->evaluate(p,s)<>(None,t).
Proof.
revert s t;induction p;intros s0 t0 K E;cbn [ends_out] in K;try discriminate K.
- destruct(seq_cases _ _ _ _ _ E)as[(r' & D & _)|(u & _ & E2)];[discriminate D|exact(IHp2 _ _ K E2)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Example pm_ends:ends_out pm_perr1=true /\ends_out pm_htail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qze8e Qzff4.
Import Qzfd1 Qze86 Qz459 Qzffe Qzfff Qz318.
Section PM.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Lemma pm_callee base oev ocont p(y:state 64 F) f args pc ls rt o u:reached_av W root start p y ->calls_here p f args ->
neutral_call_ok f args=true ->cm_w f=false ->entry_call y f args pc ls rt ->frame_inv base oev ocont y ->
evaluate(pc,set_locals ls(dec_clock y))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->frame_inv base oev ocont u /\low_kept low u y.
Proof.
intros Ra Here Ok Ncm Entry I Run Out.
pose proof(av_reached _ _ _ _ _ Ra)as R;pose proof(path_code _ _ C0 _ _ R)as C.
assert(N:neutral f=true)by(unfold neutral_call_ok in Ok;apply Bool.andb_true_iff in Ok as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:residual_marked pc(set_locals ls(dec_clock y))).
{ pose proof I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(w_call_marked W root start C0 Wn MSum p y f args pc ls rt rec Ra Wf Here Entry Cc O).
- pose proof Ok as Ok';unfold neutral_call_ok in Ok';apply Bool.andb_true_iff in Ok' as(Xc & Lc).
exact(callee_marked_tr W root start p(plain_call f args)y f args pc ls rt rec C0 Wn Tab ResA MSum Ra Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(plain_direct f args)Cc O). }
split.
- exact(neutral_callee_inv root start base oev ocont C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I ResC Run Out).
- exact(neutral_callee_low root start base oev ocont low LowH C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I(callee_low_any root start low W ResLA LSum p y f args pc ls rt Ra C Here Entry N Ncm)Run).
Qed.
Lemma call_normal(y z:state 64 F) f args vs pc ls sh v:extra.OPT_MMAP(eval y)args=Some vs ->lookup_code(code y)f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
evaluate(panLang.Call(Some(None,None))f args,y)=(None,set_locals(locals y)z) ->
clock y<>0 /\shape_of v=sh.
Proof.
intros A L B N;rewrite evaluate_eqn in N;cbn [evaluate_body] in N;rewrite A,L in N.
destruct(clock y=?0)eqn:Ck;[discriminate N|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate,B in N.
destruct(negb _)eqn:Sh in N;[discriminate N|];apply Bool.negb_false_iff,bool_decide_spec in Sh;exact(conj Ck Sh).
Qed.
Lemma step_call base oev ocont(y t:state 64 F) f args rest v:reached_av W root start(Seq(panLang.Call(Some(None,None))f args)rest)y ->
neutral_call_ok f args=true ->cm_w f=false ->frame_inv base oev ocont y ->evaluate(Seq(panLang.Call(Some(None,None))f args)rest,y)=(Some(panSem.Return v),t) ->
exists y',frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R Ok Ncm I E.
pose proof E as E'.
destruct(call_then_return _ _ _ _ _ _ E)as(vs & pc & ls & sh & value & u & A & L & Cb & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E' A L Cb)as N.
destruct(call_normal y u f args vs pc ls sh value A L Cb N)as(Ck & Sh).
assert(Entry:entry_call y f args pc ls sh)by(exists vs;repeat split;assumption).
assert(Rc:reached_av W root start(panLang.Call(Some(None,None))f args)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(pm_callee base oev ocont _ y f args pc ls sh _ u Rc(conj eq_refl eq_refl)Ok Ncm Entry I Cb(or_introl(ex_intro _ value(conj eq_refl Sh))))as(Iu & Lu).
exists(set_locals(locals y)u);split;[refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ N)|wstep Wl]|exact Rest]].
Qed.
Lemma step_store base oev ocont(y t:state 64 F) e val rest v:reached_av W root start(Seq(panLang.Store e val)rest)y ->
mark_store(panLang.Store e val)=false ->frame_inv base oev ocont y ->evaluate(Seq(panLang.Store e val)rest,y)=(Some(panSem.Return v),t) ->
exists y',frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R K I E.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & S)|(y' & S & Rest)].
{ exfalso;injection Er as <-;rewrite evaluate_eqn in S;cbn [evaluate_body] in S.
repeat match type of S with context[match ?x with _=>_ end]=>destruct x in S end;discriminate S. }
assert(Rs:reached_av W root start(panLang.Store e val)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(store_effect _ _ _ _ S)as(dst & w & m & D & Vv & Sm & ->).
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(framed_top y _ rec ev(marked_framed y _ rec ev Chain))as(B & Rr).
destruct(frame_record_room ev Rr)as(_ & Lo).
assert(Miss:forall a,(marked_cells rec ev a \/low a) ->misses_words a dst(flatten w)).
{ intros a Where;destruct(full_site e val)eqn:G.
- destruct Where as[Cell|La].
+ exact(marked_full_site_misses y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(av_reached _ _ _ _ _ Rs))(EsR root start Es _ _(av_reached _ _ _ _ _ Rs))G Ev Rr B D Vv(marked_cells_outside rec ev a B Cell)).
+ assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in *;lia).
exact(marked_full_site_misses y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(av_reached _ _ _ _ _ Rs))(EsR root start Es _ _(av_reached _ _ _ _ _ Rs))G Ev Rr B D Vv(or_introl Bl)).
- destruct Where as[Cell|La].
+ exact(proj1 ResA e val y dst w rec ev Rs G K Ev Cc Rr B D Vv a Cell).
+ exact(proj1 ResLA e val y dst w Rs G K D Vv a La). }
exists(set_memory m y);split;[exists rec,ev;split;[|exact O]|split;[|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ S)|wstep Wl]|exact Rest]]].
- apply(marked_placement_keep y _ _ oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn [memory set_memory];exact(misses_words_sound a _ _ _ _ _(Miss a(or_introl Cell))Sm).
- intros a La;cbn [memory set_memory];exact(misses_words_sound a _ _ _ _ _(Miss a(or_intror La))Sm).
Qed.
Lemma assigns_memory(y t:state 64 F) k1 e1 k2 e2 e3 r:evaluate(Seq(Assign Global k1 e1)(Seq(Assign Global k2 e2)(panLang.Return e3)),y)=(r,t) ->
memory t=memory y.
Proof.
intros E;destruct(seq_cases _ _ _ _ _ E)as[(r' & -> & A)|(y1 & A & E2)].
- rewrite evaluate_eqn in A;cbn [evaluate_body] in A;repeat match type of A with context[match ?x with _=>_ end]=>destruct x in A end;injection A as _ <-;reflexivity.
- destruct(global_assign_effect _ _ _ _ A)as(v1 & _ & ->).
destruct(seq_cases _ _ _ _ _ E2)as[(r' & -> & A2)|(y2 & A2 & E3)].
+ rewrite evaluate_eqn in A2;cbn [evaluate_body] in A2;repeat match type of A2 with context[match ?x with _=>_ end]=>destruct x in A2 end;injection A2 as _ <-;reflexivity.
+ destruct(global_assign_effect _ _ _ _ A2)as(v2 & _ & ->).
rewrite evaluate_eqn in E3;cbn [evaluate_body] in E3;repeat match type of E3 with context[match ?x with _=>_ end]=>destruct x in E3 end;injection E3 as _ <-;reflexivity.
Qed.
Lemma step_deccall base oev ocont(y t:state 64 F) x f args q r:reached_av W root start(DecCall x One f args q)y ->
neutral_call_ok f args=true ->cm_w f=false ->frame_inv base oev ocont y ->evaluate(DecCall x One f args q,y)=(r,t) ->
(r=None \/exists v,r=Some(panSem.Return v)) ->
exists y' z,frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start q y' /\evaluate(q,y')=(r,z) /\memory t=memory z /\globals t=globals z.
Proof.
intros R Ok Ncm I E Rr.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D].
destruct(clock y=?0)eqn:Ck;[injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val| |]|];try(injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D).
destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[o z]eqn:Tail;injection E as <- <-.
destruct(pm_callee base oev ocont _ y f args b ls rt _ u R(conj eq_refl eq_refl)Ok Ncm Entry I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as(Iu & Lu).
exists(set_var x val(set_locals(locals y)u)),z;split;[refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)|apply no_enter_cont]|]].
split;[exact Tail|split;reflexivity].
Qed.
Lemma run_frames_lookup:FLOOKUP guest_table(strlit "run_frames")=Some([],(function_body guestFn_run_frames,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rest_low base oev ocont(y t:state 64 F) v:reached_av W root start pm_rest y ->frame_inv base oev ocont y ->
evaluate(pm_rest,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & _ & _ & _ & Hr);destruct pm_checks as(Ns & _ & _ & _ & _ & Nfs & _ & _ & Nw).
rewrite Hr in E,R.
destruct(step_deccall base oev ocont y t _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity) I E(or_intror(ex_intro _ v eq_refl)))as(y1 & z & I1 & L1 & R1 & E1 & Mt & _).
destruct(step_store base oev ocont y1 z _ _ _ v R1 eq_refl I1 E1)as(y2 & I2 & L2 & R2 & E2).
destruct(step_call base oev ocont y2 z _ _ _ v R2 Nfs ltac:(vm_compute;reflexivity) I2 E2)as(y3 & I3 & L3 & R3 & E3).
pose proof E3 as E3'.
destruct(call_then_return _ _ _ _ _ _ E3)as(vs & pc & ls & sh & value & u & A & L & Cb & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E3' A L Cb)as N.
destruct(call_normal y3 u _ _ vs pc ls sh value A L Cb N)as(Ck & _).
cbn [extra.OPT_MMAP] in A;injection A as <-.
assert(Entry:entry_call y3(strlit "run_frames")[]pc ls sh)by(exists [];repeat split;assumption).
assert(Rc:reached_av W root start(pcall "run_frames"[])y3)by(eapply(av_child W);[exact R3|apply seq_left_run|wstep Wl]).
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ R3))as Cy3.
assert(Pc:pc=function_body guestFn_run_frames).
{ unfold lookup_code in L;rewrite Cy3,run_frames_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst pc.
pose proof(call_lift root start y3 _ _ [] _ ls sh (av_reached _ _ _ _ _ Rc)(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(av_child W _ _ _ _ _ _ Rc(called_run _ _ _ _ _ _ _ Entry))as Rba;specialize(Rba ltac:(wstep Wl)).
destruct run_frames_shape as(Hb & _ & _).
rewrite Hb in Cb,Rb,Rba.
destruct(returned_decl_shape _ _ _ _ _ _ _ Cb)as(g & e1 & G & Sg & B1 & ->).
cbn [eval] in G;injection G as <-.
assert(Re1:reached_av W root start(Seq(While rf_guard rf_loop)(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(eapply(av_child W);[exact Rba|exact(dec_run(strlit "go")One(panLang.Const(n2w 1))_ (set_locals ls(dec_clock y3))(ValWord(n2w 1))eq_refl Sg)|wstep Wl]).
destruct(seq_cases _ _ _ _ _ B1)as[(r' & Er & Wr)|(wend & Wr & Ret)].
{ exfalso;injection Er as <-;exact(no_return_sound(While rf_guard rf_loop,_)Nw _ _ Wr value eq_refl). }
assert(Rw:reached_av W root start(While rf_guard rf_loop)(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(eapply(av_child W);[exact Re1|apply seq_left_run|wstep Wl]).
destruct I3 as(rec & ev & P3 & O3).
assert(Ie:frame_inv base oev ocont(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(exists rec,ev;split;[refine(placement_same_marked y3 _ _ _ _ _ _ _ _ P3);reflexivity|exact O3]).
assert(Go:exists w,FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))go_key=Some(ValWord w) /\w<>n2w 0).
{ exists(n2w 1);split;[unfold go_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity]|].
intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. }
pose proof(rf_while_low root start base oev ocont low LowH C0 Ms Qr Dr Gs Es LowH8 W Wn Wd Wfs Wsc Wl Tab ResA MSum ResLA LSum ArenaCM Arena(SitesAll base oev ocont)
(While rf_guard rf_loop,_)eq_refl(av_reached _ _ _ _ _ Rw)Rw Ie Go wend Wr)as Lw.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
rewrite evaluate_eqn in Rest;cbn [evaluate_body eval] in Rest;destruct(FLOOKUP _ _)in Rest;[|discriminate Rest];
destruct(_<=?_)in Rest;[injection Rest as _ <-|discriminate Rest].
intros a La;rewrite Mt;cbn [memory empty_locals set_locals].
rewrite(Lw a La);cbn [memory set_var set_locals dec_clock set_clock].
transitivity(memory y3 a);[reflexivity|];rewrite(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma if_skip_none(g:exp 64) p(y u:state 64 F):ends_out p=true ->evaluate(If g p panLang.Skip,y)=(None,u) ->u=y.
Proof.
intros K E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exfalso;exact(ends_out_sound p y u K E)|rewrite evaluate_eqn in E;injection E as <-;reflexivity].
Qed.
Lemma if_skip_noreturn(g:exp 64) p(y u:state 64 F) v:no_return p=true ->evaluate(If g p panLang.Skip,y)<>(Some(panSem.Return v),u).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(no_return_sound(p,y)K _ _ E v eq_refl)|rewrite evaluate_eqn in E;discriminate E].
Qed.
Lemma handler_low base oev ocont(y t:state 64 F) v:reached_av W root start pm_handler y ->frame_inv base oev ocont y ->
evaluate(pm_handler,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & _ & Hh & Ht & _);destruct pm_checks as(_ & _ & Nr & Nrf & Nfh & _ & _ & Np & _).
destruct pm_ends as(Ep & _).
rewrite Hh in E,R.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & A)|(y0 & A & E2)].
{ exfalso;injection Er as <-;exact(if_skip_noreturn _ _ _ _ _ Np A). }
pose proof(if_skip_none _ _ _ _ Ep A)as ->.
assert(Rt:reached_av W root start pm_htail y)by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ A)|wstep Wl]).
rewrite Ht in E2,Rt.
destruct(step_call base oev ocont y t _ _ _ v Rt Nr ltac:(vm_compute;reflexivity) I E2)as(y1 & I1 & L1 & R1 & E3).
destruct(step_store base oev ocont y1 t _ _ _ v R1 eq_refl I1 E3)as(y2 & I2 & L2 & R2 & E4).
destruct(step_store base oev ocont y2 t _ _ _ v R2 eq_refl I2 E4)as(y3 & I3 & L3 & R3 & E5).
destruct(step_call base oev ocont y3 t _ _ _ v R3 Nrf ltac:(vm_compute;reflexivity) I3 E5)as(y4 & I4 & L4 & R4 & E6).
destruct(step_call base oev ocont y4 t _ _ _ v R4 Nfh ltac:(vm_compute;reflexivity) I4 E6)as(y5 & I5 & L5 & R5 & E7).
pose proof(assigns_memory _ _ _ _ _ _ _ _ E7)as Mt.
intros a La;rewrite Mt,(L5 a La),(L4 a La),(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma dec_peel(x:varname) sh e p(s t:state 64 F) r:evaluate(Dec x sh e p,s)=(r,t) ->r<>Some Error ->
exists val u,eval s e=Some val /\sh=shape_of val /\evaluate(p,set_var x val s)=(r,u) /\t=set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e)as[val|];[|intros E;injection E as <- _;intros D;contradiction].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|intros E;injection E as <- _;intros D;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;intros[= <- <-] _;exists val,u;auto.
Qed.
Definition dlow base oev ocont(r:option(result 64))(u y:state 64 F):=
(r=None ->frame_inv base oev ocont u /\low_kept low u y) /\(forall v,r=Some(panSem.Return v) ->low_kept low u y).
Lemma dlow_other base oev ocont r(u y:state 64 F):r<>None ->(forall v,r<>Some(panSem.Return v)) ->dlow base oev ocont r u y.
Proof. intros A B;split;[intros D;contradiction|intros v D;exfalso;exact(B v D)]. Qed.
Lemma try_low base oev ocont(y u:state 64 F) r:reached_av W root start pm_try y ->frame_inv base oev ocont y ->
evaluate(pm_try,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & Htry & Hh & _);destruct pm_checks as(_ & Nd & _);destruct pm_ends as(_ & Eh).
assert(Ehand:ends_out pm_handler=true)by(rewrite Hh;exact Eh).
rewrite Htry in R,E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(clock y=?0)eqn:Ck;[injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in Ck].
rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y(strlit "depth0_prepare")[]b ls rt)by(exists [];repeat split;assumption).
destruct(evaluate(b,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]|].
apply Bool.negb_false_iff,bool_decide_spec in Sh;injection E as <- <-.
destruct(pm_callee base oev ocont _ y _ [] b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as(Iz & Lz).
split;[intros _;split;[refine(frame_inv_same base oev ocont z1 _ _ _ Iz);reflexivity|intros a La;exact(Lz a La)]|intros v D;discriminate D].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(FLOOKUP(eshapes y)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(pm_callee base oev ocont _ y _ [] b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_intror(ex_intro _ exn eq_refl)))as(Iz & Lz).
assert(Rh:reached_av W root start pm_handler(set_var(strlit "perr")exn(set_locals(locals y)z1)))
by(eapply(av_child W);[exact R|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)|wstep Wl]).
assert(Ih:frame_inv base oev ocont(set_var(strlit "perr")exn(set_locals(locals y)z1)))by(refine(frame_inv_same base oev ocont z1 _ _ _ Iz);reflexivity).
split;[intros ->;exfalso;exact(ends_out_sound _ _ _ Ehand E)|].
intros v ->;intros a La;rewrite(handler_low base oev ocont _ _ v Rh Ih E a La);exact(Lz a La).
Qed.
Lemma then_low base oev ocont(y u:state 64 F) r:
reached_av W root start(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))y ->
frame_inv base oev ocont y ->
evaluate(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)),y)=(r,u) ->
dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_checks as(Ns & _).
assert(Rok:r=None \/(exists v,r=Some(panSem.Return v)) \/((r<>None) /\forall v,r<>Some(panSem.Return v))).
{ destruct r as[[| | | |v| |]|];try(right;right;split;[discriminate 1|intros v' D;discriminate D]);[right;left;exists v;reflexivity|left;reflexivity]. }
destruct Rok as[Rn|[Rr|(Nn & Nr)]];[| |exact(dlow_other _ _ _ r u y Nn Nr)].
all:assert(Rc:r=None \/exists v,r=Some(panSem.Return v))by(first[left;exact Rn|right;exact Rr]).
all:destruct(step_deccall base oev ocont y u _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity) I E Rc)as(y1 & z & I1 & L1 & Rq & Eq & Mu & Gu).
all:assert(NE:r<>Some Error)by(destruct Rc as[->|(v & ->)];discriminate).
all:destruct(dec_peel _ _ _ _ _ _ _ Eq NE)as(v1 & z1 & V1 & S1 & Eq1 & Ez).
all:destruct(dec_peel _ _ _ _ _ _ _ Eq1 NE)as(v2 & z2 & V2 & S2 & Eq2 & Ez1).
all:assert(R2:reached_av W root start pm_try(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))
by(eapply(av_child W);[eapply(av_child W);[exact Rq|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
all:assert(I2:frame_inv base oev ocont(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))by(refine(frame_inv_same base oev ocont y1 _ _ _ I1);reflexivity).
all:destruct(try_low base oev ocont _ _ r R2 I2 Eq2)as(Fn & Fr).
all:split;[intros Dn;destruct(Fn Dn)as(Iz & Lz);split;[refine(frame_inv_same base oev ocont z2 _ _ _ Iz);[rewrite Mu,Ez,Ez1;reflexivity|rewrite Gu,Ez,Ez1;reflexivity]|]
|intros v' Dv;pose proof(Fr v' Dv)as Lz].
all:intros a La;rewrite Mu,Ez,Ez1;cbn [memory set_locals];rewrite(Lz a La);exact(L1 a La).
Qed.
Lemma depth_low base oev ocont(y u:state 64 F) r:reached_av W root start pm_depth y ->frame_inv base oev ocont y ->
evaluate(pm_depth,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & Hd & _).
rewrite Hd in E,R;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y _)as[[[w]| | ]|]eqn:G;try(injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]).
lazymatch type of R with reached_av _ _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(av_child W _ _ _ _ _ _ R Step)as RS;specialize(RS ltac:(wstep Wl));exact(then_low base oev ocont y u r RS I E).
- rewrite evaluate_eqn in E;injection E as <- <-;split;[intros _;split;[exact I|intros a _;reflexivity]|intros v D;discriminate D].
Qed.

Import Qz49e.
Definition pm_open_ready(s:state 64 F):=mapped s /\exists msg hp fp sp len gas bank oev ocont,
has_word s(strlit "msg")msg /\arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) /\
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64 /\
gas_cell s msg 120=panSem.Word len /\gas_cell s msg 40=panSem.Word gas /\gas_cell s msg 48=panSem.Word bank /\empty_word s.
Theorem pm_low(s t:state 64 F) v:reached_av W root start(function_body guestFn_process_message)s ->pm_open_ready s ->
evaluate(function_body guestFn_process_message,s)=(Some(panSem.Return v),t) ->low_kept low t s.
Proof.
intros R(Map & msg & hp & fp & sp & len & gas & bank & oev & ocont & Hm & Ap & Oa & Ev & Cc & Place & Room & Len & Gas & Bank & Ew) E.
destruct pm_shape as(Hb & Ha & _);destruct pm_checks as(_ & _ & _ & _ & _ & _ & Ng & _).
rewrite Hb in E,R.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & G)|(g1 & G & E1)].
{ exfalso;injection Er as <-;exact(no_return_sound(pm_guard,s)Ng _ _ G v eq_refl). }
assert(Gg:=G);rewrite pm_guard_shape in G;pose proof(if_skip_none _(Raise evm_tag(panLang.Const(n2w 7)))_ _ eq_refl G)as ->.
assert(R1:reached_av W root start(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open))))s)
by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ Gg)|wstep Wl]).
destruct(seq_cases _ _ _ _ _ E1)as[(r' & Er & Sk)|(g2 & Sk & E2)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(R2:reached_av W root start(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)))s)
by(eapply(av_child W);[exact R1|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
destruct(dec_peel _ _ _ _ _ _ _ E2 ltac:(discriminate))as(v1 & u1 & V1 & S1 & E3 & ->).
destruct(dec_peel _ _ _ _ _ _ _ E3 ltac:(discriminate))as(v2 & u2 & V2 & S2 & E4 & ->).
set(s3:=set_var(strlit "parent_cont")v2(set_var(strlit "parent")v1 s))in E4.
assert(R3:reached_av W root start(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)s3)
by(eapply(av_child W);[eapply(av_child W);[exact R2|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
assert(Hm3:has_word s3(strlit "msg")msg)by(unfold s3;apply has_word_other;[apply has_word_other;[exact Hm|discriminate]|discriminate]).
assert(Aa:extra.OPT_MMAP(eval s3)[Var Local(strlit "msg");panLang.Const(n2w 0)]=Some[ValWord msg;ValWord(n2w 0)])
by(cbn [extra.OPT_MMAP eval];unfold has_word in Hm3;rewrite Hm3;reflexivity).
rewrite evaluate_eqn in E4;cbn [evaluate_body] in E4;rewrite Aa in E4.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ R3))as C3.
destruct(lookup_code(code s3)(strlit "frame_open")[ValWord msg;ValWord(n2w 0)])as[[b[ls rt]]|]eqn:L;[|discriminate E4].
destruct(clock s3=?0)eqn:Ck;[discriminate E4|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E4.
assert(Entry:entry_call s3(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]b ls rt)
by(exists[ValWord msg;ValWord(n2w 0)];split;[exact Aa|split;assumption]).
unfold lookup_code in L;rewrite C3,frame_open_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of E4 with context[evaluate(?pb,?st)]=>set(fe:=st)in E4;set(fb:=pb)in E4 end.
destruct(evaluate(fb,fe))as[o1 z1]eqn:Bo.
change(evaluate(function_body guestFn_frame_open,fe)=(o1,z1))in Bo.
destruct o1 as[[| | | |cv| |]|];try discriminate E4.
destruct(_ && _)%bool eqn:Shp in E4;[|discriminate E4];apply Bool.andb_true_iff in Shp as[Sa Sb];apply bool_decide_spec in Sa,Sb.
destruct(evaluate(pm_after_open,_))as[o z]eqn:Ea;injection E4 as -> <-.
assert(Kf:has_word fe(strlit "kind")(n2w 0) /\has_word fe(strlit "msg")msg).
{ split;unfold has_word,fe;cbn [set_locals locals].
- change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 0)));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mf:mapped fe)by exact(path_mapped _ _ _ _ Ms(call_lift root start s3 _ _ _ _ _ _ (av_reached _ _ _ _ _ R3)(conj eq_refl eq_refl)Entry _ _(reached_root _ _))).
destruct Ap as(Hh & Hf & Hs).
pose proof(returned_frame_open_length fe z1 oev msg fp sp len _ Mf Ev (proj2 Kf) Hf Hs ltac:(unfold ordered_arenas in Oa;lia) Place Room Len Bo)as Fit.
destruct(stack_base_push fe z1 oev ocont msg fp sp len gas bank _ Mf Ev Cc(proj1 Kf)(proj2 Kf)Hf Hs
ltac:(unfold ordered_arenas in Oa;lia)ltac:(unfold ordered_arenas in Oa;lia)ltac:(unfold ordered_arenas in Oa;lia)Place Room Len Fit Gas Bank Ew Bo)
as(child & rec & Ecv & _ & Pz).
pose proof(opening_heap_frame fe z1 oev(n2w 0)msg hp fp sp _ Mf Ew(conj Hh(conj Hf Hs))Oa Place Room
ltac:(unfold load_table;change(memory fe(msg+n2w 120)%w)with(gas_cell s msg 120);rewrite Len;exact Fit)
Ev(ex_intro _ ocont Cc)(proj1 Kf)(proj2 Kf)Bo)as Hop.
destruct Hop as(_ & Lop & _).
destruct(frame_open_record_order fe z1 _(proj1 Mf)Bo)as(_ & (rec' & Rc & So)).
pose proof Pz as(Evz & Ccz & Chz & O0z & O8z).
rewrite Ccz in Rc;injection Rc as <-.
set(c0:=set_var(strlit "child")cv(set_locals(locals s3)z1))in Ea.
assert(I0:frame_inv rec oev ocont c0).
{ exists rec,child;split;[|exact So].
exact(placement_same_marked z1 c0 _ _ _ _ _ eq_refl eq_refl(conj Evz(conj Ccz(conj(base_marked z1 rec child Chz)(conj O0z O8z))))). }
assert(L0:low_kept low c0 s).
{ intros a La;change(memory z1 a=memory s a);exact(Lop a(LowH a La)). }
assert(Rc0:reached_av W root start pm_after_open c0)by(eapply(av_child W);[exact R3|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bo Sa Sb)|wstep Wl]).
rewrite Ha in Ea,Rc0.
destruct(seq_cases _ _ _ _ _ Ea)as[(r' & Er & Sk)|(c1 & Sk & Ea1)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Rd:reached_av W root start pm_depth c0)
by(eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|apply seq_left_run|wstep Wl]).
assert(Lz:low_kept low z c0).
{ destruct(seq_cases _ _ _ _ _ Ea1)as[(r' & Er & D)|(d & D & Ea2)].
- injection Er as <-;exact(proj2(depth_low rec oev ocont c0 z _ Rd I0 D)v eq_refl).
- destruct(proj1(depth_low rec oev ocont c0 d None Rd I0 D)eq_refl)as(Id & Ld).
destruct(seq_cases _ _ _ _ _ Ea2)as[(r' & Er & Sk)|(d1 & Sk & Ea3)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Rr:reached_av W root start pm_rest d)
by(eapply(av_child W);[eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|exact(seq_right_run _ _ _ _ D)|wstep Wl]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
intros a La;rewrite(rest_low rec oev ocont d z v Rr Id Ea3 a La);exact(Ld a La). }
intros a La;cbn [memory set_locals];rewrite(Lz a La);exact(L0 a La).
Qed.
End PM.
End Qz1000.

Module Qz1001.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c.
Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3 Qz1000 Qzfef Qz382.
Import Parameters.
Import Qze8e Qzff4.
Import Qzfd1 Qze86 Qz459 Qzff8 Qz318.
(* The writer family at the process level: the 16 names of w_names. *)
Lemma in_wn_neutral g:in_wn g=true ->neutral g=true.
Proof.
unfold in_wn;intro H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst h.
unfold w_names in I;cbn [List.map List.In] in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Lemma in_wn_disp g:disp_fn g=true ->in_wn g=false.
Proof.
unfold disp_fn;intro H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst h.
unfold disp_names in I;cbn [List.map List.In] in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Example in_wn_facts:in_wn(strlit "frame_start")=false /\in_wn(strlit "start_child")=false /\
forallb(excluded_entry(w_call in_wn)arena_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Marked obligations: residual outside the family and family summaries under scratch_order.
   Low obligations: residual outside the family and summaries at non-child_message family calls. *)
Definition marked_w {F}(pc:prog 64)(e:state 64 F):=residual_marked_av in_wn pc e /\marked_sum in_wn pc e.
Definition low_w {F}(pc:prog 64)(e:state 64 F)(a:word 64):=residual_low_av in_wn(fun x=>x=a)pc e /\
(forall p s g args q ls rt,reached_av in_wn pc e p s ->in_wn g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->table_writes_separate q(set_locals ls(dec_clock s))a).
(* The receipt record word: low := {a} for the protected a = bo+off. A process_message call kept
   by pm_low leaves a unchanged; its obligations are stated for the callee run itself, rooted at
   the callee body and its entry state. *)
Definition process_run_ready {F}(pc:prog 64)(e:state 64 F)(a:word 64):=
mapped e /\empty_shaped e /\w2n a+8<=scratchStart /\
marked_w pc e /\low_w pc e a /\
(forall q u,reached pc e(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp) /\
(forall p s args,reached_av in_wn pc e p s ->calls_here p(strlit "child_message")args ->exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp) /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc' ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v) /\
pm_open_ready e.
Lemma process_message_lookup:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(function_body guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem process_message_word {F}(st u:state 64 F) args pc ls sh v(a:word 64):code st=guest_table ->
entry_call st(strlit "process_message")args pc ls sh ->process_run_ready pc(set_locals ls(dec_clock st))a ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a.
Proof.
intros C Entry(Me & Ee & Low & (Res & MS) & (ResL & LS) & Arena & ArenaCM & Sites & Ready)Run.
destruct in_wn_facts as(Wfs & Wsc & Tab).
pose proof Entry as(vs & _ & L & _).
pose proof(entry_good_locals size_good guest_sizes_good st _ vs pc ls sh C L)as(Gl & Dg).
pose proof(checked_callee st _ args pc ls sh C Entry)as Qc.
assert(Pc:pc=function_body guestFn_process_message).
{ unfold lookup_code in L;rewrite C,process_message_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst pc.
assert(LowH:forall x,x=a ->w2n x<scratchStart)by(intros x ->;lia).
assert(LowH8:forall x,x=a ->w2n x+8<=scratchStart)by(intros x ->;exact Low).
exact(pm_low _(set_locals ls(dec_clock st))(fun x=>x=a)LowH C Me Qc Dg Gl Ee LowH8 in_wn in_wn_neutral in_wn_disp Wfs Wsc(fun g H=>H)Tab Res MS ResL
ltac:(intros ? ? ? ? ? ? ? A Wg Nc H En x ->;exact(LS _ _ _ _ _ _ _ A Wg Nc H En))ArenaCM Arena Sites _ u v(av_root _ _ _)Ready Run a eq_refl).
Qed.
(* top_message_run_frames_at for a matched wrapper entry: the process_message calls are
   discharged by process_message_word from their per-call readiness; the
   process_create_message calls stay an explicit premise. *)
End Qz1001.

Module Qz1002.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892 Qz4f.
Import Qz894 Qz378 Qz62d Qz1e Qz602 Qz3de Qz23 Qz631 Qz630.
Import SourceSemantics Parameters.
Import alignment.
Import Qz3b5 Qz54 Qze1 Qz159 Qz5f9 Qz450 Qz378.
Import ffi.
Import Qz3ba Qz3b8 Qz3b7 Qz895 Qzd76 Qz4a2 Qz4a1 Qz4a6.
Import Qzd77 Qz323 Qzfef Qz31e.
Open Scope N_scope.
(* In the message wrapper the only lexical path to a process_create_message call is to_create,
   through the routing If. When the message's target cell msg+24 holds a word >= sourceBase at
   entry, the guard is 0 there, so no top-level reached state calls process_create_message. *)
Fixpoint lex(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with
|[]=>Some p|d::r=>match descend d p with Some q=>lex r q|None=>None end end.
Fixpoint mark_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then [[]] else [])++match p with
|Seq a b=>map(cons seq_first)(mark_paths mark a)++map(cons seq_second)(mark_paths mark b)
|If _ a b=>map(cons conditional_yes)(mark_paths mark a)++map(cons conditional_no)(mark_paths mark b)
|Dec _ _ _ a=>map(cons declaration_tail)(mark_paths mark a)
|DecCall _ _ _ _ a=>map(cons binding_tail)(mark_paths mark a)
|_=>[] end.
Lemma mark_paths_sound mark ds:forall p q,lex ds p=Some q ->mark q=true ->List.In ds(mark_paths mark p).
Proof.
induction ds as[|d r IH];intros p q L M.
- injection L as E;subst q;destruct p;cbn [mark_paths];rewrite M;left;reflexivity.
- cbn [lex] in L;destruct(descend d p)as[b|]eqn:D;[|discriminate L].
destruct d,p;cbn [descend] in D;try discriminate D;injection D as <-;cbn [mark_paths];apply in_or_app;right;
first[apply in_map;exact(IH _ _ L M)
|apply in_or_app;left;apply in_map;exact(IH _ _ L M)
|apply in_or_app;right;apply in_map;exact(IH _ _ L M)].
Qed.
Section Follow.
Context {F:Type}.
Lemma follows_lex ds:forall p(s:state 64 F) q t,follows_route ds p s q t ->lex ds p=Some q.
Proof.
induction ds as[|d r IH];intros p s q t Fo;[destruct Fo as[-> _];reflexivity|].
destruct Fo as(b & u & D & _ & Rest);cbn [lex];rewrite D;exact(IH _ _ _ _ Rest).
Qed.
Lemma follows_snoc ds:forall p(s:state 64 F) q t d b u,follows_route ds p s q t ->descend d q=Some b ->child_run q t b u ->
follows_route(ds++[d])p s b u.
Proof.
induction ds as[|e r IH];intros p s q t d b u Fo D C.
- destruct Fo as[-> ->];exists b,u;split;[exact D|split;[exact C|split;reflexivity]].
- destruct Fo as(c & v & E & Cv & Rest);exists c,v;split;[exact E|split;[exact Cv|exact(IH _ _ _ _ _ _ _ Rest D C)]].
Qed.
Lemma top_follows root(s:state 64 F) p st:top_reached root s p st ->exists ds,follows_route ds root s p st.
Proof.
induction 1 as[|p q s0 _ IH|p q s0 u _ IH E|g p q s0 w _ IH E|x sh e p s0 val _ IH E Sh|key sh f args q s0 body ls rt val u _ IH En Run S1 S2].
- exists [];split;reflexivity.
- destruct IH as(ds & Fo);exists(ds++[seq_first]);exact(follows_snoc _ _ _ _ _ seq_first _ _ Fo eq_refl(seq_left_run _ _ _)).
- destruct IH as(ds & Fo);exists(ds++[seq_second]);exact(follows_snoc _ _ _ _ _ seq_second _ _ Fo eq_refl(seq_right_run _ _ _ _ E)).
- destruct IH as(ds & Fo);pose proof(branch_run g p q s0 w E)as Br.
destruct(negb(bool_decide(w=n2w 0)));[exists(ds++[conditional_yes]);exact(follows_snoc _ _ _ _ _ conditional_yes _ _ Fo eq_refl Br)|exists(ds++[conditional_no]);exact(follows_snoc _ _ _ _ _ conditional_no _ _ Fo eq_refl Br)].
- destruct IH as(ds & Fo);exists(ds++[declaration_tail]);exact(follows_snoc _ _ _ _ _ declaration_tail _ _ Fo eq_refl(dec_run _ _ _ _ _ _ E Sh)).
- destruct IH as(ds & Fo);exists(ds++[binding_tail]);exact(follows_snoc _ _ _ _ _ binding_tail _ _ Fo eq_refl(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)).
Qed.
Lemma seq_child(a b c:prog 64)(s u:state 64 F):child_run(Seq a b)s c u ->(c=a /\u=s) \/(c=b /\evaluate(a,s)=(None,u)).
Proof. inversion 1;subst;auto. Qed.
Lemma if_child g(a b c:prog 64)(s u:state 64 F):child_run(If g a b)s c u ->
exists w,eval s g=Some(ValWord w) /\c=(if negb(bool_decide(w=n2w 0))then a else b) /\u=s.
Proof. inversion 1;subst;eauto. Qed.
End Follow.
Definition selects_create(p:prog 64):bool:=match p with
|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_create_message")|_=>false end.
Example create_paths:mark_paths selects_create message_wrapper=[to_create].
Proof. vm_compute;reflexivity. Qed.
Example route_parts:create_branch<>process_call /\If route_guard create_branch process_call<>frame_results.
Proof. split;vm_compute;discriminate. Qed.
Theorem wrapper_create_unreached {F}(en st:state 64 F) msg ptr p args:
code en=guest_table ->has_word en(strlit "msg")msg ->allocated_region en msg ->
gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_create_message")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:selects_create p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [selects_create];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite create_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_yes;binding_tail;seq_second])route_body en p st)in Fo.
destruct(follows_app _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
destruct(output_prefix_target en u b msg ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & _).
rewrite(proj2 wrapper_route)in D1,C1;cbn [descend] in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn [descend] in D2;injection D2 as <-.
destruct(if_child _ _ _ _ _ _ C2)as(w & G & Br & _).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell u _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as <-;rewrite Cu in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End Qz1002.

Module Qz1003.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qz4a2 Qz4a6 Qzdf Qz320.
Import Qzd76.
Import Qzdc3 Qze78 Qz17c Qz1002 Qzfef Qz31e.
Open Scope N_scope.
(* The process_message call of the message wrapper: its only lexical path is to_ordinary, through
   the allocated prefix (alloc, clear, frame := 0) and the routing If. The callee entry keeps the
   msg word, the transported arena pointers, the memory below hp, and every global key that
   alloc and trap_with never assign (ev, cur_cont, evm_empty). *)
Definition alloc_closure:=call_closure 5000 [] [strlit "alloc"].
Definition in_alloc f:=existsb(fun g=>bool_decide(g=f))alloc_closure.
Definition alloc_key key:=List.forallb(Qz17c.entry_ok key in_alloc)(functions guestAst)=true.
Example alloc_keys:alloc_key(strlit "evm_empty") /\alloc_key(strlit "ev") /\alloc_key(strlit "cur_cont") /\in_alloc(strlit "alloc")=true.
Proof. unfold alloc_key;vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_keeps_key {F} key(Ok:alloc_key key)(s t:state 64 F)q hp fp sp:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->follows_route out_path route_body s q t ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C P O H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz81.entry_call _ _ _ _ _ _,Body:evaluate(?pb,?sb)=(Some(panSem.Return _),_) |- _=>
pose proof(run_keeps_key key in_alloc Ok(pb,sb)C(allowed_callee key in_alloc Ok _ _ _ _ _ _ C Enter(proj2(proj2(proj2 alloc_keys))))_ _ Body)as KA;
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;cbn[set_var set_locals globals];rewrite Glob;exact KA.
Qed.
Definition process_mark(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_message")|_=>false end.
Example ordinary_paths:mark_paths process_mark message_wrapper=[to_ordinary].
Proof. vm_compute;reflexivity. Qed.
Lemma process_message_table:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(function_body guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem process_call_entry {F}(en st:state 64 F) m ptr hp fp sp p args pc ls sh:
code en=guest_table ->has_word en(strlit "msg")m ->arena_pointers en hp fp sp ->ordered_arenas hp fp sp ->w2n m+176<=w2n hp ->
gas_cell en m 24=panSem.Word ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->Qz81.entry_call st(strlit "process_message")args pc ls sh ->
let e:=set_locals ls(dec_clock st) in
pc=function_body guestFn_process_message /\has_word e(strlit "msg")m /\
arena_pointers e(heap_next hp(n2w 96))fp sp /\ordered_arenas(heap_next hp(n2w 96))fp sp /\
(forall a,w2n a+8<=w2n hp ->memory e a=memory en a) /\
(forall key,alloc_key key ->FLOOKUP(globals e)key=FLOOKUP(globals en)key).
Proof.
intros C Msg P O Fit Cell R Here Entry e.
pose proof(path_code _ _ C _ _(top_reached_reached R))as Cs.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:process_mark p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [process_mark];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite ordinary_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_no])route_body en p st)in Fo.
destruct(follows_app _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
assert(Region:allocated_region en m)by(exists hp,fp,sp;auto).
destruct(output_prefix_target en u b m ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct(output_prefix_heap en u route_site hp fp sp C P O Pre)as(Pu & Ou & _ & Keep).
pose proof(fun key Ok=>prefix_keeps_key key Ok en u route_site hp fp sp C P O Pre)as Gk.
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & <- & <-).
rewrite(proj2 wrapper_route)in D1,C1;cbn [descend] in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exfalso;exact(proj2 route_parts E)].
cbn [descend] in D2;injection D2 as <-.
destruct(if_child _ _ _ _ _ _ C2)as(w & _ & _ & ->).
cbn [process_call calls_here] in Here;destruct Here as[_ <-].
pose proof Entry as(vs & Args & L & _).
cbn [extra.OPT_MMAP eval]in Args;unfold has_word in Mu;rewrite Mu in Args;injection Args as <-.
unfold lookup_code in L;rewrite Cs,process_message_table in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as Pc Ls _;subst pc ls.
split;[reflexivity|split].
- unfold e,has_word;cbn [locals set_locals].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- split;[exact Pu|split;[exact Ou|split]];[intros a Lo;exact(Keep a Lo)|intros key Ok;exact(Gk key Ok)].
Qed.
Import Qz1000 Qze7e Qz2c2 Qzd4 Qz2ac.
Import Parameters.
(* The message fields the open path reads, stated at the wrapper entry. *)
Definition entry_message_fields {F}(en:state 64 F)(m:word 64):=exists len gas bank oev ocont,
FLOOKUP(globals en)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ocont) /\empty_word en /\
gas_cell en m 120=panSem.Word len /\gas_cell en m 40=panSem.Word gas /\gas_cell en m 48=panSem.Word bank.
Theorem process_entry_ready {F}(en st:state 64 F) m ptr p args pc ls sh:
mapped en ->has_word en(strlit "msg")m ->allocated_region en m ->gas_cell en m 24=panSem.Word ptr ->entry_message_fields en m ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->Qz81.entry_call st(strlit "process_message")args pc ls sh ->
pc=function_body guestFn_process_message /\pm_open_ready(set_locals ls(dec_clock st)) /\empty_shaped(set_locals ls(dec_clock st)).
Proof.
intros M Msg(hp & fp & sp & P & O & Fit)Cell(len & gas & bank & oev & ocont & Ev & Cc & (w & Em) & Len & Gas & Bank)R Here Entry.
destruct(process_call_entry en st m ptr hp fp sp p args pc ls sh(proj1 M)Msg P O Fit Cell R Here Entry)as(Pc & Me & Pe & Oe & Keep & Gk).
destruct alloc_keys as(Ke & Kv & Kc & _).
pose proof(w2n_lt hp)as Hl.
assert(Field:forall k,k<=168 ->gas_cell(set_locals ls(dec_clock st))m k=gas_cell en m k).
{ intros k Kb;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
pose proof(path_mapped _ _ _ _ M(top_reached_reached R))as Ms.
split;[exact Pc|split].
- split;[exact Ms|].
exists m,(heap_next hp(n2w 96)),fp,sp,len,gas,bank,oev,ocont.
split;[exact Me|split;[exact Pe|split;[|split;[rewrite(Gk _ Kv);exact Ev|split;[rewrite(Gk _ Kc);exact Cc|]]]]].
+ exact Oe.
+ pose proof Oe as(_ & _ & Sf & _);destruct O as(_ & Hs & _);split;[left;lia|split;[lia|]].
rewrite !Field by lia;split;[exact Len|split;[exact Gas|split;[exact Bank|]]].
exists w;rewrite(Gk _ Ke);exact Em.
- exists(ValWord w);split;[rewrite(Gk _ Ke);exact Em|reflexivity].
Qed.
End Qz1003.

Module Qz1004.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d.
Import Qz5f7 Qz2c5 Qz318 Qz330 Qz314 Qz895 Qzfef Qz31e Qz382 Qz18 Qz2ac Qz63.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached open sites Seq q after_open of a run nested in the source run.
   Every such q is the frame_open call (no other node has after_open as its tail), and the
   paired source traversal gives ordered arenas at any frame_open site whose clock is at least
   the level L of the release facts. *)
Definition open_call(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition other_open(p:prog 64):bool:=match p with
|Seq q(Seq panLang.Skip(Seq panLang.Skip(DecCall k _ f [] _)))=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&negb(open_call(Seq q panLang.Skip))|_=>false end.
Example open_tables:forallb(excluded_entry open_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry open_call init_only)(functions guestAst)=true /\excludes_site open_call init_only first_initializer=true /\
forallb(excluded_entry other_open(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma other_open_site q:other_open(Seq q after_open)=negb(open_call(Seq q after_open)).
Proof.
unfold other_open,after_open,resume_setup.
replace(bool_decide(strlit "snapshot"=strlit "snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
replace(bool_decide(strlit "state_snapshot"=strlit "state_snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
destruct q;reflexivity.
Qed.
Theorem nested_open_arenas {F}(start e:state 64 F) pc L:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start L ->saved_pair_words Qz1e.entry_call start L ->
reached Qz1e.entry_call start pc e ->excludes_site other_open(fun _=>true)pc=true ->
forall q u,reached pc e(Seq q after_open)u ->L<=clock u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root X q u Path Low.
destruct open_tables as(T1 & T2 & T3 & T4).
pose proof(path_code _ _(proj1 M)_ _ Root)as Ce.
pose proof(excluded_reach other_open(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite other_open_site in Off;apply Bool.negb_false_iff in Off.
exact(paired_source_arena open_call start u(Seq q after_open)L T1 T2 eq_refl eq_refl T3
ltac:(intro tag;destruct tag;reflexivity) ltac:(intros tag tail;destruct tag;vm_compute;reflexivity)
M B U P Off(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
Example process_open_excluded:excludes_site other_open(fun _=>true)(function_body guestFn_process_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma open_site_call {F}(e u:state 64 F) pc q:code e=guest_table ->excludes_site other_open(fun _=>true)pc=true ->
reached pc e(Seq q after_open)u ->exists kind args,q=panLang.Call kind(strlit "frame_open")args.
Proof.
intros Ce X Path;destruct open_tables as(_ & _ & _ & T4).
pose proof(excluded_reach other_open(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite other_open_site in Off;apply Bool.negb_false_iff in Off.
destruct q;try discriminate Off;cbn [open_call] in Off;apply bool_decide_spec in Off;subst;eauto.
Qed.
End Qz1004.

Module Qz1005.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d.
Import Qz5f7 Qz2c5 Qz318 Qz330 Qz314 Qz895 Qzfef Qz31e Qz382 Qz18 Qz2ac Qz63.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached child_message call nodes of a run nested in the source run, from
   the paired source traversal, for states whose clock is at least the release level L. *)
Definition cm_call(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example cm_call_tables:forallb(excluded_entry cm_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry cm_call init_only)(functions guestAst)=true /\excludes_site cm_call init_only first_initializer=true /\
cm_call Qz1e.entry_call=false /\cm_call(Seq first_initializer after_mem_init)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem cm_call_arenas {F}(start e:state 64 F) pc L p s args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start L ->saved_pair_words Qz1e.entry_call start L ->
reached Qz1e.entry_call start pc e ->reached pc e p s ->calls_here p(strlit "child_message")args ->L<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct cm_call_tables as(T1 & T2 & T3 & T4 & T5).
assert(Obs:cm_call p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [cm_call];apply bool_decide_spec;reflexivity. }
exact(paired_source_arena cm_call start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity) ltac:(intros tag tail;destruct tag;reflexivity)
M B U P Obs(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
End Qz1005.

Module Qz1006.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz81 Qz630.
Open Scope N_scope.
Local Opaque evaluate.
(* A TimeOut at a reached child is the root's result. *)
Local Ltac resume_entry H :=
destruct H as (vs & Args & Lookup & Nonzero);
rewrite Args, Lookup, (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
Lemma child_abort {F} x p (s:state 64 F) q u:x=TimeOut \/x=Error ->
child_run p s q u ->fst(evaluate(q,u))=Some x ->fst(evaluate(p,s))=Some x.
Proof.
intros X Edge T;destruct X as[->| ->];(
destruct Edge;rewrite(evaluate_eqn _);cbn [evaluate_body];try rewrite fix_clock_evaluate;
[rewrite H,(proj2(bool_decide_spec _)H0);
change(set_var x val s)with(set_locals(locals s |+ (x,val))s) in T;
destruct(evaluate(p,set_locals(locals s |+ (x,val))s));exact T
|destruct(evaluate(p,s))as[[res|]next];cbn [fst] in T|-*;[exact T|discriminate T]
|rewrite H;exact T
|rewrite H;cbn [ValWord];destruct(negb _);exact T
|resume_entry H;
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn [fst] in T;[|discriminate T];
injection T as ->;destruct kind as[[[[k name]|]handler]|];reflexivity
|resume_entry H;
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn [fst] in T;[|discriminate T];
injection T as ->;reflexivity
|rewrite H;cbn [ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];
rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn [negb];
destruct(evaluate(p,dec_clock s))as[[res|]next];cbn [fst] in T;[|discriminate T];injection T as ->;reflexivity
|rewrite H;cbn [ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];
rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn [negb];rewrite H2;destruct H3 as[->| ->];exact T
|resume_entry H;rewrite H0;
rewrite(proj2(bool_decide_spec _)eq_refl),H1;
rewrite(proj2(bool_decide_spec _)H2),H3;exact T
|resume_entry H;rewrite H0;
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);
destruct(evaluate(q,_))eqn:E;cbn [fst] in T|-*;exact T]).
Qed.
Theorem reached_abort {F} x root(start:state 64 F) p s:x=TimeOut \/x=Error ->
reached root start p s ->fst(evaluate(p,s))=Some x ->fst(evaluate(root,start))=Some x.
Proof. intros X;induction 1;intro T;[exact T|exact(IHreached(child_abort _ _ _ _ _ X H0 T))]. Qed.
(* A reached call site of a returning run has a nonzero clock and consumes a tick. *)
Theorem reached_call_slack {F} root(start t:state 64 F) v p s kind f args:
evaluate(root,start)=(Some(Return v),t) ->reached root start(Seq(panLang.Call kind f args)p)s ->clock t<clock s.
Proof.
intros Run R.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(Seq(panLang.Call kind f args)p,s))<>Some x).
{ intros x X Tc;pose proof(reached_abort _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn [fst] in Root;destruct X as[->| ->];discriminate Root. }
assert(Unf:forall w,evaluate(panLang.Call kind f args,s)=w ->fst(evaluate(Seq(panLang.Call kind f args)p,s))=
match w with(None,s1)=>fst(evaluate(p,s1))|(r,_)=>r end).
{ intros w Ew;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Ew;destruct w as[[r|]x];reflexivity. }
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
- exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite(Unf(Some TimeOut,empty_locals s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
- assert(E:Qz81.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
Import Qz31e.
(* Any reached call node (Call or DecCall) of a returning run consumes a tick. *)
Theorem reached_calls_slack {F} root(start t:state 64 F) v p s f args:
evaluate(root,start)=(Some(Return v),t) ->reached root start p s ->calls_here p f args ->clock t<clock s.
Proof.
intros Run R Here.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(p,s))<>Some x).
{ intros x X Tc;pose proof(reached_abort _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn [fst] in Root;destruct X as[->| ->];discriminate Root. }
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->].
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+ exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
+ assert(E:Qz81.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+ exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
+ assert(E:Qz81.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
End Qz1006.

Module Qz1007.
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
Import Qzaa9 Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qz3ae Qz17c Qzfdb Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz318 Qz44f Qz4a Qz17b Qz32a Qz23 Qz319 Qz3ac Qz333 Qz3ad Qz31b Qz378 Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz7 Qz414 Qz416 Qz41a Qz18 Qz64a Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qz9d Qzd03 Qz382 Qz5bf Qz5be Qzfe0 Qz2ac Qz5d5 Qz5bd Qz61c Qze1 Qz630 Qz31e Qz5fa Qz81 Qz88f Qz5fc Qz54 Qz55 Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze3 Qze97 Qz62d Qz709 Qz1e Qzaa7 Qz331 Qz600 Qz5ff Qz647 Qz159 Qzff0 Qzfef Qzff1 Qz173 Qz16f Qz17a Qz5bb Qz4f Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c. Import Qze8e Qzff4 Qz1005 Qz1006.
Open Scope N_scope. Local Opaque evaluate guest_table. Import Qzf1. Import Qz4c Qz42. Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55. Import Qz81 Qze1 Qz17a Qze74 Qz88c. Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3 Qz1000 Qzfef Qz382.
Import Qz1001.
Import Parameters.
Import Qz1002 Qz4a2 Qz1003.
Import Qz1004 Qz895.
Open Scope N_scope.
(* The Arena obligation from the paired source traversal. Clients supply either a strict clock
   slack at the open sites inside the process_message call, or lower+1 <= clock ret. *)
Definition process_core_obligations {F}(pc:prog 64)(e:state 64 F)(a:word 64):=
marked_w pc e /\low_w pc e a /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc' ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v).
Lemma wrapper_callee_reached {F}(en st:state 64 F) p f args pc ls sh:
top_reached message_wrapper en p st ->calls_here p f args ->Qz81.entry_call st f args pc ls sh ->
reached message_wrapper en pc(set_locals ls(dec_clock st)).
Proof.
intros R Here Entry;eapply reached_child;[exact(top_reached_reached R)|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)].
Qed.




(* General wrapper: every open site inside the process_message call is a reached frame_open call
   of the returning wrapper run, so the run's final clock is strictly below the site's. *)
End Qz1007.

Module Qz1008.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d.
Import Qz5f7 Qz2c5 Qz318 Qz330 Qz314 Qz895 Qzfef Qz31e Qz382 Qz18 Qz2ac Qz63.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached start_child call nodes of a run nested in the source run, from
   the paired source traversal, for states whose clock is at least the release level L. *)
Definition start_call(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "start_child")|_=>false end.
Example start_call_tables:forallb(excluded_entry start_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry start_call init_only)(functions guestAst)=true /\excludes_site start_call init_only first_initializer=true /\
start_call Qz1e.entry_call=false /\start_call(Seq first_initializer after_mem_init)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem start_call_arenas {F}(start e:state 64 F) pc L p s args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start L ->saved_pair_words Qz1e.entry_call start L ->
reached Qz1e.entry_call start pc e ->reached pc e p s ->calls_here p(strlit "start_child")args ->L<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct start_call_tables as(T1 & T2 & T3 & T4 & T5).
assert(Obs:start_call p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [start_call];apply bool_decide_spec;reflexivity. }
exact(paired_source_arena start_call start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity) ltac:(intros tag tail;destruct tag;reflexivity)
M B U P Obs(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
End Qz1008.

Module Qz1009.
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
Import Qzaa9 Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qz3ae Qz17c Qzfdb Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz318 Qz44f Qz4a Qz17b Qz32a Qz23 Qz319 Qz3ac Qz333 Qz3ad Qz31b Qz378 Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz7 Qz414 Qz416 Qz41a Qz18 Qz64a Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qz9d Qzd03 Qz382 Qz5bf Qz5be Qzfe0 Qz2ac Qz5d5 Qz5bd Qz61c Qze1 Qz630 Qz31e Qz5fa Qz81 Qz88f Qz5fc Qz54 Qz55 Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze3 Qze97 Qz62d Qz709 Qz1e Qzaa7 Qz331 Qz600 Qz5ff Qz647 Qz159 Qzff0 Qzfef Qzff1 Qz173 Qz16f Qz17a Qz5bb Qz4f Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c. Import Qze8e Qzff4.
Open Scope N_scope. Local Opaque evaluate guest_table. Import Qzf1. Import Qz4c Qz42. Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55. Import Qz81 Qze1 Qz17a Qze74 Qz88c. Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3 Qz1000 Qzfef Qz382.
Import Qz1001.
Import Parameters.
Import Qz1002 Qz4a2.

Import Qz1007 Qz1003 Qz1004 Qz1006 Qz1008 Qz17c Qz895.
Open Scope N_scope.
(* The start_child site readiness inside the process_message call, discharged:
   mapped by path_mapped, evm_empty kept (only evm_init and main can assign it), and
   scratchStart <= child_mem_mark from the arenas at the call (paired source traversal plus the
   call's clock slack in the returning wrapper run). Only the residual store obligations remain. *)
Definition empty_keep_allow(f:funname):bool:=negb(bool_decide(f=strlit "evm_init")) && negb(bool_decide(f=strlit "main")).
Example empty_kept:List.forallb(Qz17c.entry_ok(strlit "evm_empty")empty_keep_allow)(functions guestAst)=true /\
Qz17c.keeps_key(strlit "evm_empty")empty_keep_allow(function_body guestFn_process_message)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition process_residuals {F}(pc:prog 64)(e:state 64 F)(a:word 64):=marked_w pc e /\low_w pc e a.
Lemma wrapper_process_residual_core {F}(start en ret:state 64 F) out lower mw ptr p st args pc ls sh cell:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start message_wrapper en ->lower<=clock ret ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
has_word en(strlit "msg")mw ->allocated_region en mw ->gas_cell en mw 24=panSem.Word ptr ->
entry_message_fields en mw ->top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz81.entry_call st(strlit "process_message")args pc ls sh ->
process_residuals pc(set_locals ls(dec_clock st))cell ->process_core_obligations pc(set_locals ls(dec_clock st))cell.
Proof.
intros M B Prior Saved Enter Time Run Msg Region Cell Fields R Here Entry (Rm & Rl).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split;[exact Rm|split;[exact Rl|]].
intros base oev ocont p' s args' pc' ls' sh' rec ev Path Here' Entry' Placed Order c v m La.
destruct(process_entry_ready en st mw ptr p args pc ls sh Me Msg Region Cell Fields R Here Entry)as(Pc & Ready & _).
destruct Ready as(Map & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ew).
assert(Ce:code(set_locals ls(dec_clock st))=guest_table)by exact(proj1 Map).
pose proof(reached_trans _ _ _ _ _ _(wrapper_callee_reached en st p _ args pc ls sh R Here Entry)Path)as Rw.
split;[exact(path_mapped _ _ _ _ Map Path)|split].
- destruct Ew as(w & Gw);exists w.
destruct empty_kept as(Ek & Kp).
rewrite <-Pc in Kp.
pose proof(proj2(reached_keeps_key(strlit "evm_empty")empty_keep_allow Ek pc _ p' s Ce Kp Path))as G.
change(FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w));rewrite G;exact Gw.
- pose proof(reached_calls_slack _ _ _ _ _ _ _ _ Run Rw Here')as Strict.
destruct(start_call_arenas start(set_locals ls(dec_clock st))pc(lower+1)p' s args' M B Prior Saved
(reached_trans _ _ _ _ _ _ Enter(wrapper_callee_reached en st p _ args pc ls sh R Here Entry))Path Here' ltac:(lia))
as(hp & fp & sp & (_ & Fp & _) & Ord).
destruct La as(_ & _ & _ & _ & _ & Fv & _);rewrite Fp in Fv;injection Fv as ->.
unfold ordered_arenas in Ord;lia.
Qed.
End Qz1009.

Module Qz100a.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Import Qzf1.
Import Qz4c Qz42.
Import Qz3a0 Qz2b5 Qzf3 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c Qze75.
Import Qze3 Qz17b Qzde Qze76 Qze77 Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qze82 Qz60f Qz6b4 Qz2c2 Qz458 Qz456 Qz319 Qz2df Qz45c Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qze89 Qze8b Qz481 Qzfd0 Qz31e.
Import Parameters.
Import alignment.
Import LowCells Qz17a Qze8d Qz622 Qz318.
Import list.
Import alist.
Import Qze8e.
Open Scope N_scope.
(* Layered families: stores outside W0 calls split into those outside W0 and W calls, and those
   inside a W call reached outside both. Summaries for the W calls then reduce the residual
   obligations relative to W0 u W to those relative to W0. *)
Section Layer.
Context {F:Type}(W0 W:funname->bool).








End Layer.
End Qz100a.

Module Qz100b.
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
Import Qzaa9 Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qz3ae Qz17c Qzfdb Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz318 Qz44f Qz4a Qz17b Qz32a Qz23 Qz319 Qz3ac Qz333 Qz3ad Qz31b Qz378 Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz7 Qz414 Qz416 Qz41a Qz18 Qz64a Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qz9d Qzd03 Qz382 Qz5bf Qz5be Qzfe0 Qz2ac Qz5d5 Qz5bd Qz61c Qze1 Qz630 Qz31e Qz5fa Qz81 Qz88f Qz5fc Qz54 Qz55 Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze3 Qze97 Qz62d Qz709 Qz1e Qzaa7 Qz331 Qz600 Qz5ff Qz647 Qz159 Qzff0 Qzfef Qzff1 Qz173 Qz16f Qz17a Qz5bb Qz4f Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qzf1. Import Qz4c Qz42. Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55. Import Qz81 Qze1 Qz17a Qze74 Qz88c. Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3 Qz1000 Qzfef Qz382.
Import Qz1001.
Import Parameters.
Import Qz1002 Qz4a2.

Import Qz1007 Qz1003 Qz1004 Qz1006 Qz1008 Qz17c Qz895.
Import Qz1009 Qze8e Qzff5.
Import Qzff6 Qz100a Qzff4.
Open Scope N_scope.
(* The writer family {memzero, msg_new_scratch}. *)
Definition w2(f:funname):bool:=memzero_w f || msg_scratch_w f.












(* process_residuals_w2 was replaced by process_residuals_w4 (option (b): the marked summaries take scratch_order at the call). *)
End Qz100b.

Module Qz100c.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz17a Qz17b Qzfd Qz81 Qz44a.

Import Qz622 Qz623.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* memcpy with the destination range on either side of the protected word. *)
Theorem separate_copy_block {F} d p:copy_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [copy_store single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
cbn [eval] in Read;destruct(eval s src) as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn [mem_load_f] in Read;destruct(classical_dec _) in Read;try discriminate Read.
destruct(is_wf_shape (structs s) One) in Read;try discriminate Read;injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.
Definition sep_write_prefix {F} dst size addr p := @copy_prefix F dst size p /\
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr p s.
Lemma sep_copy_loop {F} dst size addr full d p:
copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->
@sep_write_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply copy_loop_no_return,Ordinary|exact(copy_loop_segment dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(separate_copy_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.
Lemma sep_write_seq {F} dst size addr p q:@sep_write_prefix F dst size addr p -> @sep_write_prefix F dst size addr q ->
@sep_write_prefix F dst size addr(Seq p q).
Proof.
intros(P & L)(Q & R);split;[exact(copy_prefix_seq _ _ _ _ P Q)|].
intros s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma sep_write_if {F} dst size addr g p:@sep_write_prefix F dst size addr p -> @sep_write_prefix F dst size addr(If g p Skip).
Proof.
intros(P & S);split;[exact(copy_prefix_if _ _ _ _ P)|].
intros s Cur;apply safe_write_if;[exact(S s Cur)|apply safe_simple_write;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma sep_write_tail {F} dst size addr p q:@sep_write_prefix F dst size addr p ->
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr q s) ->
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr(Seq p q)s.
Proof. intros(P & L) R s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem memcpy_separate_range {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->table_writes_separate(function_body guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") memcpy_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(sep_write_tail dst size addr).
2:{ apply sep_write_tail;[|apply sep_write_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(sep_copy_loop dst size addr true 8)|apply(sep_copy_loop dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply sep_write_if,sep_write_seq.
all:first [apply(sep_copy_loop dst size addr true 32)|apply(sep_copy_loop dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qz100c.

Module Qz100d.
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
Import Qzaa9 Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qz3ae Qz17c Qzfdb Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz318 Qz44f Qz4a Qz17b Qz32a Qz23 Qz319 Qz3ac Qz333 Qz3ad Qz31b Qz378 Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz7 Qz414 Qz416 Qz41a Qz18 Qz64a Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qz9d Qzd03 Qz382 Qz5bf Qz5be Qzfe0 Qz2ac Qz5d5 Qz5bd Qz61c Qze1 Qz630 Qz31e Qz5fa Qz81 Qz88f Qz5fc Qz54 Qz55 Qz316 Qz330 Qz5fd Qz64e Qz389 Qz32b Qz329 Qze3 Qze97 Qz62d Qz709 Qz1e Qzaa7 Qz331 Qz600 Qz5ff Qz647 Qz159 Qzff0 Qzfef Qzff1 Qz173 Qz16f Qz17a Qz5bb Qz4f Qz697 Qzcf1 Qzab6 Qzfdc Qzfee Qzfe1.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qzf1. Import Qz4c Qz42. Import Qz3a0 Qz2b5 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55. Import Qz81 Qze1 Qz17a Qze74 Qz88c. Import Qze3 Qz17b Qzde Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qz2c2 Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8 Qza1 Qzc14 ProtectedGlobal Qz304 Qz8f Qzfa7 Qze89 Qzfd0 Qzff2 Qzff8 Qz31e Qz456 Qz458 Qz2df Qz319 Qz45c Qze82 Qz60f Qze77 Qze76 Qz2ac Qzff9 LowCells Qzffa Qzffb Qzffe Qz63 Qzfff Qze75 Qzdbc Qz6f5 Qz6b4 Qzf3 Qz1000 Qzfef Qz382.
Import Qz1001.
Import Parameters.
Import Qz1002 Qz4a2.

Import Qz1007 Qz1003 Qz1004 Qz1006 Qz1008 Qz17c Qz895.
Import Qz1009 Qze8e Qzff5.
Import Qzff6 Qz100a Qzff4.
Import Qz100b Qz100c Qzff3 Qzef.
Import list.
Import alist.
Open Scope N_scope.
(* The memcpy family member and the family {memzero, msg_new_scratch, memcpy}. *)
Definition memcpy_w(f:funname):bool:=bool_decide(f=strlit "memcpy").
Lemma memcpy_table:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Definition memcpy_avoids {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d src n,
extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma memcpy_summary {F}(s:state 64 F) args q ls rt a:code s=guest_table ->entry_call s(strlit "memcpy")args q ls rt ->
memcpy_avoids s args a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Proof.
intros C(vs & A & L & _)Ok.
unfold lookup_code in L;rewrite C,memcpy_table in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn [List.map] in B.
destruct(rel_cons _ _ _ _ B)as(y0 & r0 & -> & S0 & B0);destruct(rel_cons _ _ _ _ B0)as(y1 & r1 & -> & S1 & B1).
destruct(rel_cons _ _ _ _ B1)as(y2 & r2 & -> & S2 & B2);rewrite(rel_nil _ _ B2)in A.
cbn [snd] in S0,S1,S2;destruct(shaped_one y0(eq_sym S0))as(d & ->);destruct(shaped_one y1(eq_sym S1))as(sr & ->);
destruct(shaped_one y2(eq_sym S2))as(n & ->).
destruct(Ok d sr n A)as(Fit & Room & Sep).
apply(memcpy_separate_range _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];
unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
Definition w3(f:funname):bool:=w2 f || memcpy_w f.












(* process_residuals_w3 was replaced by process_residuals_w4 (option (b): the marked summaries take scratch_order at the call). *)
End Qz100d.

Module Qz100e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze6f.
Import Qz4f5 Qzfc7 Qz4c4 Qz190 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfcc Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbc Qzfa1.
Import Qzfcf SiteEm Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfbb Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qzfc9 Qzfca Qze89 Qz473.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Reusable heap-writer rule in run-level form (a helper keeping the protected globals keeps pcore
   when its run keeps the protected cells), and the actual footprints of memcpy, st_be32 and st_be64
   under a destination-below-cur_cont site premise (as W4's bulk_below). *)


Lemma hcell_above(ev rec a:word 64):frame_record ev ->w2n rec+104<=w2n ev ->hcell ev a ->w2n rec+8<=w2n a.
Proof.
intros Fr B Ha;destruct(hcell_offsets ev a Ha)as(j & -> & J);pose proof(off_le ev Fr j ltac:(lia))as L.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Lemma two_word_entry {F}(x:state 64 F) f args p ls rt b(pv v:panSem.v 64):code x=guest_table ->
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(b,One)) ->entry_call x f args p ls rt ->
extra.OPT_MMAP(eval x)args=Some[pv;v] ->p=b /\FLOOKUP ls(strlit "p")=Some pv.
Proof.
intros C D(vs & A' & L & _)A;rewrite A in A';injection A' as <-.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
split;[reflexivity|cbn[ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.






(* The handler-step site theorem with the run-level heap rule. *)
Section CoreSites5.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Dd:decls_good dest_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Gd:good_locals dest_good start.
Hypothesis Es:empty_shaped start.
Hypothesis Fr:frame_record ev.
Hypothesis RawRes:forall de dv(s:state 64 F) dst v,reached root start(panLang.Store de dv)s ->ev_offset de=None ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F) dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapKeep:forall site f args(x:state 64 F) p ls rt o z,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
forall a,hcell ev a ->memory z a=memory x a.




End CoreSites5.
End Qz100e.

Module Qz100f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze6f.
Import Qz4f5 Qzfc7 Qz4c4 Qz190 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfcc Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbc Qzfa1.
Import Qzfcf SiteEm Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfbb Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz100e Qz4f Qz63 Qz67 Qz2ef.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Destination bounds for the heap-helper footprints. An alloc result of size n ends at or below
   scratchStart (alloc's own limit check) when heap_ptr <= scratchStart at the call; an EVM-memory
   window [mem+off, mem+off+n) with off+n <= len ends at or below frame_mem_ptr. Both lie at or below
   cur_cont under the scratch order, which is the site premise of memcpy_hkeep/st_be*_hkeep. *)
Theorem alloc_dest {F}(x z:state 64 F) args b ls rt(nv:word 64) v:code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|].
change(w2n heap_limit)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.




(* The composed site facts: memcpy into an alloc block of the same size, and memcpy into the EVM window. *)
End Qz100f.

Module Qz1010.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze6f.
Import Qz4f5 Qzfc7 Qz4c4 Qz190 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfcc Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbc Qzfa1.
Import Qzfcf SiteEm Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfbb Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz17d Qz9d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz100e Qz4f Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz100d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Intra-procedural reach: child steps that stay in the current activation (no callee entry). *)
Inductive lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->lchild(Dec x sh e p)s p(set_var x val s)
| l_seql p q s:lchild(Seq p q)s p s
| l_seqr p q s u:evaluate(p,s)=(None,u) ->lchild(Seq p q)s q u
| l_branch g p q s w:eval s g=Some(ValWord w) ->lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s
| l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->lchild(While g p)s p(dec_clock s)
| l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
lchild(While g p)s(While g p)u
| l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->
is_valid_value s Local key exn=true ->lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
| l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->
lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Lemma lchild_child {F} p(s:state 64 F) q u:lchild p s q u ->child_run p s q u.
Proof. destruct 1;econstructor;eassumption. Qed.
Lemma child_cases {F} p(s:state 64 F) q u:child_run p s q u ->
lchild p s q u \/exists f args ls rt,calls_here p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
| lr0:lreach root start root start
| lrs p s q u:lreach root start p s ->lchild p s q u ->lreach root start q u.
Lemma lreach_reached {F} root(start:state 64 F) q u:lreach root start q u ->reached root start q u.
Proof. induction 1 as[|p s q u R IH L];[apply reached_root|exact(reached_child _ _ _ _ _ _ IH(lchild_child _ _ _ _ L))]. Qed.
(* Every reached node lies in the root activation or in the activation of some reached call. *)
Theorem activation_split {F} root(start:state 64 F) q u:reached root start q u ->
lreach root start q u \/exists p s f args b ls rt,reached root start p s /\calls_here p f args /\entry_call s f args b ls rt /\
lreach b(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply lr0.
- destruct(child_cases p s q u Edge)as[L|(f & args & ls & rt & Here & En & ->)].
+ destruct IH as[A|(p0 & s0 & f & args & b & ls & rt & R0 & H0 & E0 & A)];[left;exact(lrs _ _ _ _ _ _ A L)|].
right;exists p0,s0,f,args,b,ls,rt;repeat split;try assumption;exact(lrs _ _ _ _ _ _ A L).
+ right;exists p,s,f,args,q,ls,rt;repeat split;try assumption;apply lr0.
Qed.
Lemma lreach_code {F} root(start:state 64 F) q u:code start=guest_table ->lreach root start q u ->code u=guest_table.
Proof. intros C R;exact(path_code _ _ C _ _(lreach_reached _ _ _ _ R)). Qed.
(* The alloc tracker: env pairs (x,n) such that local x holds an alloc block of the size held in n. *)


Definition kl(pr:varname->bool)(env:list(varname*varname)):=filter(fun e=>pr(fst e)&&pr(snd e))env.
Definition neqv(y:varname)(k:varname):bool:=negb(bool_decide(k=y)).
Definition pmem(x n:varname)(env:list(varname*varname)):bool:=existsb(fun e=>bool_decide(fst e=x)&&bool_decide(snd e=n))env.
Definition ab_site(env:list(varname*varname))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "memcpy") then match args with [Var Local x;_;Var Local n]=>pmem x n env |_=>true end else true.
Definition envdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*varname)):=
let e':=kl(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [Var Local n]=>if bool_decide(n=y) then e' else(y,n)::e' |_=>e' end else e'.
Fixpoint ab(env:list(varname*varname))(p:prog 64):bool:=match p with
| Seq a b=>ab env a && ab(kl(fun k=>keeps_local k a)env)b
| If _ a b=>ab env a && ab env b
| While _ b=>ab(kl(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>ab(kl(neqv y)env)b
| DecCall y _ f args b=>ab_site env f args && ab(envdc y f args env)b
| panLang.Call o f args=>ab_site env f args && match o with Some(_,Some(_,(key,h)))=>ab(kl(neqv key)env)h |_=>true end
| _=>true end.








Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma neqv_true y k:neqv y k=true ->y<>k.
Proof. unfold neqv;intros H E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. Qed.








End Tracker.
End Qz1010.

Module Qz1011.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import Qzfcf SiteEm Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d CoreSites3 Qz17d Qz9d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz100e Qz4f Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz100d Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* First-step decompositions of the intra-procedural reach. *)
Lemma lreach_first {F} p(s:state 64 F) q u:lreach p s q u ->(q=p /\u=s) \/exists r w,lchild p s r w /\lreach r w q u.
Proof.
induction 1 as[|p0 s0 q u R IH L];[left;auto|].
destruct IH as[(-> & ->)|(r & w & L0 & R0)];right;[exists q,u;split;[exact L|apply lr0]|exists r,w;split;[exact L0|exact(lrs _ _ _ _ _ _ R0 L)]].
Qed.
Lemma lreach_deccall {F} k sh f args tl(s:state 64 F) q u:lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl /\u=s) \/exists body ls rt val z,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|eassumption]]].
Qed.
Lemma lreach_seq {F} a b(s:state 64 F) q u:lreach(Seq a b)s q u ->
(q=Seq a b /\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach b w q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;assumption].
Qed.
Lemma lreach_if {F} g a b(s:state 64 F) q u:lreach(If g a b)s q u ->
(q=If g a b /\u=s) \/exists w,eval s g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)s q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists w0;split;assumption.
Qed.
Lemma lreach_plain {F} o f args(s:state 64 F) q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[(E & _)|(r & w & L & _)];[exact E|inversion L]. Qed.
Lemma lreach_plain2 {F} o f args(s:state 64 F) q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args /\u=s.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|inversion L]. Qed.
Lemma lreach_leaf {F} p(s:state 64 F) q u:(forall r w,~lchild p s r w) ->lreach p s q u ->q=p.
Proof. intros N R;destruct(lreach_first _ _ _ _ R)as[(E & _)|(r & w & L & _)];[exact E|destruct(N r w L)]. Qed.
(* State-keeping callees. *)
Lemma reader_keep {F}(s z:state 64 F) f args body ls rt r:arithmetic_reader 5 f=true ->code s=guest_table ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s /\globals z=globals s.
Proof.
intros Rd C(vs & _ & L & _)E;rewrite C in L.
pose proof(arithmetic_reader_sound 5 f Rd vs body ls rt L(set_locals ls(dec_clock s))z r C E)as MG.
exact(conj(f_equal fst MG)(f_equal snd MG)).
Qed.
Lemma pop_keep {F}(s z:state 64 F)(ev sp:word 64) body ls rt v:mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->entry_call s(strlit "stack_pop")[]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\(forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a) /\gas_cell z ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros M Fr Ev S En E.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Read:eval(set_locals ls(dec_clock s))(gas_load(strlit "ev")16)=Some(ValWord sp)).
{ apply(frame_slot_read _ ev 16 sp Ev);[apply(scalar_frame_access _ ev 16 Me Fr);[lia|reflexivity]|exact S]. }
destruct(stack_pop_frame(set_locals ls(dec_clock s))z ev sp v Ev Read E)as(G & S16 & Rest);exact(conj G(conj Rest S16)).
Qed.
Lemma cont_key {F}(s z:state 64 F) k v x:x<>k ->FLOOKUP(locals(set_var k v(set_locals(locals s)z)))x=FLOOKUP(locals s)x.
Proof. intro N;rewrite set_var_key by(intro E;exact(N(eq_sym E)));reflexivity. Qed.
Lemma cont_here {F}(s z:state 64 F) k v:FLOOKUP(locals(set_var k v(set_locals(locals s)z)))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma entry_locals {F}(s:state 64 F) f args body ls rt params b0 r0 vs:code s=guest_table ->
FLOOKUP guest_table f=Some(params,(b0,r0)) ->entry_call s f args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->
body=b0 /\ls=FEMPTY |++ ZIP(List.map fst params,vs).
Proof.
intros C D(vs' & A & L & _)A';rewrite A' in A;injection A as <-.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L;intros;subst;auto|discriminate L].
Qed.
Lemma if_raise_none {F} g x e(s t:state 64 F):evaluate(If g(Raise x e)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try(intro E;injection E as E _;discriminate E).
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[|intro E;injection E;intros;subst;reflexivity].
destruct(FLOOKUP _ _),(eval s e);try(intro E;injection E as E _;discriminate E);destruct(_ && _)%bool;intro E;injection E as E _;discriminate E.
Qed.
Ltac notsite Here:=cbn[calls_here]in Here;first[(let Hf:=fresh in destruct Here as[Hf _];discriminate Hf)|exact(False_ind _ Here)].
Section RdcWalk.
Context {F:Type}(e:state 64 F)(ev mem cur cap:word 64).
Definition Wst(g:fmap mlstring(panSem.v 64))(s:state 64 F):=code s=guest_table /\mapped s /\globals s=g /\
gas_cell s ev 24=panSem.Word mem /\gas_cell s ev 32=panSem.Word cur /\gas_cell s ev 40=panSem.Word cap.
Lemma W_reader g(s:state 64 F) f args b ls rt k v z:Wst g s ->arithmetic_reader 5 f=true ->entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Wst g(set_var k v(set_locals(locals s)z)) /\memory z=memory s.
Proof.
intros(C & M & G & C24 & C32 & C40)Rd En E;destruct(reader_keep s z f args b ls rt _ Rd C En E)as(Mz & Gz).
split;[|exact Mz].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(mapped_preserved _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold gas_cell;cbn[memory set_var set_locals];rewrite Mz;repeat split;assumption.
Qed.
Lemma W_pop g(s:state 64 F) b ls rt k v z sp0:Wst g s ->frame_record ev ->FLOOKUP g(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp0 ->entry_call s(strlit "stack_pop")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Wst g(set_var k v(set_locals(locals s)z)) /\gas_cell(set_var k v(set_locals(locals s)z))ev 16=panSem.Word(sp0-n2w 1)%w /\
memory z(ev+n2w 64)%w=memory s(ev+n2w 64)%w.
Proof.
intros(C & M & G & C24 & C32 & C40)Fr Ev S16 En E.
destruct(pop_keep s z ev sp0 b ls rt v M Fr ltac:(rewrite G;exact Ev)S16 En E)as(Gz & Rest & N16).
pose proof(off_ne ev Fr)as NO.
split;[|split;[exact N16|apply Rest;apply NO;lia]].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(mapped_preserved _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold gas_cell in *;cbn[memory set_var set_locals];rewrite !Rest by(apply NO;lia);repeat split;assumption.
Qed.
End RdcWalk.
Lemma mmap3 {A B}(f:A->option B) x0 x1 x2 y0 y1 y2:extra.OPT_MMAP f[x0;x1;x2]=Some[y0;y1;y2] ->f x0=Some y0 /\f x1=Some y1 /\f x2=Some y2.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2);intro H;try discriminate H;injection H as -> -> ->;auto. Qed.
Lemma no_lchild_leaf {F} p(s:state 64 F):match p with Raise _ _|panLang.Skip|panLang.Return _=>True|_=>False end ->forall r w,~lchild p s r w.
Proof. intros H r w L;destruct L;contradiction. Qed.


(* The memcpy footprint at op_returndatacopy's copy site. *)
End Qz1011.

Module Qz1012.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz42 Qz55 Qz82 Qz708 Qz18 Qzc8b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc8c.
Import Qzc8d.
Lemma point_while_frame {F} key limit test body:
framed key body=true -> @lower_frame F key limit body ->
@lower_frame F key limit (While test body).
Proof.
intros Fr Run s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s test) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[|injection E as <- <-;reflexivity].
destruct(clock s=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(body,dec_clock s)) as [o u] eqn:H.
pose proof(Run (dec_clock s) u base o M K Room H a Low) as Mem.
pose proof(evaluate_clock _ _ _ _ H) as Spent;cbn [clock set_clock dec_clock] in Spent.
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
all: assert(Ku:has_word u key base) by (unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ H Logic.I);exact K);
rewrite(IH (clock u) ltac:(lia) u eq_refl t base r (mapped_preserved _ _ _ _ H M) Ku Room E a Low);exact Mem.
Qed.

Definition multiplication_target:=strlit "out".
Definition multiplication_step (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::_)=>
bool_decide(k=multiplication_target) &&
(bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_add_affine"))
|_=>false end.
Lemma addition_contract {F}:@point_call_contract F (strlit "ec_add_affine").
Proof.
intros base vs body ls sh L;set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP guest_table(strlit "ec_add_affine")=Some([(pt,One);(strlit "ax",wide);(strlit "ay",wide)],(function_body guestFn_ec_add_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split;[|apply ec_add_affine_frame].
destruct vs as [|v [|w rest]];cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma multiplication_step_frame {F} p:multiplication_step p=true ->@lower_frame F multiplication_target 95 p.
Proof.
destruct p;cbn [multiplication_step];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point.
apply Bool.orb_true_iff in Ok as [D|A];[apply bool_decide_spec in D;subst;apply second_stage_contract;reflexivity|apply bool_decide_spec in A;subst;apply addition_contract].
Qed.
Definition multiplication_leaf p:=multiplication_step p || arithmetic_body(arithmetic_function 4)p.
Lemma multiplication_leaf_sound {F} p:multiplication_leaf p=true ->@lower_frame F multiplication_target 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply multiplication_step_frame,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F 4) _ B _ _ _ (proj1 M) E)).
Qed.
Fixpoint first_while (p:prog 64):option(prog 64):=match p with
|While _ _=>Some p
|Seq h t|If _ h t=>match first_while h with Some loop=>Some loop|None=>first_while t end
|Dec _ _ _ t|DecCall _ _ _ _ t=>first_while t
|_=>None end.
Definition multiplication_loop:=match first_while(function_body guestFn_ec_mul2) with Some p=>p|None=>Skip end.
Theorem multiplication_loop_frame {F}:@lower_frame F multiplication_target 95 multiplication_loop.
Proof.
apply point_while_frame;[vm_compute;reflexivity|].
apply(lower_check_sound multiplication_target 95 multiplication_leaf (arithmetic_function 4) (@multiplication_leaf_sound F) (@arithmetic_functions_sound F 4)).
vm_compute;reflexivity.
Qed.
End Qz1012.

Module Qz1013.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz42 Qz55 Qz82 Qz708 Qz18 Qzc8b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc8c.
Import Qzc8d.
Import Qz1012.
Definition point_operation f:=
second_stage_point f || (bool_decide(f=strlit "ec_add_affine") ||
(bool_decide(f=strlit "ec_to_affine") || bool_decide(f=strlit "ec_set_infinity"))).
Theorem point_operation_contract {F} f:point_operation f=true ->@point_call_contract F f.
Proof.
intro H;apply Bool.orb_true_iff in H as [S|H];[apply second_stage_contract,S|].
apply Bool.orb_true_iff in H as [A|H];[apply bool_decide_spec in A;subst;apply addition_contract|].
apply Bool.orb_true_iff in H as [A|I].
- apply bool_decide_spec in A;subst;intros base vs b ls sh L.
assert(D:FLOOKUP guest_table(strlit "ec_to_affine")=Some([(pt,One)],(function_body guestFn_ec_to_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split;[|apply ec_to_affine_frame].
destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- apply bool_decide_spec in I;subst;intros base vs b ls sh L.
assert(D:FLOOKUP guest_table(strlit "ec_set_infinity")=Some([(pt,One)],(function_body guestFn_ec_set_infinity,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split.
+ destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply (point_initialiser_frame _ _ _ _ _ (or_introl eq_refl));eassumption || lia.
Qed.

Definition point_at key (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::_ )=>bool_decide(k=key) && point_operation f
|_=>false end.
Lemma point_at_sound {F} key p:point_at key p=true ->@lower_frame F key 95 p.
Proof.
destruct p;cbn [point_at];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point,point_operation_contract,Ok.
Qed.
Definition point_or_pure key depth p:=point_at key p || arithmetic_body(arithmetic_function depth)p.
Lemma point_or_pure_sound {F} key depth p:point_or_pure key depth p=true ->@lower_frame F key 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply point_at_sound,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F depth) _ B _ _ _ (proj1 M) E)).
Qed.
Theorem decompress_frame {F}:@lower_frame F (strlit "out") 95 (function_body guestFn_secp256k1_decompress_r).
Proof.
apply(lower_check_sound _ 95 (point_or_pure (strlit "out") 7) (arithmetic_function 7)
(@point_or_pure_sound F _ 7) (@arithmetic_functions_sound F 7)).
vm_compute;reflexivity.
Qed.
End Qz1013.

Module Qz1014.
Import alist.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz1af Qz38a.
Import Qzbb4 Qz82 Qz383.
Fixpoint arithmetic_prefix (mark:prog 64->bool) (p:prog 64):bool :=
if mark p then true else match p with
|Seq a b=>arithmetic_body (arithmetic_function 4) a && arithmetic_prefix mark b
|Dec _ _ _ b=>arithmetic_prefix mark b
|DecCall _ _ f _ b=>arithmetic_function 4 f && arithmetic_prefix mark b
|_=>false end.
Lemma arithmetic_prefix_data {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->arithmetic_prefix mark p=true ->code s=guest_table ->
memory_globals u=memory_globals s.
Proof.
induction 1;intros Check C;[reflexivity| | |].
- cbn [arithmetic_prefix] in Check;rewrite H in Check;exact(IHcaller_path Check C).
- cbn [arithmetic_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (A & B).
exact(eq_trans(IHcaller_path B (eq_trans(evaluate_code_invariant _ _ _ _ H0) C))
(arithmetic_body_sound _ (@arithmetic_functions_sound F 4) _ A _ _ _ C H0)).
- cbn [arithmetic_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (A & B).
destruct H0 as (vs & Args & L & Clock);rewrite C in L.
exact(eq_trans(IHcaller_path B (eq_trans(evaluate_code_invariant _ _ _ _ H1) C))
(arithmetic_functions_sound 4 _ A _ _ _ _ L (set_locals ls(dec_clock s)) mid _ C H1)).
Qed.
Definition sender_body:=match descriptor_tail with Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition sender_allocation:=DecCall (strlit "sender") One (strlit "alloc") [Const(n2w 24)] sender_body.
Example sender_path:prefix_target(binding_name "sender")[tx_key] descriptor_tail=Some sender_allocation.
Proof. reflexivity. Qed.
Example chain_id_prefix_read_only:arithmetic_prefix(binding_name "sender")descriptor_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1014.

Module Qz1015.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz42 Qz55 Qz82 Qz708 Qz18 Qzc8b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc8c.
Import Qzc8d.
Import Qz1012.
Import Qz1013 Qze0 Qz81 Qz320 Qz1014.
Fixpoint lower_prefix (mark:prog 64->bool) key depth (p:prog 64):=if mark p then true else
match p with
|Dec k _ _ t=>negb(bool_decide(key=k)) && lower_prefix mark key depth t
|Seq h t=>framed key h && lower_check key (point_or_pure key depth) (arithmetic_function depth) h && lower_prefix mark key depth t
|DecCall k _ f _ t=>negb(bool_decide(key=k)) && arithmetic_function depth f && lower_prefix mark key depth t
|_=>false end.
Theorem lower_prefix_sound {F} mark key depth q (u:state 64 F) p s:
caller_path mark q u p s -> lower_prefix mark key depth p=true ->forall base,
mapped s ->has_word s key base ->w2n base+95<dimword 64 ->
forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
induction 1;intros Check base M K Room cell Low;[reflexivity| | |];
cbn [lower_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (Front & Rest).
- assert(Ne:key<>k) by (intro Eq;assert(Q:bool_decide(key=k)=true) by (apply bool_decide_spec;exact Eq);rewrite Q in Front;discriminate).
assert(Ku:has_word(set_var k v s)key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
exact(IHcaller_path Rest base M Ku Room cell Low).
- apply andb_true_iff in Front as (Fr & Run).
pose proof(lower_check_sound key 95 _ _ (@point_or_pure_sound F key depth) (@arithmetic_functions_sound F depth) _ Run s mid base None M K Room H0 cell Low) as Mem.
assert(Ku:has_word mid key base) by (unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ H0 Logic.I);exact K).
rewrite(IHcaller_path Rest base (mapped_preserved _ _ _ _ H0 M) Ku Room cell Low);exact Mem.
- apply andb_true_iff in Front as (Fresh & Pure).
assert(Ne:key<>k) by (intro Eq;assert(Q:bool_decide(key=k)=true) by (apply bool_decide_spec;exact Eq);rewrite Q in Fresh;discriminate).
destruct H0 as (vs & Args & L & _);rewrite(proj1 M) in L.
pose proof(arithmetic_functions_sound depth _ Pure _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 M) H1) as Data.
assert(Ku:has_word(set_var k v(set_locals(locals s)mid))key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
rewrite(IHcaller_path Rest base (mapped_preserved _ _ _ _ H1 M) Ku Room cell Low);exact(f_equal(fun x=>fst x cell)Data).
Qed.
End Qz1015.

Module Qz1016.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.
Import Qz419 Qz197 Qz38f Qz365 Qzf0 Qz9f Qze3.
Lemma marked_scope_domain {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last /\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w size)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)|]].
unfold has_word,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8 (split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
Lemma marked_scope {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last.
Proof.
intros C Hp Hi Ne Fit Run.
destruct(marked_scope_domain s t key size tail hp ret C Hp Hi Ne Fit Run) as
(u & last & E & Cu & Mark & Buffer & Mem & G & Room & Top & Local & Gt & Mt & _).
exists u,last;repeat first [assumption|split].
Qed.
Lemma release_mark_call {F} (s t:state 64 F) hp:
code s=guest_table ->has_word s(strlit "mark")hp ->evaluate(address_release,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t=memory s.
Proof.
intros C Mark E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
cbn [extra.OPT_MMAP eval local_arg] in Args;rewrite Mark in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,heap_release_entry in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(A:has_word entry(strlit "m")hp) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(release_heap_state entry z hp rv A B) as (G & W);split;[change(globals(set_locals(locals s)z)) with (globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|exact W].
Qed.

Definition signature_finish:=match public_key_hash_tail with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ after))=>after|_=>Skip end.
Theorem public_key_restores_heap {F} (s t:state 64 F) hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(public_key_routine,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros C Hp Hi E;destruct(marked_scope s t (strlit "h") 32 public_key_hash_tail hp ret C Hp Hi ltac:(discriminate) eq_refl E)
as (u & last & Tail & Cu & Mark & _ & _ & _ & _ & _ & _ & G & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & recid & mid & finish & Args & Look & Sign & T1 & ->).
lazymatch type of T1 with evaluate(_,?a)=_=>set(u1:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ T1) as (vs2 & pc2 & ls2 & sh2 & ok & mid2 & fin2 & Args2 & Look2 & Secp & T2 & ->).
lazymatch type of T2 with evaluate(_,?a)=_=>set(u2:=a) in * end.
destruct(returning_sequence address_release signature_finish u2 fin2 ret eq_refl T2) as (v & Release & End).
assert(C1:code u1=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sign) Cu).
assert(C2:code u2=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Secp) C1).
assert(M2:has_word u2(strlit "mark")hp) by (unfold u2,u1,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Mark).
destruct(release_mark_call u2 v hp C2 M2 Release) as (Restored & _).
pose proof(Qz2b5.full_globals_sound (strlit "heap_ptr") _ (@Qz2b5.preserves_key_sound F _ 1) signature_finish eq_refl v fin2 _
(eq_trans(evaluate_code_invariant _ _ _ _ Release) C2) End) as Effect.
rewrite G;exact(eq_trans Effect Restored).
Qed.
End Qz1016.

Module Qz1017.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz42 Qz55 Qz82 Qz708 Qz18 Qzc8b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc8c.
Import Qzc8d.
Import Qz1012.
Import Qz1013 Qze0 Qz81 Qz320 Qz1014.
Import Qz1015 Qz419 Qz1016 Qz41b Qz1c6 Qz38f Qz8f Qzdf Qzf7 Qz389 Qz1c7 Qze3 Qzf0 Qz4f.
Import Qz17d Qz170 Qz74 Qz4a Qz9d.
Definition output_key:=strlit "out".
Definition output_store (p:prog 64):=match p with
|Store addr _=>match fixed_offset output_key addr with Some d=>d<=?31|None=>false end
|_=>false end.
Lemma output_store_sound {F} p:output_store p=true ->@lower_frame F output_key 31 p.
Proof.
destruct p;try discriminate;cbn [output_store].
destruct(fixed_offset output_key e) as [off|] eqn:A;[|discriminate].
intros Le s t base r M Ptr Fit E cell Low;apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(fixed_address _ _ _ _ _ A Ptr) in E.
destruct(eval s e0);[|injection E as <- <-;reflexivity].
cbn [ValWord] in E;rewrite(proj2 M) in E;destruct(mem_stores _ _ _ _) as [m|] eqn:W;[|injection E as <- <-;reflexivity].
injection E as <- <-;assert(B:w2n base<=w2n(base+n2w off)%w) by (rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W cell Low).
Qed.
Definition swap_or_store p:=output_store p || arithmetic_body(arithmetic_function 2)p.
Lemma swap_or_store_sound {F} p:swap_or_store p=true ->@lower_frame F output_key 31 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply output_store_sound,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F 2) _ B _ _ _ (proj1 M) E)).
Qed.
Definition be32_emitter:=function_body guestFn_u256_to_be32.
Definition fast_output:=match be32_emitter with Seq p _=>p|_=>Skip end.
Definition slow_output:=match be32_emitter with Seq _ p=>p|_=>Skip end.
Lemma fast_output_frame {F}:@lower_frame F output_key 31 fast_output.
Proof.
apply(lower_check_sound _ 31 swap_or_store (arithmetic_function 2) (@swap_or_store_sound F) (@arithmetic_functions_sound F 2)).
vm_compute;reflexivity.
Qed.
Lemma output_limb {F} (s t:state 64 F) base off value tail ret:
off<=24 ->code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(Seq(Call(Some(None,None))(strlit "st_be64")[local_offset_expr output_key off;value])tail,s)=(Some(panSem.Return ret),t) ->
exists u,code u=guest_table /\has_word u output_key base /\ writes_in s u (w2n base) 32 /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Bound C P Fit E.
assert(D:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One))) by (vm_compute;reflexivity).
pose proof(local_offset_value s output_key off base P) as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off) by (apply frame_slot_offset;lia).
destruct(call_store_range _ _ _ _ _ _ _ _ _ _ _ D C Ptr ltac:(intros st z rv Cst Arg H;apply(st_be64_writes st z (base+n2w off)%w rv (w2n base) 32);assumption || (rewrite Loc;lia)) E)
as (u & L & Cu & W & Run).
exists u;split;[exact Cu|split;[unfold has_word;rewrite L;exact P|auto]].
Qed.
Lemma slow_output_frame {F} (s t:state 64 F) base ret:
code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(slow_output,s)=(Some(panSem.Return ret),t) ->writes_in s t (w2n base)32.
Proof.
intros C P Fit E.
Ltac limb off := match goal with H:evaluate(_,?st)=_ , Code:code ?st=guest_table, K:has_word ?st output_key ?base |- _ =>
let u:=fresh "u" in let Cu:=fresh "Code" in let Pu:=fresh "Ptr" in let W:=fresh "Write" in let T:=fresh "Tail" in
destruct(output_limb st _ base off _ _ _ ltac:(lia) Code K ltac:(assumption) H) as (u & Cu & Pu & W & T);clear H;eapply writes_in_trans;[exact W|] end.
limb 0;limb 8;limb 16;limb 24;eapply return_writes_in;eassumption.
Qed.
Theorem emitted_word_frame {F} (s t:state 64 F) base ret:
mapped s ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(be32_emitter,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros M Ptr Fit E cell Low;change(evaluate(Seq fast_output slow_output,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(fast_output,s)) as [o u] eqn:H.
pose proof(fast_output_frame s u base o M Ptr ltac:(lia) H cell ltac:(lia)) as Fast.
destruct o;[injection E as _ <-;exact Fast|].
assert(Pu:has_word u output_key base) by (unfold has_word;rewrite(framed_sound output_key fast_output eq_refl _ _ _ H Logic.I);exact Ptr).
destruct(slow_output_frame _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ H)(proj1 M)) Pu Fit E) as (_ & Rest).
rewrite(Rest cell (or_introl Low));exact Fast.
Qed.
End Qz1017.

Module Qz1018.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze6f.
Import Qz4f5 Qzfc7 Qz4c4 Qz190 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfcc Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbc Qzfa1.
Import Qzfcf SiteEm Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qzfbb Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz100e Qz1017 Qzc3 Qz8c Qz50 Qz51 Qz150 Qz14b Qz54 Qzc8b Qz67 Qz40 Qzc14 Qz1d2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Footprint of u256_to_be32(a,out): its run writes only within [out,out+32), on both the aligned
   path (four word stores after bswap64) and the unaligned one (four st_be64 calls). *)
Lemma assign_bswap {F} k args q(s t:state 64 F) v:code s=guest_table ->
evaluate(Seq(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args)q,s)=(Some(panSem.Return v),t) ->
exists u x,memory u=memory s /\globals u=globals s /\code u=guest_table /\FLOOKUP(locals u)k=Some(ValWord x) /\
(forall j,j<>k ->FLOOKUP(locals u)j=FLOOKUP(locals s)j) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args,s))as[[r|]u]eqn:Cl in E.
- exfalso;injection E as -> ->.
rewrite evaluate_eqn in Cl;cbn[evaluate_body]in Cl.
destruct(extra.OPT_MMAP _ _);[|discriminate Cl];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate Cl].
destruct(clock s=?0);[discriminate Cl|];rewrite fix_clock_evaluate in Cl.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate Cl.
destruct(negb _);[discriminate Cl|];destruct(is_valid_value _ _ _ _);discriminate Cl.
- destruct(assignment_call _ _ _ _ _ Cl)as(vs & pc & ls & sh & val & z & A & L & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bswap64_word _ _ _ Run)as(x & ->).
pose proof(bswap64_frame(set_locals ls(dec_clock s))_ _ C Run)as Frame.
exists(set_var k(ValWord x)(set_locals(locals s)z)),x.
split;[cbn[memory set_var set_locals];exact(f_equal(@memory 64 F)Frame)|].
split;[cbn[globals set_var set_locals];exact(f_equal(@globals 64 F)Frame)|].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C|].
split;[apply bind_same|].
split;[intros j N;rewrite set_var_key by(intro E0;exact(N(eq_sym E0)));reflexivity|exact E].
Qed.
Lemma limb_store {F}(s t:state 64 F) w q base off x ret:off<=24 ->w2n base+32<=dimword 64 ->
has_word s output_key base ->has_word s w x ->
evaluate(Seq(panLang.Store(local_offset_expr output_key off)(Var Local w))q,s)=(Some(panSem.Return ret),t) ->
exists u,writes_in s u(w2n base)32 /\locals u=locals s /\code u=code s /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Bd Fit P W E.
destruct(return_after_store _ _ _ _ _ _ E)as(u & Write & Tail).
pose proof(local_offset_value s output_key off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;lia).
destruct(stored_word s u _ _ _ x Ptr(W:eval s(Var Local w)=Some(ValWord x))Write)as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Write)as(Lu & Gu).
exists u;split;[|split;[exact Lu|split;[exact(evaluate_code_invariant _ _ _ _ Write)|exact Tail]]].
split;[exact Gu|intros a A;apply Other;intro Eq;subst a;rewrite Loc in A;lia].
Qed.
Lemma deccall_no_fall {F} k sh f args tl(s t:state 64 F):Qz1d2.ends_in_return tl=true ->evaluate(DecCall k sh f args tl,s)<>(None,t).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
destruct(evaluate(tl,_))as[[o|]z']eqn:T;[discriminate E|exact(no_fallthrough tl Q _ _ T)].
Qed.
Definition aligned_part:prog 64:=match fast_output with If _ p _=>p |_=>panLang.Skip end.
Lemma wi_same {F}(s u:state 64 F) b n:memory u=memory s ->globals u=globals s ->writes_in s u b n.
Proof. intros M G;split;[exact G|intros a _;rewrite M;reflexivity]. Qed.
Lemma aligned_writes {F}(s t:state 64 F) base ret:code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(aligned_part,s)=(Some(panSem.Return ret),t) ->writes_in s t(w2n base)32.
Proof.
intros C P Fit E;cbv[aligned_part fast_output be32_emitter function_body guestFn_u256_to_be32 body]in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & rv & z & u0 & _ & L & Call & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bswap64_word _ _ _ Call)as(x & ->).
pose proof(bswap64_frame(set_locals ls(dec_clock s))_ _ C Call)as Frame.
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in Run end.
assert(P0:has_word st0 output_key base)by(unfold st0;apply bind_other;[discriminate|exact P]).
assert(W0:has_word st0(strlit "w")x)by apply bind_same.
assert(C0:code st0=guest_table)by(unfold st0;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(Ws:writes_in s st0(w2n base)32)by(apply wi_same;[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@globals 64 F)Frame)]).
clearbody st0.
destruct(limb_store st0 _ _ _ base 0 x ret ltac:(lia)Fit P0 W0 Run)as(u1 & W1 & L1 & C1 & R1).
rewrite C0 in C1.
destruct(assign_bswap _ _ _ u1 _ _ C1 R1)as(u2 & x2 & M2 & G2 & C2 & H2 & K2 & R2).
assert(P2:has_word u2 output_key base)by(unfold has_word;rewrite K2 by discriminate;unfold has_word in P0;rewrite L1;exact P0).
destruct(limb_store u2 _ _ _ base 8 x2 ret ltac:(lia)Fit P2 H2 R2)as(u3 & W3 & L3 & C3 & R3).
rewrite C2 in C3.
destruct(assign_bswap _ _ _ u3 _ _ C3 R3)as(u4 & x4 & M4 & G4 & C4 & H4 & K4 & R4).
assert(P4:has_word u4 output_key base)by(unfold has_word;rewrite K4 by discriminate;rewrite L3;exact P2).
destruct(limb_store u4 _ _ _ base 16 x4 ret ltac:(lia)Fit P4 H4 R4)as(u5 & W5 & L5 & C5 & R5).
rewrite C4 in C5.
destruct(assign_bswap _ _ _ u5 _ _ C5 R5)as(u6 & x6 & M6 & G6 & C6 & H6 & K6 & R6).
assert(P6:has_word u6 output_key base)by(unfold has_word;rewrite K6 by discriminate;rewrite L5;exact P4).
destruct(limb_store u6 _ _ _ base 24 x6 ret ltac:(lia)Fit P6 H6 R6)as(u7 & W7 & L7 & C7 & R7).
pose proof(return_writes_in _ _ _ _(w2n base)32 R7)as W8.
assert(Wt:writes_in s u0(w2n base)32).
{ eapply writes_in_trans;[exact Ws|eapply writes_in_trans;[exact W1|eapply writes_in_trans;[exact(wi_same _ _ _ _ M2 G2)|
eapply writes_in_trans;[exact W3|eapply writes_in_trans;[exact(wi_same _ _ _ _ M4 G4)|eapply writes_in_trans;[exact W5|
eapply writes_in_trans;[exact(wi_same _ _ _ _ M6 G6)|eapply writes_in_trans;[exact W7|exact W8]]]]]]]]. }
destruct Wt as(Gt & Mt);split;[unfold leave_local;cbn[globals set_locals];exact Gt|intros a A;unfold leave_local;cbn[memory set_locals];exact(Mt a A)].
Qed.
Theorem u256_writes {F}(s t:state 64 F) base ret:code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(be32_emitter,s)=(Some(panSem.Return ret),t) ->writes_in s t(w2n base)32.
Proof.
intros C P Fit E;change(evaluate(Seq fast_output slow_output,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(fast_output,s))as[o u]eqn:H.
pose proof H as H0;cbv[fast_output be32_emitter function_body guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;
try(injection H0 as <- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(aligned_part,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(aligned_writes s t base ret C P Fit H0)|].
exfalso;cbv[aligned_part fast_output be32_emitter function_body guestFn_u256_to_be32 body]in H0;refine(deccall_no_fall _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as <- <-.
exact(slow_output_frame s t base ret C P Fit E).
Qed.
(* Callee footprint: u256_to_be32 keeps every protected frame cell outside [out,out+32). *)


(* to_address_masked writes only [ev+240,ev+260), above every protected cell. *)
End Qz1018.

Module Qz1019.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz100d Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* No syntactic call to f anywhere in a program (handlers included). *)
Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with
|Dec _ _ _ b|While _ b=>nocall f b
|Seq a b|If _ a b=>nocall f a && nocall f b
|DecCall _ _ g _ b=>negb(bool_decide(g=f)) && nocall f b
|panLang.Call k g _=>negb(bool_decide(g=f)) && match k with Some(_,Some(_,(_,h)))=>nocall f h |_=>true end
|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F) q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F) q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~calls_here q f args.
Proof.
destruct q;cbn[nocall calls_here];intros N H;try exact H;destruct H as[-> _];apply andb_true_iff in N as[N _];
rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F) q u:lreach(Dec x sh e p)s q u ->
(q=Dec x sh e p /\u=s) \/exists v,eval s e=Some v /\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
(* A global key along the prefix: callees that preserve it, and the local continuation state. *)
Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F) k v:code s=guest_table ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->
FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key /\code(set_var k v(set_locals(locals s)z))=guest_table.
Proof.
intros C(vs & _ & L & _)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(preserves_key_sound key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma st_gkeep {F} key d c(s w:state 64 F) r:code s=guest_table ->
evaluate(c,s)=(r,w) ->call_global_check key(preserves_key key d)c=true ->FLOOKUP(globals w)key=FLOOKUP(globals s)key /\code w=guest_table.
Proof.
intros C E P;split;[exact(full_globals_sound key _(preserves_key_sound key d)c P s w r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma key_local {F}(w:state 64 F) v va o kv:FLOOKUP(globals w)(strlit "evm_key_buf")=Some v ->
extra.OPT_MMAP(eval(set_var(strlit "key")v w))[Var Local kv;Var Local(strlit "key")]=Some[va;ValWord o] ->
FLOOKUP(globals w)(strlit "evm_key_buf")=Some(ValWord o).
Proof.
intros G A;cbn[extra.OPT_MMAP]in A.
destruct(eval _(Var Local kv));[|discriminate A].
assert(Lk:eval(set_var(strlit "key")v w)(Var Local(strlit "key"))=Some v).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. }
rewrite Lk in A;injection A as _ ->;exact G.
Qed.


Ltac kb_tail R Here:=apply(nocall_reach(strlit "u256_to_be32"))in R;[exact(False_ind _(nocall_site _ _ _ R Here))|vm_compute;reflexivity].
Ltac kb_dc R Here G C:=
let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & v & z & En & E & _ & R')];[notsite Here|];
let P:=fresh "P" in lazymatch type of R' with lreach _(set_var ?k _ _)_ _=>pose proof(dc_gkeep(strlit "evm_key_buf")8 _ _ _ _ _ _ _ _ k v C En E)as P end;
specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];
rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_call R Here G C:=
let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in
destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Rl|(w & E & R')]];[notsite Here|apply lreach_plain in Rl;rewrite Rl in Here;notsite Here|];
let P:=fresh "P" in pose proof(st_gkeep(strlit "evm_key_buf")8 _ _ _ _ C E)as P;
specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];
rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_finish R Here G:=
let v:=fresh "v" in let Ev:=fresh "Ev" in let R2:=fresh "R" in let Rl:=fresh "Rl" in let w:=fresh "w" in
destruct(lreach_dec _ _ _ _ _ _ _ R)as[(-> & _)|(v & Ev & R2)];[notsite Here|];
destruct(lreach_seq _ _ _ _ _ R2)as[(-> & _)|[Rl|(w & _ & R3)]];[notsite Here| |kb_tail R3 Here];
apply lreach_plain2 in Rl;destruct Rl as(-> & ->);cbn[calls_here]in Here;destruct Here as[_ <-];
cbn[eval]in Ev;intros va o A;pose proof(key_local _ _ va o _ Ev A)as K;rewrite G in K;injection K as ->;reflexivity.
(* At each storage handler's u256_to_be32 site the destination is the entry value of global evm_key_buf. *)
Definition key_handlers:=[guestFn_op_sload;guestFn_op_sstore;guestFn_op_tload;guestFn_op_tstore].
Theorem key_window {F} fn(e u:state 64 F) q args kb:List.In fn key_handlers ->code e=guest_table ->
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->
lreach(function_body fn)e q u ->calls_here q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof.
intros In C G R Here;unfold key_handlers in In;cbn[List.In]in In;unfold function_body in R.
destruct In as[<-|[<-|[<-|[<-|[]]]]];cbn[guestFn_op_sload guestFn_op_sstore guestFn_op_tload guestFn_op_tstore body]in R.
- kb_dc R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_finish R Here G.
- kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
Qed.
(* Caller contract at the four storage handlers: with the explicit premise that the static key buffer's
   32-byte span ends at or below rec, the u256_to_be32 run keeps every protected frame cell. *)
End Qz1019.

Module Qz101a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz100d Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Constant-size alloc tracker: env pairs (x,c) such that local x holds a block with x+c <= scratchStart. *)
Definition cb_ok {F}(env:list(varname*N))(s:state 64 F):=forall x c,In(x,c)env ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\w2n p+c<=scratchStart.
Definition ck(pr:varname->bool)(env:list(varname*N)):=filter(fun e=>pr(fst e))env.
Definition cmem(x:varname)(m:N)(env:list(varname*N)):bool:=existsb(fun e=>bool_decide(fst e=x)&&N.leb m(snd e))env.
Definition cb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "u256_to_be32") then match args with [_;Var Local x]=>cmem x 32 env |_=>false end else true.
Definition cbdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*N)):=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [Const w]=>(y,w2n w)::e' |_=>e' end else e'.
Fixpoint cb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>cb env a && cb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>cb env a && cb env b
| While _ b=>cb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>cb(ck(neqv y)env)b
| DecCall y _ f args b=>cb_site env f args && cb(cbdc y f args env)b
| panLang.Call o f args=>cb_site env f args && match o with Some(_,Some(_,(key,h)))=>cb(ck(neqv key)env)h |_=>true end
| _=>true end.
Lemma ck_sub pr env x c:In(x,c)(ck pr env) ->In(x,c)env /\pr x=true.
Proof. unfold ck;intro H;apply filter_In in H as(I & P);cbn in P;tauto. Qed.
Lemma ck_idem pr env:ck pr(ck pr env)=ck pr env.
Proof. unfold ck;induction env as[|e0 env IH];cbn;[reflexivity|];destruct(pr(fst e0))eqn:H;cbn;[rewrite H,IH|];reflexivity||exact IH. Qed.
Lemma cb_ok_keep {F}(s u:state 64 F) env pr:cb_ok env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->cb_ok(ck pr env)u.
Proof. intros O K x c I;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px);exact(O x c I'). Qed.
Section CTracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.




(* At a tracked u256_to_be32 site the 32-byte destination lies in a constant-size alloc block. *)


End CTracker.


(* Caller contract at tracked roots (op_create2's salt, emit_transfer_log's data): the u256_to_be32 run
   into a constant alloc block keeps every protected frame cell. *)
End Qz101a.

Module Qz101b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz81 Qz3 Qz5 Qz4f Qz67 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem alloc_dest_region {F}(x z:state 64 F) args b ls rt(nv:word 64) v (floor:N):code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\floor<=w2n p /\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Low & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|split;[exact Low|]].
change(w2n heap_limit)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.
End Qz101b.

Module Qz101c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz100d Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma call_no_cont {F} g args(s w:state 64 F):evaluate(panLang.Call(Some(None,None))g args,s)<>(Some Continue,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;destruct(negb _);discriminate E.
Qed.
Lemma incr_body {F} t sh f g args(s u:state 64 F) r iv:t<>strlit "i" ->keeps_local(strlit "i")(panLang.Call(Some(None,None))g args)=true ->
FLOOKUP(locals s)(strlit "i")=Some(ValWord iv) ->
evaluate(DecCall t sh f [] (Seq(panLang.Call(Some(None,None))g args)(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),s)=(r,u) ->
(r=None \/r=Some Continue) ->FLOOKUP(locals u)(strlit "i")=Some(ValWord(iv+n2w 1)%w).
Proof.
intros Nt Kc Li E R.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;destruct R as[R|R];discriminate R].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;destruct R as[R|R];discriminate R].
destruct(clock s=?0);[injection E as <- _;destruct R as[R|R];discriminate R|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try(injection E as <- _;destruct R as[R|R];discriminate R).
all:try(destruct(negb _);injection E as <- _;destruct R as[R|R];discriminate R).
destruct(_ && _)%bool;[|injection E as <- _;destruct R as[R|R];discriminate R].
lazymatch type of E with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[o z']eqn:T end;injection E as <- <-.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite ?fix_clock_evaluate in T.
lazymatch type of T with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[[res2|]w]eqn:Tc end.
{ injection T as <- _;destruct R as[R|R];[discriminate R|injection R as ->;exfalso;exact(call_no_cont _ _ _ _ Tc)]. }
pose proof(keeps_local_sound(strlit "i")(_,_)Kc None w Tc(or_introl eq_refl))as Lw;cbn[snd]in Lw.
rewrite set_var_key in Lw by(intro Q;exact(Nt Q));cbn[locals set_locals]in Lw;rewrite Li in Lw.
rewrite evaluate_eqn in T;cbn[evaluate_body eval extra.OPT_MMAP]in T;rewrite Lw in T.
cbn in T;destruct(is_valid_value _ _ _ _)in T;[injection T as <- Hz|injection T as <- _;destruct R as[R|R];discriminate R].
assert(Lz:FLOOKUP(locals z')(strlit "i")=Some(ValWord(iv+n2w 1)%w)).
{ rewrite<-Hz;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[|contradiction N0;reflexivity].
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(FLOOKUP(locals s)t);cbn[set_locals locals];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Q|_];[exfalso;exact(Nt Q)|exact Lz]).
Qed.
(* Walk steps that keep the root-relative reach. *)
Lemma rl_first {F} root(e:state 64 F) p s q u:lreach root e p s ->lreach p s q u ->
(q=p /\u=s) \/exists r w,lchild p s r w /\lreach root e r w /\lreach r w q u.
Proof.
intros Rt R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
exists r,w;split;[exact L|split;[exact(lrs _ _ _ _ _ _ Rt L)|exact R']].
Qed.
Lemma rl_deccall {F} root(e:state 64 F) k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl /\u=s) \/exists body ls rt val z,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Lemma rl_seq {F} root(e:state 64 F) a b s q u:lreach root e(Seq a b)s ->lreach(Seq a b)s q u ->
(q=Seq a b /\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach root e b w /\lreach b w q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;[assumption|split;assumption]].
Qed.
Lemma rl_dec {F} root(e:state 64 F) x sh ex p s q u:lreach root e(Dec x sh ex p)s ->lreach(Dec x sh ex p)s q u ->
(q=Dec x sh ex p /\u=s) \/exists v,eval s ex=Some v /\lreach root e p(set_var x v s) /\lreach p(set_var x v s)q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;exists val;split;[assumption|split;assumption].
Qed.
(* A loop invariant along the intra-procedural reach of a While. *)
Lemma lreach_while {F} g p(s:state 64 F)(Inv:state 64 F->Prop) q u:Inv s ->
(forall x y r w,Inv x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y) ->
lreach(While g p)s q u ->(q=While g p /\Inv u) \/exists x w,Inv x /\eval x g=Some(ValWord w) /\w<>n2w 0 /\lreach p(dec_clock x)q u.
Proof.
intros I0 Step R;induction R as[|p0 s0 q u R IH L];[left;split;[reflexivity|exact I0]|].
destruct IH as[(-> & I1)|(x & w & Ix & G & Nz & Rp)].
- inversion L;subst;[right;exists s0,w;split;[exact I1|split;[assumption|split;[assumption|apply lr0]]]|left;split;[reflexivity|eapply Step;eassumption]].
- right;exists x,w;split;[exact Ix|split;[exact G|split;[exact Nz|exact(lrs _ _ _ _ _ _ Rp L)]]].
Qed.
Lemma wmul32(a:word 64):w2n a<=4 ->w2n(a*n2w 32)%w=w2n a*32.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma mul_eval {F}(s:state 64 F) k(iv:word 64):FLOOKUP(locals s)k=Some(ValWord iv) ->
eval s(Panop Mul[Var Local k;Const(n2w 32)])=Some(ValWord(iv*n2w 32)%w).
Proof.
intro L;cbn[eval extra.OPT_MMAP];rewrite L.
reflexivity.
Qed.
Lemma size_eval {F}(s:state 64 F)(nt:word 64):FLOOKUP(locals s)(strlit "ntopics")=Some(ValWord nt) ->
extra.OPT_MMAP(eval s)[Op asm.Add[Panop Mul[Var Local(strlit "ntopics");Const(n2w 32)];Const(n2w 8)]]=Some[ValWord(nt*n2w 32+n2w 8)%w].
Proof.
intro L;cbn[extra.OPT_MMAP eval];rewrite L;cbn.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma less_self {F}(s:state 64 F) a b(w x:word 64):FLOOKUP(locals s)a=Some(ValWord w) ->FLOOKUP(locals s)b=Some(ValWord x) ->
eval s(Cmp asm.Less(Var Local a)(Var Local b))=Some(ValWord(if asm.word_cmp asm.Less w x then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma guard_lt {F}(x:state 64 F)(iv nt w:word 64):FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) ->
FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) ->
eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->w2n iv<=w2n nt ->w2n iv<w2n nt.
Proof.
intros Li Ln G Nz Le;rewrite(less_self x _ _ iv nt Li Ln)in G;injection G as G.
assert(Ne:w2n iv<>w2n nt).
{ intro Q;apply w2n_11 in Q;subst iv;cbn[asm.word_cmp]in G.
destruct(word_lt nt nt)eqn:Q;[exact(WORD_LESS_REFL nt Q)|exact(Nz(eq_sym G))]. }
lia.
Qed.
Ltac lg_dc R Rt Here Ln:=
let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(rl_deccall _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> & _)|(b & ls & rt & v & z & En & E & Rt' & R')];[notsite Here|];
lazymatch type of R' with lreach _ ?s1 _ _=>assert(Ln':FLOOKUP(locals s1)(strlit "ntopics")=FLOOKUP(locals s1)(strlit "ntopics"))by reflexivity end;
rewrite cont_key in Ln' at 2 by discriminate;rewrite Ln in Ln';clear R Rt Ln En E;rename R' into R,Rt' into Rt,Ln' into Ln.
Ltac lg_seq R Rt Here Ln:=
let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(rl_seq _ _ _ _ _ _ _ Rt R)as[(-> & _)|[Rl|(w & E & Rt' & R')]];[notsite Here|kb_tail Rl Here|];
lazymatch type of E with evaluate(?a,?s0)=_=>
pose proof(keeps_local_sound(strlit "ntopics")(a,s0)ltac:(vm_compute;reflexivity)None w E(or_introl eq_refl))as Ln' end;
cbn[snd]in Ln';rewrite Ln in Ln';clear R Rt Ln E;rename R' into R,Rt' into Rt,Ln' into Ln.
(* op_log's u256_to_be32 site: topics+i*32 with i<ntopics, inside the alloc(ntopics*32+8) block. *)
Import Qz101b.
Theorem log_topic_region {F}(e u:state 64 F) q args nt (floor:N):code e=guest_table ->
FLOOKUP(locals e)(strlit "ntopics")=Some(ValWord nt) ->w2n nt<=4 ->
(forall y sh args tl(s:state 64 F),lreach(function_body guestFn_op_log)e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->
lreach(function_body guestFn_op_log)e q u ->calls_here q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->floor<=w2n o /\w2n o+32<=scratchStart.
Proof.
intros C Ln Nt HA R Here.
pose proof(lr0(function_body guestFn_op_log)e)as Rt.
unfold function_body in R,Rt,HA;cbn[guestFn_op_log body]in R,Rt,HA.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_seq R Rt Here Ln.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln.
lg_seq R Rt Here Ln;lg_seq R Rt Here Ln.
(* topics := alloc(ntopics*32+8) *)
pose proof(lreach_code _ _ _ _ C Rt)as Cs;pose proof(HA _ _ _ _ _ Rt)as Heap.
destruct(rl_deccall _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> & _)|(ba & lsa & rta & va0 & za & Ena & Ea & Rt2 & R2)];[notsite Here|].
destruct(alloc_dest_region _ za _ ba lsa rta(nt*n2w 32+n2w 8)%w va0 floor Cs Ena(size_eval _ nt Ln)Heap Ea)as(tp & -> & Low & Bd).
rewrite wadd in Bd by(rewrite wmul32 by exact Nt;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 in Bd by exact Nt;change(w2n(n2w 8:word 64))with 8 in Bd.
set(s2:=set_var(strlit "topics")_ _)in Rt2,R2.
assert(Lt2:FLOOKUP(locals s2)(strlit "topics")=Some(ValWord tp))by exact(cont_here _ _ _ _).
assert(Ln2:FLOOKUP(locals s2)(strlit "ntopics")=Some(ValWord nt))by(unfold s2;rewrite cont_key by discriminate;exact Ln).
clearbody s2;clear R Rt Heap Ena Ea.
(* i := 0 *)
destruct(rl_dec _ _ _ _ _ _ _ _ _ Rt2 R2)as[(-> & _)|(vz & Ev0 & Rt3 & R3)];[notsite Here|].
cbn[eval]in Ev0;injection Ev0 as <-.
destruct(rl_seq _ _ _ _ _ _ _ Rt3 R3)as[(-> & _)|[Rw|(w4 & _ & _ & R4)]];[notsite Here| |kb_tail R4 Here].
clear Rt2 R2 Rt3 R3.
set(Inv:=fun x:state 64 F=>FLOOKUP(locals x)(strlit "topics")=Some(ValWord tp) /\FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) /\
exists iv,FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) /\w2n iv<=w2n nt).
assert(I0:Inv(set_var(strlit "i")(ValWord(n2w 0))s2)).
{ split;[rewrite set_var_key by discriminate;exact Lt2|split;[rewrite set_var_key by discriminate;exact Ln2|]].
exists(n2w 0);split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
change(w2n(n2w 0:word 64))with 0;lia. }
assert(Step:forall x y r w,Inv x ->eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->
evaluate(DecCall(strlit "t")(Comb[One;One;One;One])(strlit "stack_pop")[]
(Seq(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "t");Op asm.Add[Var Local(strlit "topics");Panop Mul[Var Local(strlit "i");Const(n2w 32)]]])
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y).
{ intros xq yq rq wq(Lt & Ln' & iv & Li & Le)G Nz _ Ev Rr.
pose proof(guard_lt xq iv nt wq Li Ln' G Nz Le)as Lt'.
assert(NE:normal_end rq)by(destruct Rr as[-> | ->];[left|right;right];reflexivity).
lazymatch type of Ev with evaluate(?pb,_)=_=>
split;[rewrite(keeps_local_sound(strlit "topics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Lt|];
split;[rewrite(keeps_local_sound(strlit "ntopics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Ln'|] end.
exists(iv+n2w 1)%w;split.
- refine(incr_body _ _ _ _ _(dec_clock xq)yq rq iv _ _ Li Ev Rr);[discriminate|vm_compute;reflexivity].
- rewrite wadd by(change(w2n(n2w 1:word 64))with 1;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1:word 64))with 1;lia. }
destruct(lreach_while _ _ _ Inv _ _ I0 Step Rw)as[(-> & _)|(xq & wq & (Lt & Ln' & iv & Li & Le) & G & Nz & Rp)];[notsite Here|].
pose proof(guard_lt xq iv nt wq Li Ln' G Nz Le)as Lt'.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rp)as[(-> & _)|(bq & lsq & rtq & vq & zq & Enq & Eq & _ & R1)];[notsite Here|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Rl|(wq2 & _ & Rq2)]];[notsite Here| |apply lreach_leaf in Rq2;[rewrite Rq2 in Here;notsite Here|intros rl0 wl0 Ll0;inversion Ll0]].
apply lreach_plain2 in Rl;destruct Rl as(-> & ->);cbn[calls_here]in Here;destruct Here as[_ <-].
intros va o A.
set(s1:=set_var _ _ _)in A.
assert(Lt1:FLOOKUP(locals s1)(strlit "topics")=Some(ValWord tp))by(unfold s1;rewrite cont_key by discriminate;exact Lt).
assert(Li1:FLOOKUP(locals s1)(strlit "i")=Some(ValWord iv))by(unfold s1;rewrite cont_key by discriminate;exact Li).
cbn[extra.OPT_MMAP]in A;destruct(eval s1(Var Local(strlit "t")));[|discriminate A].
destruct(eval s1(Op asm.Add _))as[ov|]eqn:Ao;[|discriminate A];injection A as _ ->.
destruct(add_inputs _ _ _ _ Ao)as(a1 & b1' & A1 & B1 & Ed);injection Ed as ->.
cbn[eval]in A1;rewrite Lt1 in A1;injection A1 as <-.
rewrite(mul_eval s1 _ iv Li1)in B1;injection B1 as <-.
change scratchStart with 2952790016 in *.
rewrite wadd by(rewrite wmul32 by lia;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 by lia;lia.
Qed.


(* Caller contract at op_log: each loop iteration's u256_to_be32 run into the topics block keeps every protected frame cell. *)
End Qz101c.

Module Qz101d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz100d Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A global preserved along the intra-procedural reach of a checked root. *)
Lemma lchild_gkeep {F} key d p(s:state 64 F) q u:code s=guest_table ->call_global_check key(preserves_key key d)p=true ->lchild p s q u ->
call_global_check key(preserves_key key d)q=true /\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C A L;destruct L;cbn[call_global_check]in A;repeat rewrite andb_true_iff in A.
- split;[exact A|reflexivity].
- split;[tauto|reflexivity].
- split;[tauto|exact(full_globals_sound key _(preserves_key_sound key d)p(proj1 A)s u None C H)].
- split;[destruct(negb _);tauto|reflexivity].
- split;[exact A|reflexivity].
- split;[cbn[call_global_check];exact A|exact(full_globals_sound key _(preserves_key_sound key d)p A(dec_clock s)u r C H2)].
- destruct dst as[[[|] nm]|];cbn[call_global_check]in A;try discriminate A;apply andb_true_iff in A as[Pf Ah];
(split;[exact Ah|]);destruct H as(vs & _ & Lk & _);rewrite C in Lk;cbn[globals set_var set_locals];
exact(preserves_key_sound key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
- destruct A as[Pf Aq];split;[exact Aq|];destruct H as(vs & _ & Lk & _);rewrite C in Lk;cbn[globals set_var set_locals].
exact(preserves_key_sound key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma lreach_gkeep {F} key d root(e:state 64 F) q u:code e=guest_table ->call_global_check key(preserves_key key d)root=true ->
lreach root e q u ->FLOOKUP(globals u)key=FLOOKUP(globals e)key.
Proof.
intros C A R;enough(H:call_global_check key(preserves_key key d)q=true /\FLOOKUP(globals u)key=FLOOKUP(globals e)key)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(lchild_gkeep key d p s q u(lreach_code _ _ _ _ C R)Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
(* Constant-size alloc tracker for a target call's out argument at position pos (size >= 32). *)
Section PTracker.
Variable tgt:funname.
Variable pos:nat.
Definition pb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args pos with Some(Var Local x)=>cmem x 32 env |_=>false end else true.
Fixpoint pb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>pb env a && pb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>pb env a && pb env b
| While _ b=>pb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>pb(ck(neqv y)env)b
| DecCall y _ f args b=>pb_site env f args && pb(cbdc y f args env)b
| panLang.Call o f args=>pb_site env f args && match o with Some(_,Some(_,(key,h)))=>pb(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma ptracker_step env p(s:state 64 F) q u:lreach b e p s ->pb env p=true ->cb_ok env s ->lchild p s q u ->
exists env',pb env' q=true /\cb_ok env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[pb]in A;repeat rewrite andb_true_iff in A.
- exists(ck(neqv x)env);split;[exact A|apply(cb_ok_keep s _ env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[tauto|apply(cb_ok_keep s u env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[exact A|apply(cb_ok_keep s _ env _ O);intros k K;reflexivity].
- exists(ck(fun k=>keeps_local k p)env);split;[cbn[pb];rewrite ck_idem;exact A|].
apply(cb_ok_keep s u env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(ck(neqv key)env);split;[exact A|apply(cb_ok_keep s _ env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- destruct A as(_ & A);exists(cbdc key f args env);split;[exact A|].
assert(Keep:cb_ok(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(cb_ok_keep s _ env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct a0;try exact Keep.
assert(Ar':extra.OPT_MMAP(eval s)[Const w]=Some[ValWord w])by reflexivity.
destruct(alloc_dest s u _ body ls rt w val Cs H Ar'(HA key sh _ q s At)H0)as(pp & -> & Bd).
intros x0 c0[Eq|I].
+ injection Eq as <- <-;exists pp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Bd].
+ exact(Keep x0 c0 I).
Qed.
Theorem ptracker_sound env q(u:state 64 F):pb env b=true ->cb_ok env e ->lreach b e q u ->exists env',pb env' q=true /\cb_ok env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(ptracker_step env' p s q u R A' O' L).
Qed.
Corollary ptracker_site q(u:state 64 F) args:pb [] b=true ->lreach b e q u ->calls_here q tgt args ->
forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs pos=Some(ValWord o) ->w2n o+32<=scratchStart.
Proof.
intros A R Here vs o Ev Nv;destruct(ptracker_sound [] q u A(fun x c I=>match I with end)R)as(env & Aq & O).
assert(S:pb_site env tgt args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[pb]in Aq;apply andb_true_iff in Aq;tauto. }
unfold pb_site in S;rewrite(proj2(bool_decide_spec _)eq_refl)in S.
destruct(nth_error args pos)as[ex|]eqn:Na;[|discriminate S];destruct ex;try discriminate S;destruct v;try discriminate S.
unfold cmem in S;apply existsb_exists in S as([x' c'] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x'.
destruct(O _ _ I)as(p & Lx & Bd).
assert(Ex:forall xs ys,extra.OPT_MMAP(eval u)xs=Some ys ->forall k ex y,nth_error xs k=Some ex ->nth_error ys k=Some y ->eval u ex=Some y).
{ induction xs as[|x0 xs IH];intros ys M k ex y N1 N2;[destruct k;discriminate N1|].
cbn[extra.OPT_MMAP]in M;destruct(eval u x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP(eval u)xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N1,N2;[injection N1 as <-;injection N2 as <-;exact E0|exact(IH ys' eq_refl k ex y N1 N2)]. }
pose proof(Ex args vs Ev pos _ _ Na Nv)as Eo;cbn[eval]in Eo;rewrite Lx in Eo;injection Eo as ->;lia.
Qed.
End PTracker.


(* keccak256 keeps every protected frame cell when its two static buffers and out end at or below rec. *)






(* Caller contract at op_keccak: the keccak256 run (input in the EVM window, out an alloc(32) block,
   static keccak_st/keccak_pad buffers below rec) keeps every protected frame cell. *)
End Qz101d.

Module Qz101e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Statement-level steps under a normal (None) exit. *)
Lemma seq_none {F} p q(s w:state 64 F):evaluate(Seq p q,s)=(None,w) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[injection E as E _;discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma assign_none {F} k ex(s w:state 64 F):evaluate(Assign Local k ex,s)=(None,w) ->exists v,eval s ex=Some v /\w=set_var k v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-;exists v;split;reflexivity.
Qed.
Lemma ifskip_none {F} g p(s w:state 64 F):evaluate(If g p panLang.Skip,s)=(None,w) ->
exists gv,eval s g=Some(ValWord gv) /\((gv<>n2w 0 /\evaluate(p,s)=(None,w)) \/(gv=n2w 0 /\w=s)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[gv]| |]|];try discriminate E;exists gv;split;[reflexivity|].
destruct(bool_decide(gv=n2w 0))eqn:Bd;cbn[negb]in E.
- right;apply bool_decide_spec in Bd;split;[exact Bd|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;reflexivity].
- left;split;[intro Z;rewrite(proj2(bool_decide_spec _)Z)in Bd;discriminate Bd|exact E].
Qed.
Lemma cmp_eval {F}(s:state 64 F) c x y(a b:word 64):FLOOKUP(locals s)x=Some(ValWord a) ->FLOOKUP(locals s)y=Some(ValWord b) ->
eval s(Cmp c(Var Local x)(Var Local y))=Some(ValWord(if asm.word_cmp c a b then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma cmp_true(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g<>n2w 0 ->asm.word_cmp c a b=true.
Proof. destruct(asm.word_cmp c a b);[reflexivity|intros <- N;contradiction N;reflexivity]. Qed.
Lemma cmp_false(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g=n2w 0 ->asm.word_cmp c a b=false.
Proof. destruct(asm.word_cmp c a b);[intros <- Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma setv_other {F}(s:state 64 F) k v x:k<>x ->FLOOKUP(locals(set_var k v s))x=FLOOKUP(locals s)x.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma setv_here {F}(s:state 64 F) k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma op_word {F}(s:state 64 F) op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(EVERY _ _);[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[|discriminate];intro E;injection E as <-;exists w;reflexivity.
Qed.
Lemma mc_keep {F}(u z:state 64 F) args p ls rt o a:code u=guest_table ->entry_call u(strlit "memcpy")args p ls rt ->
memcpy_avoids u args a ->evaluate(p,set_locals ls(dec_clock u))=(o,z) ->memory z a=memory u a.
Proof.
intros Cu En Av Run.
exact(run_memory_cell p(set_locals ls(dec_clock u))a Cu(memcpy_summary u args p ls rt a Cu En Av)(p,set_locals ls(dec_clock u))(reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ Cu En)o z Run).
Qed.
(* buffer_read writes only [out,out+size): with that span at or below rec every protected frame cell is kept. *)


(* A local fixed along the intra-procedural reach. *)
Fixpoint nobind(k:varname)(p:prog 64):bool:=match p with
| Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(k=x)) && nobind k b
| While _ b=>nobind k b
| Seq a b|If _ a b=>nobind k a && nobind k b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>nobind k h
| _=>true end.
Lemma lk_child {F} k p(s:state 64 F) q u:keeps_local k p && nobind k p=true ->lchild p s q u ->
keeps_local k q && nobind k q=true /\FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A L;destruct L;cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A.
- split;[apply andb_true_iff;tauto|apply set_var_key;intro Q;subst;destruct A as(_ & N & _);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|exact(keeps_local_sound k(p,s)(proj1(proj1 A))None u H(or_introl eq_refl))].
- split;[destruct(negb _);apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[cbn[keeps_local nobind];apply andb_true_iff;tauto|].
exact(keeps_local_sound k(p,dec_clock s)(proj1 A)r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity)).
- destruct dst as[[[|] nm]|];cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A;
(split;[apply andb_true_iff;tauto|]);rewrite set_var_key;try reflexivity;
intro Q;subst;decompose[and]A;
match goal with H:negb(bool_decide(@eq _ ?x0 ?x0))=true |- _=>rewrite bool_decide_eq_true_2 in H by reflexivity;discriminate H end.
- split;[apply andb_true_iff;tauto|].
rewrite set_var_key;[reflexivity|intro Q;subst;destruct A as(_ & N & _);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
Qed.
Lemma lreach_lkeep {F} k root(e:state 64 F) q u:keeps_local k root && nobind k root=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros A R;enough(H:keeps_local k q && nobind k q=true /\FLOOKUP(locals u)k=FLOOKUP(locals e)k)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(lk_child k p s q u Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
(* Every reached call site's argument list occurs syntactically in the root. *)
Fixpoint allcalls(f:funname)(p:prog 64):list(list(exp 64)):=match p with
| Dec _ _ _ b|While _ b=>allcalls f b
| Seq a b|If _ a b=>allcalls f a++allcalls f b
| DecCall _ _ g args b=>(if bool_decide(g=f) then [args] else [])++allcalls f b
| panLang.Call k g args=>(if bool_decide(g=f) then [args] else [])++match k with Some(_,Some(_,(_,h)))=>allcalls f h |_=>[] end
| _=>[] end.
Lemma allcalls_child {F} f p(s:state 64 F) q u:lchild p s q u ->forall x,In x(allcalls f q) ->In x(allcalls f p).
Proof.
destruct 1;intros y I;cbn[allcalls];rewrite ?in_app_iff;auto.
destruct(negb _);auto.
Qed.
Lemma allcalls_reach {F} f root(e:state 64 F) q u args:lreach root e q u ->calls_here q f args ->In args(allcalls f root).
Proof.
intros R Here;enough(H:forall x,In x(allcalls f q) ->In x(allcalls f root)).
{ apply H;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[allcalls];
rewrite bool_decide_eq_true_2 by reflexivity;apply in_or_app;left;left;reflexivity. }
clear Here;induction R as[|p s q u R IH L];[auto|intros x I;exact(IH x(allcalls_child f p s q u L x I))].
Qed.
Lemma mmap_nth {A B}(f:A->option B) xs ys k x:extra.OPT_MMAP f xs=Some ys ->nth_error xs k=Some x ->exists y,nth_error ys k=Some y /\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;[destruct k;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N|-*;[injection N as <-;exists y0;auto|exact(IH ys' k eq_refl N)].
Qed.
(* buffer_read caller contract over its evaluated out (position 4) and size (position 3). *)




Lemma site_arg {F} f root(e u:state 64 F) q args k ex vs y:lreach root e q u ->calls_here q f args ->
map(fun a=>nth_error a k)(allcalls f root)=[Some ex] ->extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs k=Some y ->eval u ex=Some y.
Proof.
intros R Here M Av Nv;pose proof(allcalls_reach f root e q u args R Here)as I.
apply in_map with(f:=fun a=>nth_error a k)in I;rewrite M in I;destruct I as[Nk|[]].
destruct(mmap_nth _ _ _ k ex Av(eq_sym Nk))as(y' & Ny & Ey);rewrite Nv in Ny;injection Ny as <-;exact Ey.
Qed.
(* buffer_read caller contracts at op_push (tmp=alloc(32), size=nbytes<=32) and op_calldataload (tmp=alloc(32), size 32). *)
End Qz101e.

Module Qz101f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma store_step {F} de ve(s t:state 64 F) r:evaluate(panLang.Store de ve,s)=(r,t) ->
(r=Some Error /\t=s) \/(r=None /\exists dst v m,eval s de=Some(ValWord dst) /\eval s ve=Some v /\
mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m /\t=set_memory m s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[[[dst]| |]|]eqn:D;try(left;injection E as <- <-;split;reflexivity).
destruct(eval s ve)as[v|]eqn:V;[|left;injection E as <- <-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|left;injection E as <- <-;split;reflexivity].
right;injection E as <- <-;split;[reflexivity|exists dst,v,m;auto].
Qed.
(* A word store to ev+k, 48<=k<=224, keeps protected frame cells; it ends normally or with Error. *)
Lemma ev_store {F} k ve(s t:state 64 F) r(ev a:word 64):evaluate(panLang.Store(gas_addr(strlit "ev")k)ve,s)=(r,t) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->48<=k ->k+8<=232 ->
frame_record ev ->hcell ev a ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(gas_address_eval s _ ev k Ev)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
destruct(hcell_offsets ev a Ha)as(j & -> & J).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
apply(misses_words_sound _ _ _ _ _ _(hwords_miss ev j k(flatten(ValWord w))Fr J ltac:(right;left;rewrite(eq_refl:flatten(ValWord w)=[panSem.Word w]);cbn[length];change(N.of_nat 1)with 1;lia))M).
Qed.
Lemma acall_none {F} x f args(s w:state 64 F):evaluate(panLang.Call(Some(Some(Local,x),None))f args,s)=(None,w) ->
exists b ls rt v z,entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
w=set_var x v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
exists b,ls,rt,v,z;split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|reflexivity]].
Qed.
Lemma seq_some {F} p q(s t:state 64 F) res:evaluate(Seq p q,s)=(Some res,t) ->
evaluate(p,s)=(Some res,t) \/exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(Some res,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[left;injection E as -> ->;reflexivity|right;exists m;auto].
Qed.
Lemma return_mem {F} ex(s t:state 64 F) r:evaluate(panLang.Return ex,s)=(r,t) ->memory t=memory s /\r<>None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat(match type of E with context[match ?x with _=>_ end]=>destruct x end);
injection E as <- <-;split;try reflexivity;discriminate.
Qed.
Lemma vw_local {F}(x:state 64 F) k w:FLOOKUP(locals x)k=Some(ValWord w) ->forall v,eval x(Var Local k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as <-;eexists;reflexivity. Qed.
Lemma vw_global {F}(x:state 64 F) k w:FLOOKUP(globals x)k=Some(ValWord w) ->forall v,eval x(Var Global k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as <-;eexists;reflexivity. Qed.
Lemma vw_const {F}(x:state 64 F) c:forall v,eval x(Const c)=Some v ->exists w',v=ValWord w'.
Proof. intros v V;cbn[eval]in V;injection V as <-;eexists;reflexivity. Qed.
(* set_retdata keeps every protected frame cell: its stores hit ev+144/152/216 only, and its memcpy targets either the
   current return-data buffer [ev+144,+[ev+216]) (premise: below rec) or a fresh alloc(n+8) block (heap_ptr<=scratchStart<=rec). *)
Theorem set_retdata_hkeep {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64) ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->
gas_cell s ev 144=panSem.Word rd ->gas_cell s ev 216=panSem.Word cp ->w2n rd+w2n cp<=w2n rec ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Ha.
pose proof(hcell_above ev rec a Fr B Ha)as Up;pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold function_body in E;cbn[guestFn_set_retdata body]in E.
destruct(seq_some _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- (* n=0: three stores and return *)
apply returned_if_yes in E1.
destruct(seq_some _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(seq_some _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(seq_some _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(return_mem _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(ifskip_none _ _ _ _ E1)as(g1 & _ & [(_ & Ex)|(_ & ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(return_mem _ _ _ _ Ex3)as(_ & N);exact(N eq_refl). }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv & u1 & Ecv & E3 & ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv & u2 & Edv & E4 & ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !setv_other by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite setv_other by discriminate;exact(setv_here _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(setv_here _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=guest_table)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply returning_sequence in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=guest_table /\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(ifskip_none _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1 & Eac & Est).
destruct(acall_none _ _ _ _ _ Eac)as(ba & lsa & rta & va & za & Ena & Eba & ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(alloc_dest x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp & -> & Bd).
assert(Dal:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(entry_locals x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(heap_alloc_return en za(nv+n2w 8)%w(ValWord pp)(C2:code en=guest_table)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza) end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite setv_other by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(setv_here _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2 & Es1 & Es2).
destruct(ev_store 144 _ _ _ _ _ a Es1 Evm(vw_local _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & L2 & G2' & C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(ev_store 216 _ _ _ _ _ a Es2 Evm2(vw_local _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & L3 & G3 & C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in *;lia].
- pose proof(cmp_false asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw & Cw & Evw & Lnw & d & Ldw & Bdw).
eapply returning_sequence in E6;[|vm_compute;reflexivity];destruct E6 as(w2 & Em & E7).
destruct(call_none _ _ _ _ Em)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Av:memcpy_avoids w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as <-;injection A3 as <-.
rewrite Dw in *;split;[lia|split;[lia|right;lia]]. }
pose proof(mc_keep w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cw in Lkm.
rewrite(preserves_key_sound(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(seq_some _ _ _ _ _ E7)as[Es|(m4 & Es & Er)];
[destruct(ev_store 152 _ _ _ _ _ a Es Evw2(vw_local _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es Evw2(vw_local _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M4 & _).
destruct(return_mem _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
(* set_retdata(_,0): only the three ev-slot stores run. *)
Theorem set_retdata_zero_hkeep {F}(s t:state 64 F)(ev ew:word 64) ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->frame_record ev ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold function_body in E;cbn[guestFn_set_retdata body]in E.
destruct(seq_some _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- apply returned_if_yes in E1.
destruct(seq_some _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(seq_some _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(seq_some _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(return_mem _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(ifskip_none _ _ _ _ E1)as(g1 & G1 & [(_ & Ex)|(Z & _)]).
+ destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(return_mem _ _ _ _ Ex3)as(_ & N);exact(N eq_refl).
+ cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as <-;vm_compute in Z;discriminate Z.
Qed.
End Qz101f.

Module Qz1020.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* keccak256 call contract over the evaluated length (position 1) and out (position 2). *)


(* Roots whose keccak256 out is a tracked alloc(32) block. *)


(* A constant length at every keccak256 site of the root discharges the length premise. *)
Lemma kc_const_len {F} root(e u:state 64 F) q args c:map(fun a=>nth_error a 1)(allcalls(strlit "keccak256")root)=[Some(Const(n2w c))] ->
c+136<dimword 64 ->lreach root e q u ->calls_here q(strlit "keccak256")args ->
forall vs n,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 1=Some(ValWord n) ->w2n n+136<dimword 64.
Proof.
intros M Fit R Here vs n Av N1.
pose proof(site_arg _ _ e u q args 1 _ vs _ R Here M Av N1)as E1;cbn[eval]in E1;injection E1 as <-.
rewrite w2n_n2w,N.mod_small;lia.
Qed.


(* mpt_nibble_key hashes into the static mpt_hash_scratch buffer. *)


(* Offset variant of the constant alloc tracker: out = x or x+c with x+(c+32) inside the block. *)
Section OTracker.
Variable tgt:funname.
Variable pos:nat.
Definition ob_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args pos with
| Some(Var Local x)=>cmem x 32 env
| Some(Op asm.Add[Var Local x;Const c])=>cmem x(w2n c+32)env
| _=>false end else true.
Fixpoint ob(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>ob env a && ob(ck(fun k=>keeps_local k a)env)b
| If _ a b=>ob env a && ob env b
| While _ b=>ob(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>ob(ck(neqv y)env)b
| DecCall y _ f args b=>ob_site env f args && ob(cbdc y f args env)b
| panLang.Call o f args=>ob_site env f args && match o with Some(_,Some(_,(key,h)))=>ob(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End OTracker.


(* compute_create2_contract_address: both keccak256 runs (into buf+53 and into h) keep every protected frame cell. *)
End Qz1020.

Module Qz1021.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Sized constant-alloc tracker: at every tgt site the destination (dpos) is a local x and the size (spos) a constant c,
   with x tracked as an alloc block of at least c bytes. *)
Section QTracker.
Variable tgt:funname.
Variables dpos spos:nat.
Definition qb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args dpos,nth_error args spos with
| Some(Var Local x),Some(Const c)=>cmem x(w2n c)env |_,_=>false end else true.
Fixpoint qb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>qb env a && qb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>qb env a && qb env b
| While _ b=>qb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>qb(ck(neqv y)env)b
| DecCall y _ f args b=>qb_site env f args && qb(cbdc y f args env)b
| panLang.Call o f args=>qb_site env f args && match o with Some(_,Some(_,(key,h)))=>qb(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End QTracker.
(* memzero call contract over its evaluated dst (position 0) and size (position 1). *)




(* Root contracts: buffer_read / memzero into a constant alloc block at least as large as the constant size
   (pre_ecrecover, pre_alt_bn128_add/mul buffer_read; pre_ecrecover, pre_ripemd160, pre_alt_bn128_pairing_check,
   pre_p256verify memzero of out). *)
End Qz1021.

Module Qz1022.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Every normally-ending statement run keeps each bound local bound with the same shape. *)
Definition SP {F}(s t:state 64 F):=forall key v,FLOOKUP(locals s)key=Some v ->exists w,FLOOKUP(locals t)key=Some w /\shape_of w=shape_of v.
Lemma SP_refl {F}(s:state 64 F):SP s s.
Proof. intros k v L;exists v;auto. Qed.
Lemma SP_trans {F}(s t u:state 64 F):SP s t ->SP t u ->SP s u.
Proof. intros A B k v L;destruct(A k v L)as(w & Lw & Sw);destruct(B k w Lw)as(w' & Lw' & Sw');exists w';split;[exact Lw'|congruence]. Qed.
Lemma SP_set {F}(s:state 64 F) x v:(forall w,FLOOKUP(locals s)x=Some w ->shape_of v=shape_of w) ->SP s(set_var x v s).
Proof.
intros H k w L;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[<-|N];[exists v;split;[reflexivity|exact(H w L)]|exists w;auto].
Qed.
Lemma SP_valid {F}(s:state 64 F) x v:is_valid_value s Local x v=true ->SP s(set_var x v s).
Proof. intro V;apply SP_set;intros w L;destruct(valid_local s x v V)as(w' & L' & S);rewrite L in L';injection L' as <-;exact S. Qed.
Lemma SP_locals {F}(s t:state 64 F):locals t=locals s ->SP s t.
Proof. intros E k v L;exists v;rewrite E;auto. Qed.
(* Scoped declaration: the inner run starts from set_var x val s and the result restores x. *)
Lemma SP_restore {F}(s u:state 64 F) x val:SP(set_var x val s)u ->SP s(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros H k v L;cbn[set_locals locals];rewrite res_var_lookup;destruct(decide(x=k))as[<-|N];[exists v;auto|].
apply H;rewrite set_var_key by exact N;exact L.
Qed.
Lemma SP_call {F}(s z:state 64 F):SP s(set_locals(locals s)z).
Proof. apply SP_locals;reflexivity. Qed.
Theorem run_keeps_shapes {F}(x:prog 64*state 64 F):forall r t,evaluate x=(r,t) ->normal_end r ->SP(snd x)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros r t E N.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->normal_end rr ->SP u v).
{ intros q u Step rr v Ev Nv;exact(IH(q,u)(child_decreases _ _ _ _ Step)rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D]].
- (* Dec *) destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
apply SP_restore with(val:=val);exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B N).
- (* Assign *) destruct(eval st e);[|injection E as <- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as <- <-;[|apply SP_refl].
destruct vk;[exact(SP_valid _ _ _ Vv)|apply SP_locals;reflexivity].
- (* Primitive *) destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;apply SP_refl];destruct(pan_primop _ _);[|injection E as <- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as <- <-;[exact(SP_valid _ _ _ Vv)|apply SP_refl].
- (* Seq *) destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;exact(Desc _ _(seq_left_run p1 p2 st)_ _ L N).
+ exact(SP_trans _ _ _(Desc _ _(seq_left_run p1 p2 st)_ _ L(or_introl eq_refl))(Desc _ _(seq_right_run _ _ _ _ L)_ _ E N)).
- (* If *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;apply SP_refl].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E N).
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;apply SP_refl].
destruct(negb _)eqn:Z;[|injection E as <- <-;apply SP_refl].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
assert(Dc:SP st(dec_clock st))by(apply SP_locals;reflexivity).
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_introl eq_refl))))];
try solve[exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_intror eq_refl))))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))_ _ E N))].
+ exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_introl eq_refl)))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))_ _ E N)).
- (* Call *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
+ destruct(negb _)in E;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[apply SP_call|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|apply SP_call].
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st name val Valid)as(w' & L' & S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as <-;exact S'.
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V].
refine(SP_trans _ _ _ _(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh(proj1(bool_decide_spec _)T)V)_ _ E N)).
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st binding exn V)as(w' & L' & S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as <-;exact S'.
- (* DecCall *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail N)as Dt.
apply SP_restore with(val:=val);refine(SP_trans _ _ _(SP_locals _ _ eq_refl)Dt).
- (* ShMemLoad *) destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;apply SP_refl].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lo;try solve[injection E as <- <-;apply SP_refl].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;
injection E as <- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D|
(apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity)|
(eapply SP_trans;[apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity|apply SP_locals;reflexivity])].
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
End Qz1022.

Module Qz1023.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz100d Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* R2 core: loop-indexed destinations x+i*k with an unsigned constant loop guard i<+b. *)
Lemma guard_lower {F}(s:state 64 F) i(b iv g:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Cmp asm.Lower(Var Local i)(Const b))=Some(ValWord g) ->g<>n2w 0 ->w2n iv<w2n b.
Proof.
intros Li G Nz;cbn[eval]in G;rewrite Li in G;injection G as G;cbn[asm.word_cmp]in G.
destruct(word_lo iv b)eqn:Lo;[exact(proj1(WORD_LO iv b)Lo)|subst g;contradiction Nz;reflexivity].
Qed.
Lemma mul_word_eval {F}(s:state 64 F) i(iv k:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Panop Mul[Var Local i;Const k])=Some(ValWord(iv*k)%w) /\eval s(Panop Mul[Const k;Var Local i])=Some(ValWord(k*iv)%w).
Proof. intro L;split;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma wmul_small(a k:word 64):w2n a*w2n k<dimword 64 ->w2n(a*k)%w=w2n a*w2n k.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
(* The indexed destination ends within the room of x when i<b and the room covers b strides of k (n<=k). *)
Theorem idx_dest {F}(s:state 64 F) x i(p iv k a:word 64) b n H:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->w2n p+b*w2n k<=H ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->w2n a+n<=H.
Proof.
intros Hd Lx Li Lt Ln Room E;destruct(mul_word_eval s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
Qed.
(* RawRes form for an indexed store whose stored value has at most k/8 words. *)
End Qz1023.

Module Qz1024.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* ---------- Reflected pointer-provenance checker: expression level ---------- *)
Definition renv:=list(varname*N).
Definition senv:=list(varname*shape).
Definition okH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+c<=H.
Fixpoint sget(se:senv)(x:varname):option shape:=match se with []=>None |(y,sh)::r=>if bool_decide(y=x) then Some sh else sget r x end.
Definition sok {F}(se:senv)(s:state 64 F):=forall x sh,sget se x=Some sh ->exists v,FLOOKUP(locals s)x=Some v /\shape_of v=sh.
Fixpoint aget(env:renv)(x:varname):option N:=match env with []=>None |(y,c)::r=>if bool_decide(y=x) then Some c else aget r x end.
Lemma aget_in env x c:aget env x=Some c ->In(x,c)env.
Proof. induction env as[|[y d]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
(* Constant folding of sizes. *)
Fixpoint cval(e:exp 64):option(word 64):=match e with
| Const w=>Some w
| Op asm.Add[a;b]=>match cval a,cval b with Some x,Some y=>Some(x+y)%w |_,_=>None end
| Panop Mul[a;b]=>match cval a,cval b with Some x,Some y=>Some(x*y)%w |_,_=>None end
| _=>None end.
Lemma cval_sound {F}(s:state 64 F):forall e w,cval e=Some w ->eval s e=Some(ValWord w).
Proof.
fix IH 1;intros e w0 Cv;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[cval]in Cv;try discriminate Cv.
- injection Cv as <-;reflexivity.
- destruct bop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as <-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct pop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as <-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);reflexivity.
Qed.
Fixpoint pform(e:exp 64):option(varname*N):=match e with
| Var Local x=>Some(x,0)
| Op asm.Add[e1;e2]=>match pform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
| Op asm.Add[e1;e2;e3]=>match pform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
| _=>None end.
Lemma pform_sound {F}(s:state 64 F):forall e x c a,pform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[pform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as <- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as <- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(cval_sound s e2 w C2),(cval_sound s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as <-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as <- <-.
destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->.
rewrite(cval_sound s e2 w C2)in B1;injection B1 as <-.
destruct(IH e1 x1 c1 aa P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
Definition ptr_ok(env:renv)(e:exp 64)(n:N):bool:=match pform e with Some(x,c)=>cmem x(c+n)env |None=>false end.
Lemma cmem_in x n env:cmem x n env=true ->exists c,In(x,c)env /\n<=c.
Proof.
unfold cmem;intro Q;apply existsb_exists in Q as([x' c'] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x';exists c';auto.
Qed.
Lemma ptr_sound {F} H env(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(pform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
(* ---------- R3 core: static (global-based) destinations ---------- *)
Fixpoint gform(e:exp 64):option(varname*N):=match e with
| Var Global g=>Some(g,0)
| Op asm.Add[e1;e2]=>match gform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
| Op asm.Add[e1;e2;e3]=>match gform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
| _=>None end.
Lemma gform_sound {F}(s:state 64 F):forall e x c a,gform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(globals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[gform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as <- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as <- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(cval_sound s e2 w C2),(cval_sound s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as <-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as <- <-.
destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->.
rewrite(cval_sound s e2 w C2)in B1;injection B1 as <-.
destruct(IH e1 x1 c1 aa P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
(* Static-table rule: global g holds an address with room c below H. *)
Definition okG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->w2n p+c<=H.
Definition gptr_ok(stat:renv)(e:exp 64)(n:N):bool:=match gform e with Some(g,c)=>cmem g(c+n)stat |None=>false end.
Lemma gptr_sound {F} H stat(s:state 64 F) e n a:H<dimword 64 ->okG H stat s ->gptr_ok stat e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold gptr_ok in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(gform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
(* Static size (in words) of a stored value. *)
Definition is_const(e:exp 64):bool:=match e with Const _=>true |_=>false end.
Definition vsize(se:senv)(e:exp 64):option N:=match e with
| Const _=>Some 1
| Var Local x=>match sget se x with Some sh=>if is_wf_shape_nil sh then Some(size_of_shape sh) else None |None=>None end
| panLang.RStruct es=>if forallb is_const es then Some(N.of_nat(length es)) else None
| panLang.Load sh _=>if is_wf_shape_nil sh then Some(size_of_shape sh) else None
| Op _ _|Panop _ _|Cmp _ _ _|Shift _ _ _|LoadByte _|Load32 _=>Some 1
| _=>None end.
Lemma consts_flatten {F}(s:state 64 F) es vs:forallb is_const es=true ->extra.OPT_MMAP(eval s)es=Some vs ->LENGTH(FLAT(MAP flatten vs))=N.of_nat(length es).
Proof.
revert vs;induction es as[|e0 es IH];intros vs A M;cbn[extra.OPT_MMAP]in M.
- injection M as <-;reflexivity.
- cbn[forallb]in A;apply andb_true_iff in A as(A0 & A1);destruct e0;try discriminate A0.
cbn[eval]in M;destruct(extra.OPT_MMAP(eval s)es)as[vs'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
pose proof(IH vs' A1 eq_refl)as I;simpl;rewrite I;lia.
Qed.
Lemma vsize_sound {F} se(s:state 64 F) e vv n:sok se s ->eval s e=Some vv ->vsize se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[c|vk x|es| | | |sh e1| | | | | | | | |];try discriminate V;
try solve[cbn[vsize]in V;injection V as <-;cbn[eval]in E;
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);
try discriminate E;
repeat match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[|discriminate E] end;
injection E as <-;reflexivity].
- destruct vk;try discriminate V;cbn[vsize]in V.
destruct(sget se x)as[sh|]eqn:G;[|discriminate V];destruct(is_wf_shape_nil sh)eqn:Wf;[|discriminate V];injection V as <-.
destruct(So _ _ G)as(w & L & Sw);cbn[eval]in E;rewrite L in E;injection E as ->.
rewrite length_flatten_eq_size_of_shape by(rewrite Sw;exact Wf);rewrite Sw;reflexivity.
- cbn[vsize]in V;destruct(forallb is_const es)eqn:A;[injection V as <-|discriminate V].
cbn[eval]in E;destruct(extra.OPT_MMAP(eval s)es)as[vs|]eqn:M;[|discriminate E];injection E as <-.
cbn[flatten];exact(consts_flatten s es vs A M).
- cbn[vsize]in V;destruct(is_wf_shape_nil sh)eqn:Wf;[injection V as <-|discriminate V].
cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E].
destruct(eval s e1)as[[[w]| |]|];try discriminate E.
pose proof(mem_load_some_shape_eq _ _ _ _ _ _ E)as Sh.
rewrite length_flatten_eq_size_of_shape by(rewrite Sh;exact Wf);rewrite Sh;reflexivity.
Qed.
Lemma misses_below(a dst:word 64) ws:w2n dst+8*LENGTH ws<=w2n a ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le;cbn[misses_words];[exact I|].
cbn[LENGTH]in Le;pose proof(w2n_lt a)as La;change(dimword 64)with 18446744073709551616 in La.
split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);
rewrite wadd by(change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia);
change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Definition cbdc2(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end |_=>e' end else e'.
(* ---------- Reflected checker: statement level ---------- *)
Section Prov.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
(* Index facts: (i,b) means local i holds a word below b. *)
Definition okIx {F}(ix:renv)(s:state 64 F):=forall i b iv,In(i,b)ix ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b.
Lemma okIx_keep {F} ix pr(s u:state 64 F):okIx ix s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okIx(ck pr ix)u.
Proof. intros O K x c p I L;destruct(ck_sub pr ix x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Definition ipat(e:exp 64):option(varname*varname*word 64*bool):=match e with
| Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]=>Some(x,i,k,true)
| Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]=>Some(x,i,k,false)
| _=>None end.
Lemma ipat_sound e x i k o:ipat e=Some(x,i,k,o) ->
e=(if o then Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]] else Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]).
Proof.
unfold ipat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);
injection P as <- <- <- <-;reflexivity.
Qed.
Definition iptr_ok(env ix:renv)(e:exp 64)(n:N):bool:=match ipat e with
| Some(x,i,k,_)=>(n<=?w2n k) && existsb(fun ib=>bool_decide(fst ib=i) && cmem x(snd ib*w2n k)env)ix |None=>false end.
Definition ptr_ok2(env ix:renv)(e:exp 64)(n:N):bool:=ptr_ok env e n || iptr_ok env ix e n || gptr_ok stat e n.
Lemma ptr2_sound {F} H env ix(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okIx ix s ->okG H stat s ->ptr_ok2 env ix e n=true ->
eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(gptr_sound H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(ptr_sound H env s e n a Hd O P E)|].
unfold iptr_ok in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(cmem_in _ _ _ Q2)as(r & Ir & Le).
pose proof(ipat_sound e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(idx_dest s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(nia)_).
destruct o;[left|right];exact E.
Qed.
Definition gpat(g:exp 64):option(varname*word 64):=match g with Cmp asm.Lower(Var Local i)(Const c)=>Some(i,c) |_=>None end.
Lemma gpat_sound g i c:gpat g=Some(i,c) ->g=Cmp asm.Lower(Var Local i)(Const c).
Proof. unfold gpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <-;reflexivity. Qed.
Definition ixadd(g:exp 64)(ix:renv):renv:=match gpat g with Some(i,c)=>(i,w2n c)::ix |None=>ix end.
Lemma ixadd_ok {F} g ix(s:state 64 F) w:okIx ix s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->okIx(ixadd g ix)s.
Proof.
intros O G Nz;unfold ixadd;destruct(gpat g)as[[i c]|]eqn:Gp;[|exact O].
pose proof(gpat_sound g i c Gp)as ->.
intros i' b iv[Eq|I] L;[injection Eq as <- <-;exact(guard_lower s i c iv w L G Nz)|exact(O _ _ _ I L)].
Qed.
Definition callok(env ix:renv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreq f args with Some rs=>forallb(fun r=>ptr_ok2 env ix(fst r)(snd r))rs |None=>false end
else inS f && forallb(fun jr=>match nth_error args(fst jr)with Some e=>ptr_ok2 env ix e(snd jr) |None=>false end)(spec f).
Definition decenv(y:varname)(e:exp 64)(env:renv):renv:=let e':=ck(neqv y)env in
match pform e with Some(x,c)=>match aget env x with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end
|None=>match gform e with Some(g,c)=>match aget stat g with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end |None=>e' end end.
Definition srem(k:varname)(se:senv):senv:=filter(fun p=>negb(bool_decide(fst p=k)))se.
Fixpoint chk(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chk se env ix a && chk se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chk se env ix a && chk se env ix b
| While g b=>chk se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chk((y,sh)::se)(decenv y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok env ix f args && chk((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok env ix f args && match o with Some(_,Some(_,(key,h)))=>chk(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 env ix de(8*n) |None=>false end end
| StoreByte de _=>ptr_ok2 env ix de 1
| _=>true end.
Lemma okH_keep {F} H env pr(s u:state 64 F):okH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma sok_SP {F} se(s u:state 64 F):sok se s ->SP s u ->sok se u.
Proof. intros So Sp x sh G;destruct(So x sh G)as(v & L & Sv);destruct(Sp x v L)as(w & Lw & Sw);exists w;split;[exact Lw|congruence]. Qed.
Lemma sok_cons {F} se(s:state 64 F) y sh val:sok se s ->shape_of val=sh ->sok((y,sh)::se)(set_var y val s).
Proof.
intros So Sv x sh' G;cbn[sget]in G;destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst x;injection G as <-;exists val;split;[exact(setv_here _ _ _)|exact Sv].
- assert(N:y<>x)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in B;discriminate B).
destruct(So x sh' G)as(v & L & Sv');exists v;split;[rewrite setv_other by exact N;exact L|exact Sv'].
Qed.
Lemma sget_srem k se x:sget(srem k se)x=if bool_decide(k=x) then None else sget se x.
Proof.
unfold srem;induction se as[|[y sh]r IH];[cbn;destruct(bool_decide(k=x));reflexivity|].
cbn[filter fst];destruct(bool_decide(y=k))eqn:Byk;cbn[negb].
- apply bool_decide_spec in Byk;subst y;rewrite IH;destruct(bool_decide(k=x))eqn:B;[reflexivity|];cbn[sget];rewrite B;reflexivity.
- cbn[sget];destruct(bool_decide(y=x))eqn:Byx.
+ apply bool_decide_spec in Byx;subst y;destruct(bool_decide(k=x))eqn:B;[|reflexivity].
apply bool_decide_spec in B;subst k;rewrite bool_decide_eq_true_2 in Byk by reflexivity;discriminate Byk.
+ rewrite IH;reflexivity.
Qed.
Lemma sok_rem {F} se(s u:state 64 F) k:sok se s ->(forall x,x<>k ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->sok(srem k se)u.
Proof.
intros So K x sh G;rewrite sget_srem in G;destruct(bool_decide(k=x))eqn:B;[discriminate G|].
assert(N:x<>k)by(intro Q;subst;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B).
rewrite(K x N);exact(So x sh G).
Qed.
Lemma decenv_ok {F} H env(s:state 64 F) x e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->eval s e0=Some val ->okH H(decenv x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:okH H(ck(neqv x)env)(set_var x val s))by(apply(okH_keep H env _ s _ O);intros k K;apply set_var_key;exact(neqv_true x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(pform_sound s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(gform_sound s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
Qed.
Section Act.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chk_step se env ix p(s:state 64 F) q u:lreach b e p s ->chk se env ix p=true ->okH H env s ->okIx ix s ->sok se s ->lchild p s q u ->
exists se' env' ix',chk se' env' ix' q=true /\okH H env' u /\okIx ix' u /\sok se' u.
Proof.
intros At A O Oi So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chk]in A;repeat rewrite andb_true_iff in A.
- (* Dec *) exists((x,sh)::se),(decenv x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|exact(sok_cons se s x sh val So(eq_sym H1))]]].
+ exact(decenv_ok H env s x e0 val Hd O(HG _ _ At)H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
- exists se,env,ix;split;[tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !ck_idem;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
split;
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))]] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|split;[|split]].
3:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(cval_sound s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
Qed.
Theorem chk_sound se env ix q(u:state 64 F):chk se env ix b=true ->okH H env e ->okIx ix e ->sok se e ->lreach b e q u ->
exists se' env' ix',chk se' env' ix' q=true /\okH H env' u /\okIx ix' u /\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ix;auto|].
destruct IH as(se' & env' & ix' & A' & O' & Oi' & S');exact(chk_step se' env' ix' p s q u R A' O' Oi' S' L).
Qed.
End Act.
(* Site consequences of a passing check. *)
Lemma store_site {F} H se env ix de dv(s:state 64 F) dst v:H<dimword 64 ->chk se env ix(panLang.Store de dv)=true ->ev_offset de=None ->okH H env s ->okIx ix s ->okG H stat s ->sok se s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Og So D V;cbn[chk]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);exact(ptr2_sound H env ix s de(8*n)dst Hd O Oi Og A D).
Qed.
Lemma byte_site {F} H se env ix de dv(s:state 64 F) dst:H<dimword 64 ->chk se env ix(StoreByte de dv)=true ->okH H env s ->okIx ix s ->okG H stat s ->
eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Og D;cbn[chk]in A;exact(ptr2_sound H env ix s de 1 dst Hd O Oi Og A D). Qed.
Lemma callok_of se env ix q f args:chk se env ix q=true ->calls_here q f args ->callok env ix f args=true.
Proof. intros A Here;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[chk]in A;apply andb_true_iff in A;tauto. Qed.
Lemma wcall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=true ->okH H env s ->okIx ix s ->okG H stat s ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(ptr2_sound H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma scall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=false ->okH H env s ->okIx ix s ->okG H stat s ->
inS f=true /\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si & A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(ptr2_sound H env ix s x r a Hd O Oi Og P E).
Qed.
(* ---------- Inter-procedural level: explicit span contracts at call entries ---------- *)
Definition params(f:funname):list(varname*shape):=match FLOOKUP guest_table f with Some(ps,_)=>ps |None=>[] end.
Definition pname(f:funname)(j:nat):varname:=match nth_error(params f)j with Some(x,_)=>x |None=>strlit "" end.
Definition env0(f:funname):renv:=map(fun jr=>(pname f(fst jr),snd jr))(spec f).
Definition fcheck(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chk ps(env0 f)[] bd |None=>false end.
End Prov.
Lemma zip_notin(fm:fmap varname(v 64)) ks vs k:~In k ks ->FLOOKUP(fm |++ ZIP(ks,vs))k=FLOOKUP fm k.
Proof.
revert fm vs;induction ks as[|k0 ks IH];intros fm vs N;[reflexivity|];destruct vs as[|v0 vs];[reflexivity|].
change(FLOOKUP((fm |+ (k0,v0)) |++ ZIP(ks,vs))k=FLOOKUP fm k).
rewrite IH by(intro I;exact(N(or_intror I)));rewrite FLOOKUP_UPDATE;destruct(decide(k0=k))as[<-|_];[contradiction(N(or_introl eq_refl))|reflexivity].
Qed.
Lemma zip_nth(fm:fmap varname(v 64)) ks vs j k:NoDup ks ->length ks=length vs ->nth_error ks j=Some k ->FLOOKUP(fm |++ ZIP(ks,vs))k=nth_error vs j.
Proof.
revert fm vs j;induction ks as[|k0 ks IH];intros fm vs j Nd Ln Nj;[destruct j;discriminate Nj|].
destruct vs as[|v0 vs];[discriminate Ln|];cbn in Ln;injection Ln as Ln;inversion Nd as[|? ? Nin Nd'];subst.
change(FLOOKUP((fm |+ (k0,v0)) |++ ZIP(ks,vs))k=nth_error(v0::vs)j).
destruct j as[|j];cbn in Nj;cbn[nth_error].
- injection Nj as <-;rewrite zip_notin by exact Nin;rewrite FLOOKUP_UPDATE;destruct(decide(k0=k0))as[_|Q];[reflexivity|contradiction Q;reflexivity].
- exact(IH _ vs j Nd' Ln Nj).
Qed.
Lemma sget_nth se x sh:sget se x=Some sh ->exists j,nth_error se j=Some(x,sh).
Proof.
induction se as[|[y sh0]r IH];cbn[sget];[discriminate|];destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst;intro E;injection E as ->;exists O;reflexivity.
- intro G;destruct(IH G)as(j & Nj);exists(S j);exact Nj.
Qed.
Lemma rel_nth(ps:list(varname*shape))(vs:list(v 64)) j p v:LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->
nth_error ps j=Some p ->nth_error vs j=Some v ->snd p=shape_of v.
Proof.
intro R;revert j;induction R as[|p0 v0 ps0 vs0 Hd Tl IH];intros j Np Nv;[destruct j;discriminate Np|].
destruct j;cbn in Np,Nv;[injection Np as <-;injection Nv as <-;exact Hd|exact(IH j Np Nv)].
Qed.
Lemma rel_len(ps:list(varname*shape))(vs:list(v 64)):LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->length ps=length vs.
Proof. induction 1;cbn;congruence. Qed.
Lemma mmap_nth_rev {A B}(f:A->option B) xs ys k y:extra.OPT_MMAP f xs=Some ys ->nth_error ys k=Some y ->exists x,nth_error xs k=Some x /\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;cbn[extra.OPT_MMAP]in M;[injection M as <-;destruct k;discriminate N|].
destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N|-*;[injection N as <-;exists x0;auto|exact(IH ys' k eq_refl N)].
Qed.
Section Entry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma entry_ok {F} H(s:state 64 F) f args bd ls rt:H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheck isW wreq spec inS stat f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
chk isW wreq spec inS stat(params f)(env0 spec f)[] bd=true /\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp;unfold lookup_code in L;rewrite C in L.
unfold fcheck,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split.
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
Qed.
End Entry.

(* ---------- Whole-run soundness over checked activations ---------- *)
Section Global.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
(* act b0 e0 q u: site q at state u lies in the activation of body b0 entered at e0, reached through non-summarized calls. *)
Inductive act:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| act0 q u:lreach rb start q u ->act rb start q u
| act1 b0 e0 p s f args bd ls rt q u:act b0 e0 p s ->calls_here p f args ->isW f=false ->entry_call s f args bd ls rt ->
lreach bd(set_locals ls(dec_clock s))q u ->act bd(set_locals ls(dec_clock s))q u.
Lemma reached_lreach p(s:state 64 F) q u:reached rb start p s ->lreach p s q u ->reached rb start q u.
Proof. intros Rp R;induction R as[|p0 s0 q0 u0 R IH L];[exact Rp|exact(reached_child _ _ _ _ _ _ IH(lchild_child _ _ _ _ L))]. Qed.
Lemma call_child p(s:state 64 F) f args bd ls rt:calls_here p f args ->entry_call s f args bd ls rt ->child_run p s bd(set_locals ls(dec_clock s)).
Proof. intros Here En;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
Lemma act_reached b0 e0 q(u:state 64 F):act b0 e0 q u ->reached rb start q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here _ En R].
- exact(reached_lreach rb start q u(reached_root _ _)R).
- exact(reached_lreach _ _ q u(reached_child _ _ _ _ _ _ IH(call_child p s f args bd ls rt Here En))R).
Qed.
Lemma act_step b0 e0 p(s:state 64 F) q u:act b0 e0 p s ->lchild p s q u ->act b0 e0 q u.
Proof.
intros A L;destruct A as[q0 u0 R|b1 e1 p0 s0 f args bd ls rt q0 u0 A0 Here Wf En R];
[apply act0;exact(lrs _ _ _ _ _ _ R L)|exact(act1 _ _ _ _ _ _ _ _ _ _ _ A0 Here Wf En(lrs _ _ _ _ _ _ R L))].
Qed.
Lemma okIx_nil {G}(x:state 64 G):okIx [] x.
Proof. intros i b iv I;destruct I. Qed.
Theorem act_sound b0 e0 q(u:state 64 F):act b0 e0 q u ->exists se env ix,chk isW wreq spec inS stat se env ix q=true /\okH H env u /\okIx ix u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chk_sound isW wreq spec inS stat H rb start C Hd HS _ _ se0 en0 [] q u Root Ro(okIx_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & Ap & Op & Oip & Sp).
pose proof(callok_of isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
destruct(scall_site isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s(act_reached _ _ _ _ A)))as(Si & Bds).
pose proof(path_code _ _ C _ _(act_reached _ _ _ _ A))as Cs.
destruct(entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab & Ob & Sb).
refine(chk_sound isW wreq spec inS stat H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] q u Ab Ob(okIx_nil _)Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
(* Every reached site is in a checked activation, or inside a reached summarized (W) call. *)
Theorem reached_split q(u:state 64 F):reached rb start q u ->(exists b0 e0,act b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act b0 e0 p s /\calls_here p f args /\isW f=true /\entry_call s f args bd ls rt /\
reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step].
- left;exists rb,start;apply act0,lr0.
- destruct IH as[(b0 & e0 & A)|(b0 & e0 & p0 & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rw)].
+ destruct(child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)];[left;exists b0,e0;exact(act_step _ _ _ _ _ _ A L)|].
destruct(isW f)eqn:Wf;[right;exists b0,e0,p,s,f,args,q,ls,rt;repeat split;try assumption;apply reached_root|].
left;exists q,(set_locals ls(dec_clock s));exact(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En(lr0 _ _)).
+ right;exists b0,e0,p0,s0,f,args,bd,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ Rw Step).
Qed.
(* Site consequences. *)
Theorem act_store b0 e0 de dv(s:state 64 F) dst v:act b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof. intros A K D V;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp);exact(store_site isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(act_reached _ _ _ _ A))Sp D V). Qed.
Theorem act_byte b0 e0 de dv(s:state 64 F) dst:act b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros A D;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp);exact(byte_site isW wreq spec inS stat H se env ix de dv s dst Hd Ap Op Oip(HGall _ _(act_reached _ _ _ _ A))D). Qed.
Theorem act_wcall b0 e0 q(s:state 64 F) f args:act b0 e0 q s ->calls_here q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp).
exact(wcall_site isW wreq spec inS stat H env ix f args s Hd(callok_of isW wreq spec inS stat se env ix q f args Ap Here)Wf Op Oip(HGall _ _(act_reached _ _ _ _ A))).
Qed.
(* The RawRes form: with H<=rec every checked raw store misses the protected frame cells. *)


End Global.
End Qz1024.

Module Qz1025.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qzbf1 Qzb44 Qz5 Qz3 Qz1 Qz313 Qz1c5 Qz679 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma passed_zero_test {F}(s:state 64 F) e:
eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
exists w,eval s e=Some(ValWord w) /\w<>n2w 0.
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;intros Test.
exists w;split;[reflexivity|intros ->;discriminate Test].
Qed.
Lemma passed_nonzero_test {F}(s:state 64 F) e:
eval s(Cmp NotEqual e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
eval s e=Some(ValWord(n2w 0)).
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;cbn[ValWord word_cmp].
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;now subst|discriminate].
Qed.
Theorem selected_child_fields {F}(s t:state 64 F) child ret:
has_word s(strlit "child")child ->ret<>ValWord(n2w 0) ->
evaluate(function_body guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->
child<>n2w 0 /\memaddrs s child /\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w /\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros Child Non Run.
destruct(passing_zero_return_guard _ _ _ _ _ Non Run)as(G1 & Rest).
destruct(passing_zero_return_guard _ _ _ _ _ Non Rest)as(G2 & Last).
destruct(passing_zero_return_guard _ _ _ _ _ Non Last)as(G3 & _).
destruct(passed_zero_test _ _ G1)as(c & Read & C);change(has_word s(strlit "child")c)in Read.
unfold has_word in Read;rewrite Child in Read;injection Read as <-.
destruct(passed_zero_test _ _ G2)as(tag & Read & NZ).
destruct(loaded_value_address _ _ _ Read)as(a & Addr & Dom & Value).
change(eval s(increment(strlit "child")(n2w 0))=Some(ValWord a))in Addr.
rewrite(increment_eval s _ _ (n2w 0) Child),(proj1 WORD_ADD_0)in Addr;injection Addr as <-.
destruct(loaded_value_address _ _ _ (passed_nonzero_test _ _ G3))as(b & B & Bd & Cell).
change(eval s(increment(strlit "child")(n2w 8))=Some(ValWord b))in B.
rewrite(increment_eval s _ _ (n2w 8) Child)in B;injection B as <-.
split;[exact C|split;[exact Dom|split;[rewrite Value;congruence|auto]]].
Qed.

Theorem found_child_fields {F}(s t:state 64 F) child found:
code s=guest_table ->has_word s(strlit "child")child ->evaluate(scan_needs_call,s)=(None,t) ->
has_word t(strlit "found")found ->found<>n2w 0 ->
child<>n2w 0 /\memaddrs s child /\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w /\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C Ch Run Fd Non.
destruct(returning_local_call s t (Some(strlit "found")) _ _ Run)
as(pc & ls & sh & ret & u & (vs & A & L & _) & Body & _ & Loc).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
rewrite C in L;assert(D:FLOOKUP guest_table(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(function_body guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L)as(m & [= <-] & Arg & ->).
unfold has_word in Fd;rewrite Loc in Fd;cbn[restored_bindings]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as ->.
apply(selected_child_fields (set_locals ls(dec_clock s)) u child (ValWord found));[exact Arg|intro Eq;apply Non;now injection Eq|exact Body].
Qed.
End Qz1025.

Module Qz1026.
Import alist.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.

Import Qzb2b Qzb24 Qz443 Qz5e5 Qz40d Qz9b9 Qz973 Qz159 Qz63 Qz41a Qz440 Qz411 Qz43e Qz935.
Import alignment.
Import Parameters.
Import Qz378 Qz973 Qzb2d Qzc1c Qzc1b Qzb21.
(* Per-pop evidence for a witness frame: the finished frame's node is never hash-only (its saved frame data excludes
   hashed_block), so the witness forest gives begin_input at that node from local edge facts only, and the saved frame
   data then yields finish_data, exactly as for indexed frames. No global proper_index_edges is needed. *)
Lemma frame_node_tag {F}(s:state 64 F) fr node hp live kinds:holds(trie_graph_assertion kinds live)(memory s) ->live node ->
indexed_frame_data s fr node hp live kinds ->memory s node<>panSem.Word(n2w 0).
Proof.
intros Graph In Saved Z;pose proof(proj1(Graph node In))as T;rewrite Z in T;unfold indexed_frame_data in Saved.
destruct(kinds node);[contradiction| | |];apply(f_equal w2n)in T;vm_compute in T;discriminate T.
Qed.
End Qz1026.

Module Qz1027.
Import alist.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb4d Qzb39 Qzb2d Qzb38 Qzb24 Qzb4b Qz7b Qz3a5 Qz9b9 Qz973 Qz41a Qz63 Qz159 Qzb0e Qz443 Qz40 Qz3a9 Qz40b Qz35c Qz65 Qz410 Qz40f.
Import Parameters.
Import Qzb3c Qzb41 Qzb43 Qzb46 Qzb39 Qzb4c Qzb47 Qzb4b Qzb38 Qzb2d Qz9b9 Qzb24 Qz3a5 Qz35c Qz63 Qz336 Qz3a8 Qz973 Qz41a Qzb0e Qzb49 Qz3a3 Qz3a9 Qze0 Qz65.
Import alignment.
Import Qzb47 Qzb4b Qz5e6 Qz5e5.
Import Qz40f.
Import Qzb26 Qz3a6.
Import Qzb3f Qzb40 Qzb3b Qzb39 Qz63 Qzb3e Qz4e.
Import Qzb13 Qzb0f Qz3ab Qz332.
Import Qzb42 Qzb38 Qzb0e Qz65.
Import Qzb34 Qzb35 Qzb36 Qzb2a Qz935 Qz5e9 Qz3e9 Qz2b5 ProtectedGlobal.
Import Qzb33 Qz5df.
Import Qzb25 Qzaff Qzb21 Qz974 Qz916 Qz92b Qz9ab Qz9ac Qz9b1 Qz913 Qz911 Qz535.
Import Qz19 Qz336 Qzb4a Qzb45 Qz3a9 Qz3a5 Qz35c.
Import Qzb48 Qz2 Qz365.
Import Qz679.
Import Qzb49 Qz40 Qz2cb.
Import Qzb44 Qz7b Qz3a8 Qze0 Qz440 Qz425 Qz930 Qz378 Qz40b Qz3a2.
Import Qzb2b Qzb2d Qzb29 Qzb37 Qzb24 Qz443 Qz9b9 Qz973 Qz159 Qz41a Qz40c.
Import Qz8ad.
Import finite_map alist.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz91d Qz91f Qz5f2.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31b Qz31e.
Import Qz922 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz41a Qz378 Qz416 Qz414 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.

Import Qz426 Qz421 Qz440 Qzb0e.
Import Qz4f6 Qz3a5 Qz410.
Import Qzb13 Qzb12 Qz5e4 Qz8f.
Import Qzb29 Qzb2a Qz5e6 Qz5e5 Qz9b9 Qz9ac.
Import Qzb33 Qzb21 Qzaff Qzb25 Qz973 Qz378 Qz443 Qz5df Qz41a Qz40c Qz159.
Import panSem.
Import asm.
Import Qzbf1 Qzb44 Qz5 Qz3 Qz1 Qz313 Qz1c5 Qz679 Qz2ef.
Import Qzb24 Qz443 Qz5e5 Qz40d Qz9b9 Qz973 Qz159 Qz63 Qz41a Qz440 Qz411 Qz43e Qz935.
Import Qzb4e Qzb4d Qzb4c Qzb47 Qzb40 Qzb41 Qzb42 Qzb43 Qzb37 Qzb35 Qzb26 Qzb4b Qzb49 Qzb48 Qzb4a Qzb45 Qzb38 Qzb13 Qzb29 Qzb12 Qzb2b Qzb36 Qz1025 Qzb2d Qz1026 Qzc1c Qzc1b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Scan selection with tags: a child selected by the scan (found<>0) is live and has a nonzero tag, because
   _node_needs_rlp returned nonzero for it (SelectedTrieChild.found_child_fields). So a pushed child is never hash-only. *)
Definition tag_selection {F}(t:state 64 F)(live:word 64->Prop)(m:word 64->word_lab 64):=forall found,has_word t(strlit "found")found ->found<>n2w 0 ->
exists c,has_word t(strlit "child")c /\live c /\m c<>panSem.Word(n2w 0).
Lemma tag_child_step {F}(s t:state 64 F) n i:code s=guest_table ->has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->
evaluate(child_step,s)=(None,t) ->
forall found,has_word t(strlit "found")found ->found<>n2w 0 ->memory s(slot_at(memory s)n i)<>panSem.Word(n2w 0).
Proof.
intros C Nd Idx Run f Fd Non.
destruct(seq_done _ _ _ _ Run)as(x & Select & Rest);destruct(seq_done _ _ _ _ Rest)as(y & Inc & Call).
destruct(assignment_state _ _ _ _ Select)as(v & Read & ->);pose proof(scan_selected_slot s n i v Nd Idx Read)as ->.
destruct(assignment_state _ _ _ _ Inc)as(w & ReadI & ->).
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:has_word en(strlit "child")(slot_at(memory s)n i))by(unfold en,has_word;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(found_child_fields en t _ f C Ch Call Fd Non)as(_ & _ & Tag & _);exact Tag.
Qed.
Theorem tag_scan_loop {F}(s t:state 64 F)live kinds n i m:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->i<=16 ->memory s=m ->tag_selection s live m ->
evaluate(While child_guard child_step,s)=(None,t) ->
(exists j,i<=j<=16 /\has_word t(strlit "i")(n2w j)) /\tag_selection t live m /\memory t=m.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Mm Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s child_guard)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as <-;split;[exists i;split;[lia|exact Idx]|exact(conj Sel Mm)]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(active_child_limit s w G Nz)as(j & J & Small);unfold has_word in J,Idx;rewrite Idx in J;injection J as <-.
assert(Lt:i<16).
{ change(signed_index(n2w i)<signed_index(n2w 16))in Small;unfold signed_index in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(ordinary_or_raise_sound child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction || discriminate E. }
destruct(branch_scan_live_child (dec_clock s) mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next & Ch & When).
pose proof(tag_child_step(dec_clock s)mid n i C Nd Idx Step)as TagW.
pose proof(scan_readonly child_step (dec_clock s) mid None eq_refl C Step)as Mem.
assert(Gm:holds(trie_graph_assertion kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:has_word mid(strlit "nd")n)by(unfold has_word;rewrite(framed_sound (strlit "nd") child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Mmid:memory mid=m)by(rewrite Mem;exact Mm).
assert(Sm:tag_selection mid live m).
{ intros f Fd Non;eexists;split;[exact Ch|split;[exact(When f Fd Non)|rewrite<-Mm;exact(TagW f Fd Non)]]. }
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH (clock mid) ltac:(lia) mid t (i+1) eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Gm In K Nm Next ltac:(lia) Mmid Sm E)
as((j & Bounds & Final) & Good & Mt);split;[exists j;split;[lia|exact Final]|exact(conj Good Mt)].
Qed.
Theorem tag_branch_scan {F}(s t:state 64 F)n fr i live kinds:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "top")fr ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(forall c,live c ->c<>(fr+n2w 16)%w) ->evaluate(branch_scan,s)=(None,t) ->
(exists j,i<=j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Body & ->);pose proof(actual_frame_value s _ fr 16 _ v Top Cur Read)as ->.
destruct(seq_done _ _ _ _ Body)as(mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ne:has_word en(strlit "nd")n)by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:has_word en(strlit "i")(n2w i))by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:tag_selection en live(memory s)).
{ intros f Fd Non;unfold en,has_word in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(tag_scan_loop en mid live kinds n i(memory s) C Graph In K Ne Ie B eq_refl Init Loop)as((j & Bounds & Idx) & Sel & Mm).
assert(Tm:has_word mid(strlit "top")fr).
{ unfold has_word;rewrite(framed_sound (strlit "top")(While child_guard child_step) eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(Qz3a2.header_store mid u _ fr 16 (Var Local(strlit "i"))(n2w j) Tm Idx Store)as(L & _ & W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:has_word mid(strlit "found")f).
{ unfold has_word in Fd;rewrite leave_other_local in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c & Ch & Good & Tag);exists c;split;[apply leave_word;[discriminate|unfold has_word;rewrite L;exact Ch]|split;[exact Good|]].
change(memory u c<>Word(n2w 0));rewrite W;destruct(decide _)as[E|_];[exfalso;exact(Away c Good E)|rewrite Mm;exact Tag].
Qed.
Theorem tag_extension_scan {F}(s t:state 64 F)n fr i live kinds:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=extension_block ->
has_word s(strlit "nd")n ->has_word s(strlit "top")fr ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->
evaluate(extension_scan,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(if_or_skip _ _ _ _ Run)as[(w & Guard & NZ & Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold has_word in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(seq_done _ _ _ _ Take)as(x & Store & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Assign & Call).
destruct(Qz3a2.header_store s x (strlit "top")fr 16 (panLang.Const(n2w 1))(n2w 1) Top eq_refl Store)as(Lx & _ & Mx).
assert(Nx:has_word x(strlit "nd")n)by(unfold has_word;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(assignment_state _ _ _ _ Assign)as(v & Read & ->);pose proof(actual_frame_value x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold stored_edges in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:has_word en(strlit "child")c)by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) C)).
destruct(scan_needs_child en t live c Ce Ch Edge Call)as(CT & Live).
pose proof(scan_readonly scan_needs_call en t None eq_refl Ce Call)as Mt.
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;split;[exact CT|split;[exact(Live f Fd Non)|]]].
- rewrite Mt;change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
- rewrite Mt;destruct(found_child_fields en t c f Ce Ch Call Fd Non)as(_ & _ & Tag & _);exact Tag.
Qed.
Theorem witness_scan_selection {F}(s t:state 64 F)hp live kinds n fr sp rest i:
mapped s ->heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
packed_walk s sp(fr::rest) ->w2n hp<=w2n heap_limit ->live n ->
has_word s(strlit "nd")n ->has_word s(strlit "k")(trie_block_tag(kinds n)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(scan_choices,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_ & Low & Top & Base & _ & _ & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as End;pose proof(w2n_lt hp).
assert(Fr16:w2n(fr+n2w 16)%w=w2n fr+16)by(apply frame_slot_offset;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,w2n a+8<=w2n hp ->a<>(fr+n2w 16)%w).
{ intros a Fit Eq;apply(f_equal w2n)in Eq;rewrite Fr16 in Eq;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
assert(Idle:t=s ->(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t)).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold has_word in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[trie_block_tag]in Tag.
all:change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(extension_scan,s)=(None,t))in Run.
apply(tag_extension_scan s t n fr i live kinds (proj1 M) Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[trie_block_bytes]in Fit.
apply Away;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616 in *;lia);lia. }
all:change(evaluate(branch_select,s)=(None,t))in Run;cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;apply Idle;reflexivity.
destruct(tag_branch_scan s t n fr i live kinds (proj1 M) Graph In K Nd Top Zero Cur B
ltac:(intros c Lc;apply Away;pose proof(proj1 Blocks c Lc);pose proof(trie_minimum_block(kinds c));lia) Run)as((j & Bounds & Cell) & Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End Qz1027.

Module Qz1028.
Import alist.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb4d Qzb39 Qzb2d Qzb38 Qzb24 Qzb4b Qz7b Qz3a5 Qz9b9 Qz973 Qz41a Qz63 Qz159 Qzb0e Qz443 Qz40 Qz3a9 Qz40b Qz35c Qz65 Qz410 Qz40f.
Import Parameters.
Import Qzb3c Qzb41 Qzb43 Qzb46 Qzb39 Qzb4c Qzb47 Qzb4b Qzb38 Qzb2d Qz9b9 Qzb24 Qz3a5 Qz35c Qz63 Qz336 Qz3a8 Qz973 Qz41a Qzb0e Qzb49 Qz3a3 Qz3a9 Qze0 Qz65.
Import alignment.
Import Qzb47 Qzb4b Qz5e6 Qz5e5.
Import Qz40f.
Import Qzb26 Qz3a6.
Import Qzb3f Qzb40 Qzb3b Qzb39 Qz63 Qzb3e Qz4e.
Import Qzb13 Qzb0f Qz3ab Qz332.
Import Qzb42 Qzb38 Qzb0e Qz65.
Import Qzb34 Qzb35 Qzb36 Qzb2a Qz935 Qz5e9 Qz3e9 Qz2b5 ProtectedGlobal.
Import Qzb33 Qz5df.
Import Qzb25 Qzaff Qzb21 Qz974 Qz916 Qz92b Qz9ab Qz9ac Qz9b1 Qz913 Qz911 Qz535.
Import Qz19 Qz336 Qzb4a Qzb45 Qz3a9 Qz3a5 Qz35c.
Import Qzb48 Qz2 Qz365.
Import Qz679.
Import Qzb49 Qz40 Qz2cb.
Import Qzb44 Qz7b Qz3a8 Qze0 Qz440 Qz425 Qz930 Qz378 Qz40b Qz3a2.
Import Qzb2b Qzb2d Qzb29 Qzb37 Qzb24 Qz443 Qz9b9 Qz973 Qz159 Qz41a Qz40c.
Import Qz8ad.
Import finite_map alist.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz91d Qz91f Qz5f2.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31b Qz31e.
Import Qz922 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz41a Qz378 Qz416 Qz414 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.

Import Qz426 Qz421 Qz440 Qzb0e.
Import Qz4f6 Qz3a5 Qz410.
Import Qzb13 Qzb12 Qz5e4 Qz8f.
Import Qzb29 Qzb2a Qz5e6 Qz5e5 Qz9b9 Qz9ac.
Import Qzb33 Qzb21 Qzaff Qzb25 Qz973 Qz378 Qz443 Qz5df Qz41a Qz40c Qz159.
Import panSem.
Import asm.
Import Qzbf1 Qzb44 Qz313 Qz679 Qz2ef.
Import Qzb24 Qz443 Qz5e5 Qz40d Qz9b9 Qz159 Qz63 Qz41a Qz440 Qz411 Qz43e Qz935.
Import Qzb4e Qzb4d Qzb4c Qzb47 Qzb40 Qzb41 Qzb42 Qzb43 Qzb37 Qzb35 Qzb26 Qzb4b Qzb49 Qzb48 Qzb4a Qzb45 Qzb38 Qzb13 Qzb29 Qzb12 Qzb2b Qzb36 Qz1025 Qzb2d Qz1026 Qzc1c Qzc1b.
Import Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz2b6.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qz7.
Import Qzaff Qz973 Qz378 Qz425.
Import Qz3 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51.
Import Qz154 Qz4f Qz67 Qz5 Qz68 Qz153.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qze6 Qz36e Qz2b5 ProtectedGlobal.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz3f2 Qz3ef Qz3f0 Qz3f1.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz40b Qz93 Qz40e Qz410 Qz3a8 Qz3a5 Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz406.
Import Qz411 Qz43e Qz442 Qz43f Qz43c.
Import Qz42b Qz433 Qz43b Qz39a.
Import Qz5e0 Qz5e3 Qz41c Qz421 Qz422 Qz426.
Import Qz5e4 Qz5e6 Qz5e5 Qz335 Qz334.
Import Qz4e Qz75 Qz3e9 Qz3a6 Qz40f Qz336 Qz87 Qz7b Qz2ef.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz18 Qz91d Qz91f Qz5f2 Qz8c.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz928 Qz92a Qz929 Qz44f Qz416 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz93f Qz91b Qz3b8 Qz913 Qzb3.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz969 Qz970.
Import Qz440.
Import Qz3a2 Qz4d Qz389 Qz1c6.
Import Qzb25 Qz5df.
Import Qzb21 Qzaff Qz973 Qz378 Qz443 Qz5ea Qzb12 Qz5e8 Qz414 Qz41a Qz40c Qz159 Qz9ac.
Import Base.
Import Qzaff Qz973 Qz378 Qz313 Qz1c5 Qz32a Qzbd0 Qz3 Qz5 Qz1.
Import Qzb25 Qz159 Qz5e9 Qz974 Qzb33 Qzb2a Qzbd1 Qz1027.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Witness-tolerant loop invariant for the trie encoder walk. Hash-only (hashed_block) nodes may be live and may be
   children of live nodes; their edge clause is True. Every node actually begun (the root and each pushed child) has
   a nonzero tag, so the begin step never needs the hashed case. *)
Definition witness_edges {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with
|hashed_block=>True|extension_block=>theWord(memory s(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->slot_at(memory s)n i<>n|leaf_block=>True end.
Definition witness_pool {F}(s:state 64 F)(ws hp:word 64) lo hi live kinds:=
heap_ptr_at s hp /\w2n sponge_frontier<=lo /\lo<=hi /\hi<=w2n ws /\aligned 3 ws /\w2n ws+40<=w2n hp /\
witness_forest s hp lo hi kinds live /\witness_range_separated 0(w2n ws+40)kinds live /\
holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.




(* Memory below the old heap pointer is untouched and the heap pointer only grows. *)
Theorem witness_pool_frame {F}(s t:state 64 F) ws hp next lo hi live kinds:
witness_pool s ws hp lo hi live kinds ->w2n hp<=w2n next ->heap_ptr_at t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->witness_pool t ws next lo hi live kinds.
Proof.
intros(H & L1 & L2 & L3 & Al & Room & (Blocks & Graph & Slices) & Sep & Cache & Edges) Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Old;lia. }
split;[exact Next|split;[exact L1|split;[exact L2|split;[exact L3|split;[exact Al|split;[lia|]]]]]].
split;[split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split]|split;[exact Sep|split]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) G Graph).
- apply(holds_local (witness_value_slices lo hi kinds live)(memory s)(memory t));[|exact Slices];intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
- apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+ intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
(* begin_input at a node with a nonzero tag, from the witness forest and that node's own edge clause. *)


(* Publication (the finish call) keeps the witness pool: graph and edge clauses, value-range slices and cached lengths. *)


(* The finish call leaves scratch words (at or above heap_limit) alone; witness counterparts of pool_finish_permission,
   indexed_finish_scratch, finish_suspended_compact and finish_waiting_frames, needing only heap pointer, blocks and graph. *)
Lemma witness_finish_permission {F}(s:state 64 F) hp live kinds node a value:
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->live node ->
w2n hp<=w2n heap_limit ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
w2n heap_limit<=w2n a ->caller_finish_permission s node(word_points_to a value).
Proof.
intros Heap Blocks Graph In Fit (St & Pad & Al & Ap & Rs & Rp) Region.
assert(Above:w2n sponge_frontier<=w2n a)by(change(2701132496<=w2n a);change(2952790016<=w2n a)in Region;lia).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds & _);specialize(Bounds n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
subst a;rewrite frame_slot_offset in Region by(pose proof(w2n_lt hp);lia);lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;unfold heap_ptr_at in Heap;rewrite Heap in P;injection P as <-;intros x Eq;change(x=a)in Eq;subst x;right;exact Region.
- intros _ st pad S P;rewrite St in S;injection S as <-;rewrite Pad in P;injection P as <-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold overlaps_bytes in Over;lia.
- intros child C (Nz & _);intro Eq;apply(Away child (pool_digest_child s live kinds node child Graph In Nz C) 24 ltac:(lia));symmetry;exact Eq.
Qed.
Theorem witness_finish_scratch {F}(s t:state 64 F)hp live kinds node q:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")node ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->live node ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
evaluate(fill_finish_call,s)=(None,t) ->forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Heap Blocks Graph InN Fit Scratch Data E a Region.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fr:has_word en(strlit "fr")q)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word en(strlit "node")node)by reflexivity.
assert(P:caller_finish_permission en node(word_points_to a(memory s a))).
{ exact(witness_finish_permission en hp live kinds node a (memory s a) Heap Blocks Graph InN Fit Scratch Region). }
exact(node_finish_frame_rule en mid node q (word_points_to a(memory s a)) rv M Fr N Data P eq_refl Run).
Qed.
Theorem witness_finish_suspended {F}(s t:state 64 F)hp next live kinds node q fr:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")node ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live node ->w2n hp<=w2n heap_limit ->w2n hp<=w2n next ->w2n heap_limit<=w2n fr ->w2n fr+48<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
suspended_compact s fr hp live kinds ->evaluate(fill_finish_call,s)=(None,t) ->suspended_compact t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved & Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp next live kinds Susp Grow Dom Be).
intros a [Fields|[Pos ->]].
- apply(witness_finish_scratch s t hp live kinds node q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
- destruct(Safe Pos)as(Above & Disj);apply(finish_borrowed_word s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf & len & f & Buf & Len & _ & _ & Size & _).
unfold compact_length in Pos;unfold compact_bytes;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
Theorem witness_finish_waiting {F}(s t:state 64 F)(frames:list word64)hp next live kinds n q:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")n ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live n ->w2n hp<=w2n heap_limit ->w2n hp<=w2n next ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q n ->
evaluate(fill_finish_call,s)=(None,t) ->(forall fr,List.In fr frames ->waiting_indexed_frame s fr hp live kinds) ->
forall fr,List.In fr frames ->waiting_indexed_frame t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low & Room & _);apply(frame_waiting_indexed s t fr hp next live kinds Old).
- intros off O;apply(witness_finish_scratch s t hp live kinds n q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
rewrite frame_slot_offset by lia;lia.
- intros Susp;exact(witness_finish_suspended s t hp next live kinds n q fr M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run).
Qed.
(* Scan: only the frame cursor fr+16 changes. *)
Theorem witness_scan_pool {F}(s t:state 64 F) ws hp lo hi sp live kinds fr rest:
mapped s ->packed_walk s sp(fr::rest) ->witness_pool s ws hp lo hi live kinds ->
w2n hp<=w2n heap_limit ->evaluate(scan_choices,s)=(None,t) ->
packed_walk t sp(fr::rest) /\witness_pool t ws hp lo hi live kinds /\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(scan_frame_cell s t fr _ (proj1 M) Top);assumption).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer (strlit "heap_ptr") ltac:(cbn;auto)) s t None (proj1 M) Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite frame_slot_offset in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(packed_scan s t sp fr rest (proj1 M) Stack Run)(conj(witness_pool_frame s t ws hp hp lo hi live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem witness_scan_frame {F}(s t:state 64 F) ws hp lo hi sp live kinds fr rest node i:
mapped s ->packed_walk s sp(fr::rest) ->witness_pool s ws hp lo hi live kinds ->
w2n hp<=w2n heap_limit ->live node ->has_word s(strlit "nd")node ->
has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->evaluate(scan_choices,s)=(None,t) ->
indexed_frame_data t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
tag_selection t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & (Blocks & Graph & _) & _).
destruct(witness_scan_selection s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(witness_scan_pool s t ws hp lo hi sp live kinds fr rest M Stack Pool Cap Run)as(_ & _ & W).
pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold indexed_frame_data in *;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[trie_block_tag]in Tag;change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(branch_select,s)=(None,t))in Run.
cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp hp live kinds Saved (N.le_refl _) Dom Be).
intros a [Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold compact_bytes;unfold compact_length in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
(* Push: the selected child has a nonzero tag, so it begins from the witness forest; older frames stay waiting. *)


(* Pop: publication keeps the pool and every waiting ancestor. *)




(* One full iteration of rlp_walk keeps the witness pool and the frame invariant. *)
End Qz1028.

Module Qz1029.
Import alist.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb4d Qzb39 Qzb2d Qzb38 Qzb24 Qzb4b Qz7b Qz3a5 Qz9b9 Qz973 Qz41a Qz63 Qz159 Qzb0e Qz443 Qz40 Qz3a9 Qz40b Qz35c Qz65 Qz410 Qz40f.
Import Parameters.
Import Qzb3c Qzb41 Qzb43 Qzb46 Qzb39 Qzb4c Qzb47 Qzb4b Qzb38 Qzb2d Qz9b9 Qzb24 Qz3a5 Qz35c Qz63 Qz336 Qz3a8 Qz973 Qz41a Qzb0e Qzb49 Qz3a3 Qz3a9 Qze0 Qz65.
Import alignment.
Import Qzb47 Qzb4b Qz5e6 Qz5e5.
Import Qz40f.
Import Qzb26 Qz3a6.
Import Qzb3f Qzb40 Qzb3b Qzb39 Qz63 Qzb3e Qz4e.
Import Qzb13 Qzb0f Qz3ab Qz332.
Import Qzb42 Qzb38 Qzb0e Qz65.
Import Qzb34 Qzb35 Qzb36 Qzb2a Qz935 Qz5e9 Qz3e9 Qz2b5 ProtectedGlobal.
Import Qzb33 Qz5df.
Import Qzb25 Qzaff Qzb21 Qz974 Qz916 Qz92b Qz9ab Qz9ac Qz9b1 Qz913 Qz911 Qz535.
Import Qz19 Qz336 Qzb4a Qzb45 Qz3a9 Qz3a5 Qz35c.
Import Qzb48 Qz2 Qz365.
Import Qz679.
Import Qzb49 Qz40 Qz2cb.
Import Qzb44 Qz7b Qz3a8 Qze0 Qz440 Qz425 Qz930 Qz378 Qz40b Qz3a2.
Import Qzb2b Qzb2d Qzb29 Qzb37 Qzb24 Qz443 Qz9b9 Qz973 Qz159 Qz41a Qz40c.
Import Qz8ad.
Import finite_map alist.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz91d Qz91f Qz5f2.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31b Qz31e.
Import Qz922 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz41a Qz378 Qz416 Qz414 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.

Import Qz426 Qz421 Qz440 Qzb0e.
Import Qz4f6 Qz3a5 Qz410.
Import Qzb13 Qzb12 Qz5e4 Qz8f.
Import Qzb29 Qzb2a Qz5e6 Qz5e5 Qz9b9 Qz9ac.
Import Qzb33 Qzb21 Qzaff Qzb25 Qz973 Qz378 Qz443 Qz5df Qz41a Qz40c Qz159.
Import panSem.
Import asm.
Import Qzbf1 Qzb44 Qz313 Qz679 Qz2ef.
Import Qzb24 Qz443 Qz5e5 Qz40d Qz9b9 Qz159 Qz63 Qz41a Qz440 Qz411 Qz43e Qz935.
Import Qzb4e Qzb4d Qzb4c Qzb47 Qzb40 Qzb41 Qzb42 Qzb43 Qzb37 Qzb35 Qzb26 Qzb4b Qzb49 Qzb48 Qzb4a Qzb45 Qzb38 Qzb13 Qzb29 Qzb12 Qzb2b Qzb36 Qz1025 Qzb2d Qz1026 Qzc1c Qzc1b.
Import Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz2b6.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qz7.
Import Qzaff Qz973 Qz378 Qz425.
Import Qz3 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51.
Import Qz154 Qz4f Qz67 Qz5 Qz68 Qz153.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qze6 Qz36e Qz2b5 ProtectedGlobal.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz3f2 Qz3ef Qz3f0 Qz3f1.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz40b Qz93 Qz40e Qz410 Qz3a8 Qz3a5 Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz406.
Import Qz411 Qz43e Qz442 Qz43f Qz43c.
Import Qz42b Qz433 Qz43b Qz39a.
Import Qz5e0 Qz5e3 Qz41c Qz421 Qz422 Qz426.
Import Qz5e4 Qz5e6 Qz5e5 Qz335 Qz334.
Import Qz4e Qz75 Qz3e9 Qz3a6 Qz40f Qz336 Qz87 Qz7b Qz2ef.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz18 Qz91d Qz91f Qz5f2 Qz8c.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz928 Qz92a Qz929 Qz44f Qz416 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz93f Qz91b Qz3b8 Qz913 Qzb3.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz969 Qz970.
Import Qz440.
Import Qz3a2 Qz4d Qz389 Qz1c6.
Import Qzb25 Qz5df.
Import Qzb21 Qzaff Qz973 Qz378 Qz443 Qz5ea Qzb12 Qz5e8 Qz414 Qz41a Qz40c Qz159 Qz9ac.
Import Base.
Import Qzaff Qz973 Qz378 Qz313 Qz1c5 Qz32a Qzbd0 Qz3 Qz5 Qz1.
Import Qzb25 Qz159 Qz5e9 Qz974 Qzb33 Qzb2a Qzbd1 Qz1027.
Import alignment.
Import Parameters SourceSemantics.
Import Qz1027 Qz1028 Qz90a Qz5eb Qzb21 Qzb22 Qzb23 Qzaff Qz3f7 Qz2f5 Qz440 Qzbd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Value footprints disjoint from every live node, under a heap ceiling. A nonempty value occupies the aligned words
   [byte_align ptr, value_end ptr len); value_end<=hp also rules out wrap. This replaces the split "values below h,
   nodes above h+16", which fails once mpt_set interleaves fresh value buffers with fresh nodes. *)
Definition value_end(ptr len:word64):N:=(w2n ptr+w2n len+7)/8*8.
Definition dv_range(hp:word64) kinds (live:word64->Prop)(ptr len:word64):Prop:=w2n len<=heapEnd /\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n sponge_frontier<=w2n(byte_align ptr) /\value_end ptr len<=w2n hp /\
forall n,live n ->value_end ptr len<=w2n n \/w2n n+trie_block_bytes(kinds n)<=w2n(byte_align ptr)).
Definition disjoint_values(hp:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=trie_value_cells kinds live;holds:=fun m=>forall n off,live n ->trie_value_offset(kinds n)=Some off ->
ordinaryDomain(n+n2w off)%w /\ordinaryDomain(n+n2w(off+8))%w /\dv_range hp kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A & B & V);split;[exact A|split;[exact B|]].
rewrite (W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma byte_align_w2n(p:word64):w2n(byte_align p)=w2n p/8*8.
Proof. unfold byte_align;rewrite w2n_align;reflexivity. Qed.
Lemma positive_length(len:word64):(n2w 0<+len)%w=true ->1<=w2n len.
Proof.
intros Pos;destruct(N.eq_dec(w2n len)0)as[Z|NZ];[|lia].
assert(E:len=n2w 0)by(rewrite <-(n2w_w2n len)at 1;now rewrite Z);subst len;discriminate Pos.
Qed.
(* The first word read lies inside the footprint. *)
Lemma value_end_first(ptr len:word64):(n2w 0<+len)%w=true ->w2n(byte_align ptr)+8<=value_end ptr len.
Proof.
intros Pos;pose proof(positive_length len Pos)as L;rewrite byte_align_w2n;unfold value_end.
assert(D:(w2n ptr+8)/8=w2n ptr/8+1)by(rewrite <-(N.div_add(w2n ptr)1 8)by discriminate;reflexivity).
assert(M:(w2n ptr+8)/8<=(w2n ptr+w2n len+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
nia.
Qed.
Lemma value_end_le(ptr len:word64)(w:N):w2n ptr+w2n len<=w ->w mod 8=0 ->value_end ptr len<=w.
Proof.
intros B Al;unfold value_end.
assert(K:w=w/8*8)by(pose proof(N.div_mod w 8 ltac:(discriminate));lia).
assert(Le:(w2n ptr+w2n len+7)/8<=(w+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
assert(E:(w+7)/8=w/8)by(rewrite K at 1;rewrite(N.div_add_l(w/8)8 7)by discriminate;change(7/8)with 0;lia).
lia.
Qed.
Lemma dv_raise hp hp' kinds live m:w2n hp<=w2n hp' ->holds(disjoint_values hp kinds live)m ->holds(disjoint_values hp' kinds live)m.
Proof.
intros G H n off In Eq;destruct(H n off In Eq)as(A & B & L & V);split;[exact A|split;[exact B|split;[exact L|]]].
intros Pos;destruct(V Pos)as(D & Sp & E & Dj);split;[exact D|split;[exact Sp|split;[lia|exact Dj]]].
Qed.
(* Compatibility: the decoded-witness split (values in [lo,hi], hi<=ws aligned, nodes at or above ws+40) is a sufficient case. *)


Lemma dv_leaf_input {F}(s:state 64 F) hp live kinds n:
mapped s ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(disjoint_values hp kinds live)(memory s) ->live n ->kinds n=leaf_block ->leaf_input s hp n.
Proof.
intros M (Room & _) Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[trie_block_bytes]in Room.
destruct(Graph n In)as(Tag & _);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w /\ordinaryDomain(n+n2w 56)%w /\dv_range hp kinds live(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd & Ld & Bound & First);change(w2n len<=heapEnd)in Bound.
destruct(first_at_from_domain s ptr len)as(f & Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[|exact Bound]]]]]]].
intro Pos;cbn[theWord]in First;destruct(First Pos)as(_ & _ & E & _);pose proof(value_end_first ptr len Pos);lia.
Qed.
Theorem dv_branch_input {F}(s:state 64 F) hp kinds live node:
mapped s ->w2n hp<=w2n heap_limit ->(forall n,live n ->w2n sponge_frontier+16<=w2n n) ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(disjoint_values hp kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->
live node ->kinds node=branch_block ->(forall i,i<16 ->slot_at(memory s)node i<>node) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
branch_input s node hp sponge_state_address sponge_pad_address.
Proof.
intros M Cap High (Fit & Apart) Graph Values Cache In K NotSelf (_ & _ & As & Ap & S & P).
destruct(Graph node In)as(Tag & Edges);rewrite K in Tag,Edges;cbn[stored_edges]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w /\ordinaryDomain(node+n2w 168)%w /\dv_range hp kinds live(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_ & _ & Length & Value).
assert(Geo:forall c,live c ->32<=trie_block_bytes(kinds c) /\w2n c+trie_block_bytes(kinds c)<=w2n hp /\w2n sponge_frontier+16<=w2n c)
by(intros c H;auto using trie_minimum_block).
destruct(Geo node In)as(_ & Size & Above);rewrite K in Size;cbn[trie_block_bytes]in Size.
pose proof(Cache node In)as(Al & _).
apply(branch_pool_input s (fun c=>live c /\c<>node) node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Above;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom & Spg & End & Disj);pose proof(value_end_first(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|]]].
destruct(Disj node In)as[E|E];[left;lia|right;rewrite K in E;cbn[trie_block_bytes]in E;exact E].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+ intros c (Ic & Ne);destruct(Geo c Ic)as(Min & FitC & Hi);destruct(Cache c Ic)as(_ & Dom & Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_ & _ & _ & Disj);pose proof(value_end_first(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
destruct(Disj c Ic)as[E|E];[left;lia|right;lia].
+ intros c d (Ic & _) (Id & _);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold disjoint_intervals;lia].
Qed.
(* The disjoint-value pool. *)
Definition dv_pool {F}(s:state 64 F)(hp:word64) live kinds:=
heap_ptr_at s hp /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\
(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\holds(disjoint_values hp kinds live)(memory s) /\
holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
Theorem dv_pool_begin {F}(s:state 64 F) hp live kinds node:
mapped s ->dv_pool s hp live kinds ->w2n hp<=w2n heap_limit ->live node ->memory s node<>panSem.Word(n2w 0) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->begin_input s node hp.
Proof.
intros M (H & Blocks & Graph & High & V & Cache & Edges) Cap In NonHash Layout.
pose proof(Edges node In)as Ed;destruct(kinds node)eqn:K.
- exfalso;apply NonHash;pose proof(proj1(Graph node In))as Tag;rewrite K in Tag.
destruct(memory s node)as[w];change(w=n2w 0)in Tag;now subst.
- left;exact(dv_leaf_input s hp live kinds node M Blocks Graph V In K).
- right;exists sponge_state_address,sponge_pad_address;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
rename Ed into E;destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(null_indexed_extension s node hp M ltac:(lia) Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+ exact(indexed_extension_input s sponge_frontier hp kinds live node c M(N.le_refl _)Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists sponge_state_address,sponge_pad_address;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size;lia.
+ exact(dv_branch_input s hp kinds live node M Cap High Blocks Graph V Cache In K Ed Layout).
Qed.
Theorem dv_pool_frame {F}(s t:state 64 F) hp next live kinds:
dv_pool s hp live kinds ->w2n hp<=w2n next ->heap_ptr_at t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->dv_pool t next live kinds.
Proof.
intros(H & Blocks & Graph & High & Values & Cache & Edges) Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Old;lia. }
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) G Graph).
- apply(dv_raise hp next kinds live _ Grow);apply(holds_local (disjoint_values hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
- apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+ intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
(* Publication keeps the pool: the finish call writes only the finished node's cache fields (8/16/24) and fresh heap, so
   graph, edge clauses and value pointers survive, the cached length of the finished node is bounded, and the value
   footprints stay below the (grown) ceiling. *)
Theorem dv_pool_finish {F}(s t:state 64 F) hp live kinds fr node:
mapped s ->dv_pool s hp live kinds ->w2n hp<=w2n heap_limit ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n heap_limit /\dv_pool t next live kinds.
Proof.
intros M (H & Blocks & Graph & High & Values & Cache & Edges) Cap In Layout Top Nd Data Run.
assert(Nodes:forall n,live n ->w2n sponge_frontier<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(walk_heap_monotone fill_finish_call s t hp None ltac:(vm_compute;reflexivity) M H Cap Run Logic.I)as(next & Next & Growth).
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->(node<>n \/(off<>8 /\off<>16)) ->off<>24 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O O24;exact(indexed_finish_cell s t hp live kinds fr node n off M H Blocks Graph Nodes In Nn Fit O O24 Layout Top Nd Data Run). }
assert(Frame:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & Nn & [->|E]).
- pose proof(Field n 0 Nn ltac:(pose proof(trie_minimum_block(kinds n));lia) ltac:(right;lia) ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in E;try contradiction.
+ subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[trie_block_bytes];lia) ltac:(right;lia) ltac:(lia)).
+ destruct E as(i & I & ->);exact(Field n (32+i*8) Nn ltac:(rewrite K;cbn[trie_block_bytes];lia) ltac:(right;lia) ltac:(lia)). }
exists next;split;[exact Growth|].
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) Frame Graph).
- apply(dv_raise hp next kinds live _ (proj1 Growth));apply(holds_local (disjoint_values hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & Nn & -> & Fit & K).
apply Field;[exact Nn|exact Fit| |];destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al & Dom & Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+ destruct(finish_call_packet s t fr node M Top Nd Data Run)as(buf & bytes & _ & Room & _ & Len & _).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n heap_limit)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+ pose proof(trie_minimum_block(kinds n))as Size.
rewrite(Field n 16 Nn ltac:(lia) (or_introl(not_eq_sym Ne)) ltac:(lia));exact Old.
- intros n Nn;pose proof(Edges n Nn)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
+ intros i I;unfold slot_at;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
(* Compatibility: the published witness split gives the disjoint-value pool. *)


Theorem dv_resume_frame {F}(s:state 64 F)(hp fp sp:word 64) fr node live kinds:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->dv_pool s hp live kinds ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
indexed_frame_data s fr node hp live kinds ->finish_data s fr node.
Proof.
intros M Ap Ord Pool In Layout Saved.
pose proof Pool as(_ & _ & Graph & _).
pose proof(frame_node_tag s fr node hp live kinds Graph In Saved)as NonHash.
pose proof(dv_pool_begin s hp live kinds node M Pool(proj1(proj2 Ord))In NonHash Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold indexed_frame_data in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply ready_finish_data;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];
destruct Input as[(v & len & f & TL & _)|(st & pad & St & Pad & [Ext|(_ & Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c & tag & len & TE & _);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End Qz1029.

Module Qz102a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee.
Import Qz2c2 Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb.
Import Qze1 Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e.
Import PlacedSites Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont.
Import Qzfca Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98.
Import Qzfbb Qzfbc Qz318 Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82.
Import Qze78 Qzfd6 Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d.
Import Qze77 CoreSites3 Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14.
Import Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018.
Import Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e.
Import Qz97d Qz101f Qz1020 Qz1021 Qz1022 Qz1023.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Lower-side soundness for ProvCheck's unchanged checker. Alongside okH (p+c<=H), a tracked
   pointer local is at least L. Allocation results enter at L when the heap pointer is above L. *)
Definition okLo {F}(L:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->L<=w2n p.
Definition okGLo {F}(L:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->L<=w2n p.

Lemma okLo_keep {F} L env pr(s u:state 64 F):okLo L env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okLo L(ck pr env)u.
Proof. intros O K x c p I Lk;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in Lk;exact(O x c p I' Lk). Qed.

Lemma ptr_low {F} H L env(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okLo L env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(pform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;pose proof(Ol _ _ _ I Lp)as Lo;rewrite Wa by lia;lia.
Qed.
Lemma gptr_low {F} H L stat(s:state 64 F) e n a:H<dimword 64 ->okG H stat s ->okGLo L stat s ->gptr_ok stat e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol P E;unfold gptr_ok in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(gform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;pose proof(Ol _ _ _ I Lp)as Lo;rewrite Wa by lia;lia.
Qed.
Lemma idx_low {F}(s:state 64 F) x i(p iv k a:word 64) b H L:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->w2n p+b*w2n k<=H ->L<=w2n p ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->L<=w2n a.
Proof.
intros Hd Lx Li Lt Room Lo E;destruct(mul_word_eval s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
Qed.
Lemma ptr2_low {F} stat H L env ix(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okLo L env s ->okIx ix s ->
okG H stat s ->okGLo L stat s ->ptr_ok2 stat env ix e n=true ->eval s e=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd O Ol Oi Og Ogl P E;apply orb_true_iff in P as[P|P];[|exact(gptr_low H L stat s e n a Hd Og Ogl P E)].
apply orb_true_iff in P as[P|P];[exact(ptr_low H L env s e n a Hd O Ol P E)|].
unfold iptr_ok in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(cmem_in _ _ _ Q2)as(r & Ir & Le).
pose proof(ipat_sound e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Ol _ _ _ Ir Lx)as Lo;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(idx_low s x i p iv k a bnd H L Hd Lx Li Lt ltac:(nia)Lo _).
destruct o;[left|right];exact E.
Qed.
Lemma decenv_low {F} stat H L env(s:state 64 F) x e0 val:H<dimword 64 ->okH H env s ->okLo L env s ->okG H stat s ->okGLo L stat s ->
eval s e0=Some val ->okLo L(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Ol Og Ogl Ev.
assert(Kp:okLo L(ck(neqv x)env)(set_var x val s))by(apply(okLo_keep L env _ s _ Ol);intros k K;apply set_var_key;exact(neqv_true x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(pform_sound s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(aget_in _ _ _ Ag)Lp)as Bd;pose proof(Ol _ _ _(aget_in _ _ _ Ag)Lp)as Lo.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(gform_sound s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(aget_in _ _ _ Ag)Lp)as Bd;pose proof(Ogl _ _ _(aget_in _ _ _ Ag)Lp)as Lo.
rewrite Wa by lia;lia.
Qed.
Theorem alloc_low {F}(x z:state 64 F) args b ls rt(nv:word 64) v L:code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\L<=w2n p.
Proof.
intros C(vs & A' & Lk & _)A(hp & Hp & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in Lk;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lk)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|exact Hle].
Qed.

Section BAct.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.
Lemma chk_step_band se env ix p(s:state 64 F) q u:lreach b e p s ->chk isW wreq spec inS stat se env ix p=true ->
okH H env s ->okLo L env s ->okIx ix s ->sok se s ->lchild p s q u ->
exists se' env' ix',chk isW wreq spec inS stat se' env' ix' q=true /\okH H env' u /\okLo L env' u /\okIx ix' u /\sok se' u.
Proof.
intros At A O Ol Oi So Lc;pose proof(lreach_code b e p s C At)as Cs.
destruct Lc;cbn[chk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|split;[|exact(sok_cons se s x sh val So(eq_sym H1))]]]].
+ exact(decenv_ok isW wreq spec inS stat H env s x e0 val Hd O(HG _ _ At)H0).
+ exact(decenv_low stat H L env s x e0 val Hd O Ol(HG _ _ At)(HGl _ _ At)H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
- exists se,env,ix;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split;[|split]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okLo_keep L env _ s u Ol);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ apply(okLo_keep L env _ s _ Ol);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !ck_idem;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
split;
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|split;[apply(okLo_keep L env _ s u Ol);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))]]] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okLo_keep L env _ s _ Ol);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|].
assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
assert(Six:okIx(ck(neqv key)ix)(set_var key val(set_locals(locals s)u))).
{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(KeepL:okLo L(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okLo_keep L env _ s _ Ol);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Sv:sok((key,sh)::se)(set_var key val(set_locals(locals s)u))).
{ lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact(conj Keep(conj KeepL(conj Six Sv)))].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact(conj Keep(conj KeepL(conj Six Sv)));destruct(cval a0)as[w|]eqn:Cw;[|exact(conj Keep(conj KeepL(conj Six Sv)))].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(cval_sound s a0 w Cw);reflexivity).
destruct(HA key sh _ q s At)as(hp & Hp & Lh & Hh).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(ex_intro _ hp(conj Hp Hh))Ev)as(pp & -> & Bd);
destruct(alloc_low s u _ body ls rt w(ValWord pp)L Cs En Ar'(ex_intro _ hp(conj Hp Lh))Ev)as(pq & Eq & Lq) end.
injection Eq as <-.
split;[|split;[|exact(conj Six Sv)]].
+ intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
+ intros x0 c0 p0[Eq|I];[|exact(KeepL x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;exact Lq.
Qed.
Theorem chk_sound_band se env ix q(u:state 64 F):chk isW wreq spec inS stat se env ix b=true ->okH H env e ->okLo L env e ->okIx ix e ->sok se e ->lreach b e q u ->
exists se' env' ix',chk isW wreq spec inS stat se' env' ix' q=true /\okH H env' u /\okLo L env' u /\okIx ix' u /\sok se' u.
Proof.
intros A O Ol Oi So R;induction R as[|p s q u R IH Lc];[exists se,env,ix;auto|].
destruct IH as(se' & env' & ix' & A' & O' & Ol' & Oi' & S');exact(chk_step_band se' env' ix' p s q u R A' O' Ol' Oi' S' Lc).
Qed.
End BAct.

Import Qz1029.
Section BEntry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma entry_low {F} L(s:state 64 F) f args bd ls rt:code s=guest_table ->entry_call s f args bd ls rt ->
fcheck isW wreq spec inS stat f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->L<=w2n a) ->
okLo L(env0 spec f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & Lk & _)Fc Sp;unfold lookup_code in Lk;rewrite C in Lk.
unfold fcheck,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate Lk].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in Lk;[injection Lk as <- <- <-|discriminate Lk].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck).
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x c p I Lx;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lx;rewrite(Look j x sh Nj)in Lx.
destruct(mmap_nth_rev _ _ _ j _ Av Lx)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
Qed.
Lemma scall_low {F} H L env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->
okH H env s ->okLo L env s ->okIx ix s ->okG H stat s ->okGLo L stat s ->
forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->L<=w2n a.
Proof.
intros Hd A Wf O Ol Oi Og Ogl j r x a I N E;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(_ & A).
rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(ptr2_low stat H L env ix s x r a Hd O Ol Oi Og Ogl P E).
Qed.
End BEntry.

Lemma misses_above(a dst:word 64) ws:w2n a+8<=w2n dst ->w2n dst+8*LENGTH ws<dimword 64 ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le Hi;cbn[misses_words];[exact I|].
cbn[LENGTH]in Hi;split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);
rewrite wadd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Lemma byte_above(a dst:word 64):w2n a+8<=w2n dst ->a<>byte_align dst.
Proof.
intros Le E;pose proof(byte_align_w2n dst)as Bw;rewrite<-E in Bw.
pose proof(N.div_mod(w2n dst)8 ltac:(lia))as Dm;pose proof(N.mod_lt(w2n dst)8 ltac:(lia))as Ml;lia.
Qed.

(* Whole-run band soundness over ProvCheck's checked activations. *)
Section BGlobal.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem act_sound_band b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->
exists se env ix,chk isW wreq spec inS stat se env ix q=true /\okH H env u /\okLo L env u /\okIx ix u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chk_sound_band isW wreq spec inS stat H L rb start C Hd HS _ _ _ se0 en0 [] q u Root Ro Rl(okIx_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start _ _ _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start _ _ _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGlall p s(reached_lreach rb start _ _ _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(callok_of isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
pose proof(act_reached isW rb start _ _ _ _ A)as Rp.
destruct(scall_site isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s Rp))as(Si & Bds).
pose proof(path_code _ _ C _ _ Rp)as Cs.
destruct(Qz1024.entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab & Ob & Sb).
pose proof(entry_low isW wreq spec inS stat L s f args bd ls rt Cs En(Fall f Si)
(scall_low isW wreq spec inS stat H L env ix f args s Hd Cok Wf Op Olp Oip(HGall p s Rp)(HGlall p s Rp)))as Olb.
refine(chk_sound_band isW wreq spec inS stat H L bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ _ [] q u Ab Ob Olb(okIx_nil _)Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGlall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
(* Checked raw stores land at or above L, so they miss every word below L. *)
Theorem act_store_misses_low b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,w2n a+8<=L ->misses_words a dst(flatten v).
Proof.
intros A K D V a La;destruct(act_sound_band _ _ _ _ A)as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(store_site isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V)as Up.
cbn[chk]in Ap;rewrite K in Ap;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate Ap].
pose proof(ptr2_low stat H L env ix s de(8*n)dst Hd Op Olp Oip(HGall _ _(act_reached isW rb start _ _ _ _ A))(HGlall _ _(act_reached isW rb start _ _ _ _ A))Ap D)as Lo.
apply misses_above;lia.
Qed.
Theorem act_byte_misses_low b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->
eval s de=Some(ValWord dst) ->forall a,w2n a+8<=L ->a<>byte_align dst.
Proof.
intros A D a La;destruct(act_sound_band _ _ _ _ A)as(se & env & ix & Ap & Op & Olp & Oip & Sp).
cbn[chk]in Ap.
pose proof(ptr2_low stat H L env ix s de 1 dst Hd Op Olp Oip(HGall _ _(act_reached isW rb start _ _ _ _ A))(HGlall _ _(act_reached isW rb start _ _ _ _ A))Ap D)as Lo.
apply byte_above;lia.
Qed.
End BGlobal.
End Qz102a.

Module Qz102b.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc08 Qzc06 Qz8c0 Qz673 Qzc09 Qz670 Qz4a.
Open Scope N_scope.

Lemma group_member_source_view {F}(s:state 64 F)hp r:
instance_ready s hp r ->source_view (table_address r)(table_bytes r)(instance_segments r)s.
Proof.
intros R.
assert(Head:instance_segments r(table_address r)88)by(left;auto).
pose proof(proj2(instance_span s hp r _ _ R Head))as Room.
destruct R as(Base & Width & Wide & Min & Al & An & Ao & End & [E|P]).
- destruct E as(Layout & Header & Empty).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _).
apply(empty_source_view s (table_address r)(table_bytes r)(instance_segments r));[pose proof(w2n_lt hp);lia|exact Count|].
exists(table_address r),88;split;[exact Head|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- destruct P as(pos & next & Live & Range & Twice).
eapply(allocated_source_view s (table_address r) _ _ _ (table_bytes r) (table_stride r) (table_lanes r) _ pos next _ Live (proj2 Range) Al eq_refl).
intros b len a Seg In;exists b,len;exact(conj Seg In).
Qed.
End Qz102b.

Module Qz102c.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached Qz1e.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")(table_address src).
Hypothesis Dst:has_word start(strlit "dst")(table_address dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:table_bytes src=table_bytes dst.
Hypothesis Unique:List.NoDup(map table_address(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition group_union_state (s:state 64 F):=exists h a,
heap_ptr_at s h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
instance_group s h owns(pre++replace_arrays dst a::post) /\
forall b n x,other_segments owns(pre++post)b n ->contained_word b n x ->memory s x=memory start x.
Lemma group_union_setter s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->group_union_state(state_frame s) ->group_union_state(state_frame t).
Proof.
intros At Run (h & a & H & A & (Low & Hi) & Group & Same).
change(instance_group s h owns(pre++replace_arrays dst a::post))in Group.
assert(Inside:List.In src(pre++replace_arrays dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(group_member_source_view s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(classified_union_operands initial start s (table_address src)(table_address dst) _ (proj1 M) Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
assert(ND:List.NoDup(map table_address(pre++replace_arrays dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
destruct(set_group_member s t h owns pre (replace_arrays dst a)post key value rv Group ND
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;exact Fit)
H A Hi (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) T K V Run)as(stop & new & P & Al & Span & Kept & Keep).
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem group_union_returns t rv:
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_group start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->group_union_state t.
Proof.
intros H A Hi G Run;apply(union_iteration_return start group_union_state (path_code _ _ (proj1 M) _ _ Root) group_union_setter t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|intros;reflexivity]]]].
Qed.
End Union.
End Qz102c.

Module Qz102d.
Import Base.
Import words.
Import lemmas.
Import Qzd5d Qz4a.
Open Scope N_scope.

Import Qz8b7.
Definition active_regions bs pl rows n log bo arr region tx:=
withdrawal_block_regions bs pl rows n log bo arr (builder_base region)(builder_end region tx).
Lemma active_key_region bs pl rows n log bo arr region tx buf:
builder_buffer_binding region buf ->w2n buf+64<=w2n tx ->
exists b len,active_regions bs pl rows n log bo arr region tx b len /\w2n b<=w2n buf /\w2n buf+64<=w2n b+len.
Proof.
intros Bind End;destruct(bound_key_region region tx buf Bind End)as(L & H).
exists(builder_base region),(w2n(builder_end region tx)-w2n(builder_base region));split;[|lia].
unfold active_regions,withdrawal_block_regions;tauto.
Qed.
End Qz102d.

Module Qz102e.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Definition active_record_cells (bs tx:word 64)(members:list table_instance)(x:word 64):=
contained_word bs 80 x \/contained_word tx 72 x \/exists r b len,List.In r members /\instance_segments r b len /\contained_word b len x.
Lemma active_sparse_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall old fresh,List.Forall2(represents_block_row en bs) (block_rows++[account_index_table]) old -> List.Forall2(represents_block_row en tx) tx_rows fresh ->
instance_group en hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall x,active_record_cells bs tx (old++fresh)x ->memory last x=memory en x) ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Old old fresh Block Tx Gr).
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End Qz102e.

Module Qz102f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Qz102e Qz102d.
Definition scoped_transaction_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
let owns:=plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx in
exists hp old fresh,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\w2n bs+80<=w2n tx /\w2n tx+72<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.NoDup(map table_address(old++fresh)) /\instance_group s hp owns(old++fresh) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
End Qz102f.

Module Qz1030.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz102f Qz102d.
Definition scoped_transaction_key_words {F}(s:state 64 F)bs pl rows n bo arr tx log builder key width:=
forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall x,query_words key width x ->exists r b len,List.In r fresh /\instance_segments r b len /\contained_word b len x.
Theorem scoped_block_peer_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder br dst key value ret:
let owns:=plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx in
mapped s ->scoped_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size br<=dimword 64 ->scoped_transaction_key_words s bs pl rows n bo arr tx log builder key(record_key_size br) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
scoped_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros owns M (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin D Dest K V Fit Query Run.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
rewrite D in Dptr;injection Dptr as Di.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
specialize(Query hp old fresh Block Tx Group).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(set_group_member s t hp owns pre item (post++fresh) key value ret Group Unique Bounds
ltac:(rewrite Dsize;intros x Q;destruct(Query x Q)as(r & b & len & R & Seg & Cell);exists b,len;split;[right;exists r;split;[apply in_or_app;right;apply in_or_app;right;exact R|exact Seg]|exact Cell])
ltac:(now rewrite Dsize) H Al Limit M ltac:(congruence) K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec & <- & Member).
destruct(row_binding_member s tx _ _ spec Tx Member)as(xs & peer & ys & Seq & ((_ & Slot) & _)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:instance_segments peer(table_address peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(instance_span s hp peer _ _ (proj1(proj1 Group peer Inside)) Seg))as B.
unfold gas_cell;apply(Keep (table_address peer)88);[right;exists peer;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n heap_limit)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(replaced_binding_list pre item (post++fresh) a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Definition transaction_key_words {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
scoped_transaction_key_words s bs pl rows n bo arr tx log builder.
Theorem active_block_peer_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder br dst key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size br<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder key(record_key_size br) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24.
Proof. exact(scoped_block_peer_set s t bs pl rows n bo arr tx log builder br dst key value ret). Qed.
End Qz1030.

Module Qz1031.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).


Definition merge_helpers:=Eval vm_compute in grow_preparation 18 [strlit "htab_union_into";strlit "htab_new";strlit "htab_get";strlit "htab_item";strlit "htab_set"].
Definition merge_helper f:=existsb(fun k=>bool_decide(f=k))merge_helpers.
Definition after_outer:=match declaration_named(strlit "bouter")body with Some(Dec _ _ _ q)=>q|_=>Skip end.
End Qz1031.

Module Qz1032.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz1031 Qz67c Qz184 Qzd6e Qz8c Qz4f9.
Definition withdrawal_empty_outer {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
leaf_table_slot s ts 32 tab /\gas_cell s tab 24=Word(n2w 0).


Definition field_load name off:exp 64:=panLang.Load One(panLang.Op asm.Add[Var Global(strlit name);panLang.Const(n2w off)]).
Lemma field_load_value {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->leaf_table_slot s base off tab ->eval s(field_load name off)=Some(ValWord tab).
Proof. intros G(D & V);cbn[field_load eval extra.OPT_MMAP];rewrite G;change(mem_load One (base+(n2w off+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold gas_cell in V;now rewrite V|contradiction]. Qed.
Definition outer_stage:=Dec(strlit "outer")One(field_load "ts" 32)
(Dec(strlit "bouter")One(field_load "bs" 32) after_outer).
Definition outer_lookup_site(p:prog 64):=match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_get" /\k=strlit "bouter")
|panLang.Call _ f [Var Local k;_]=>bool_decide(f=strlit "htab_union_into" /\k=strlit "binner")
|_=>false end.


Section Selected.
Variable site:prog 64.
Hypothesis selected:outer_lookup_site site=true.






End Selected.
End Qz1032.

Module Qz1033.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz1031 Qz67c Qz184 Qzd6e Qz8c Qz4f9.
Import Qz1032 Qz64e Qz629 Qz8f Qz4f5 Qz890.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).




Import Qz4d Qz1c6 Qz4a Qz54.
Lemma empty_outer_tail_frame {F}(s t:state 64 F)rv:withdrawal_empty_outer s ->evaluate(outer_stage,s)=(Some(panSem.Return rv),t) ->state_frame t=state_frame s.
Proof.
intros(ts & tab & Ts & Slot & Count) Run;unfold outer_stage in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & A & ->);rewrite(field_load_value _ "ts" ts 32 tab Ts Slot)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(b & u1 & _ & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cap & u2 & LoadedValue & D & ->).
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with has_word ?st _ _=>change(mem_load One (tab+(n2w 24+n2w 0))%w (memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(ix & last & [= <-] & Loop & ->).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
rewrite(evaluate_eqn(While _ _))in Loop;cbn[evaluate_body eval set_var set_locals locals]in Loop;rewrite !FLOOKUP_UPDATE in Loop.
cbn [negb] in Loop;rewrite evaluate_eqn in Loop;injection Loop as _ <-;reflexivity.
Qed.
End Qz1033.

Module Qz1034.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzdcf Qzd6f Qzd6e Qzc09 Qz3 Qz1 Qz18 Qz1e Qz159 Qz4f Qzd5b Qzc08 Qz670 Qz378 Qz6a5.
Open Scope N_scope.
Theorem withdrawal_set_frames_owned {F}(s t:state 64 F)bo arr idx w dest key val ret hp a d e (owns:word 64->N->Prop):
mapped s ->withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->
instance_group s hp owns(withdrawal_table_list w a d e) ->
(forall b n,withdrawal_owned w bo arr b n ->owns b n) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop a' d' e',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(withdrawal_table_list w a' d' e') /\
(forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell).
Proof.
intros M State Hp Group RowIncluded Bounds Select Low Before T K V Run.
destruct State as(old & aa & dd & ee & P & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as <-.
pose proof(withdrawal_key_segment w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=address_table dest a \/target=address_table dest d \/target=address_table dest e ->
(forall q,List.In q others ->table_address target<>table_address q) ->
(forall q,List.In q(target::others) ->List.In q(withdrawal_table_list w a d e)) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(replace_arrays target new::others) /\(forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell)).
{ intros target others Which Diff Included.
assert(Group':instance_group s hp owns(target::others))by(exact(same_table_members _ _ _ _ _ Included Group)).
assert(Addr:table_address target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:table_bytes target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(insert_in_table_group s t hp owns target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b & n & O & C);exists b,n;split;[left;exact(RowIncluded _ _ O)|exact C])
ltac:(rewrite Bytes;exact Span) Hp Al Fit M ltac:(rewrite Addr;exact T) K V Run)
as(stop & new & H & A & R & Gr & Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Owned C;apply(Frame b n cell);[left;exact Owned|exact C]. }
Ltac withdrawal_suffix_diff:=intros q [<-|[<-|[]]] Eq;apply(f_equal w2n)in Eq;cbn[address_table table_address]in Eq;lia.
Ltac suffix_members:=intros q;cbn[withdrawal_table_list List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work (address_table(w_bt w)a)[address_table(w_rd w)d;address_table(w_wr w)e](or_introl eq_refl)ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,new,d,e;auto 8.
- destruct(Work (address_table(w_rd w)d)[address_table(w_bt w)a;address_table(w_wr w)e](or_intror(or_introl eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,a,new,e;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply same_table_members;[|exact G];suffix_members.
- destruct(Work (address_table(w_wr w)e)[address_table(w_bt w)a;address_table(w_rd w)d](or_intror(or_intror eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop & new & H & A & Span' & G & W).
exists stop,a,d,new;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply same_table_members;[|exact G];suffix_members.
Qed.
End Qz1034.

Module Qz1035.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qze97 Qzc08 Qzc06 Qze96 Qz189 Qz16b Qz184 Qzd4 Qz4a.
Open Scope N_scope.

Lemma contents_identify_arrays {F}(s:state 64 F) h1 h2 tab key1 key2 stride1 stride2 a1 a2:
reusable_table_contents s h1 tab key1 stride1 a1 ->reusable_table_contents s h2 tab key2 stride2 a2 ->a1=a2.
Proof.
destruct a1 as[k1 n1 o1 half1],a2 as[k2 n2 o2 half2].
intros(_ & _ & _ & _ & E1 & pos1 & next1 & live1 & slots1 & L1 & H1 & _)
(_ & _ & _ & _ & E2 & pos2 & next2 & live2 & slots2 & L2 & H2 & _).
cbn[array_capacity array_keys array_nodes array_order array_half] in *.
destruct L1 as(_ & _ & _ & _ & _ & _ & _ & (_ & K1) & (_ & N1) & _ & (_ & O1)).
destruct L2 as(_ & _ & _ & _ & _ & _ & _ & (_ & K2) & (_ & N2) & _ & (_ & O2)).
pose proof(proj2(H1 80 _ (or_intror(or_intror(or_introl eq_refl)))))as C1.
pose proof(proj2(H2 80 _ (or_intror(or_intror(or_introl eq_refl)))))as C2.
rewrite C1 in C2;injection C2 as Eq.
change ((2*half1) mod dimword 64=(2*half2) mod dimword 64)in Eq.
change(w2n o1+(2*half1+1)*8<=w2n h1)in E1;change(w2n o2+(2*half2+1)*8<=w2n h2)in E2.
rewrite !N.mod_small in Eq by(first [pose proof(w2n_lt h1);lia|pose proof(w2n_lt h2);lia]).
assert(half1=half2)by lia;congruence.
Qed.
End Qz1035.

Module Qz1036.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd6d Qzc01 Qzd57 Qzd52 Qzd4f Qzcd0 Qz6a5 Qz8c5 Qz8cb Qzc09 Qz6a6 Qzbfe Qz184 Qzd4 Qzc06 Qzc08 Qze96 Qze97 Qz1035 Qz4f Qz378 Qz44f.
Open Scope N_scope.
Lemma initial_withdrawal_suffix_group {F}(s:state 64 F)buf log bs bt bo arr ts hp:
owned_block_read_layout s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(heap_next ts(n2w 72))=w2n ts+72 ->records_in_order s ts(heap_next ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,leaf_table_slot s ts 8 rd /\leaf_table_slot s ts 16 wr /\leaf_table_slot s ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
exists suffix, w2n wr+88<=w2n suffix /\w2n suffix<=w2n storage /\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot s ts(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell s tab 24=Word(n2w 0)) /\
instance_group s hp(fun b n=>withdrawal_regions buf log bs bo arr ts storage b n \/ (b=suffix /\n=w2n hp-w2n suffix))[address_table bt a;address_table rd d;address_table wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct(initial_withdrawal_group s buf log bs bt bo arr ts hp Block Key Log Out Buf Step Rows)as(rd & wr & storage & a & d & e & Read & Write & Slot & Lr & Lw & Ls & End & (Items & Pairs)).
pose proof Block as(_ & _ & Floor & OldGap & OldEnd & _).
change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Rows as(rd' & endr & Rlo & (Rslot & Rsize & Rt) & Rtop & wr' & endw & Wlo & (Wslot & Wsize & Wt) & Wtop & More).
destruct Read as(Rdom & Rword);destruct Write as(Wdom & Wword).
destruct Rslot as(_ & RA);destruct Wslot as(_ & WA).
change(gas_cell s ts 8=Word rd')in RA;change(gas_cell s ts 16=Word wr')in WA.
rewrite Rword in RA;injection RA as <-;rewrite Wword in WA;injection WA as <-.
assert(Span:forall tab h rr aa aa',instance_ready s h(address_table tab aa') ->instance_ready s hp(address_table tab aa) ->instance_segments(address_table tab aa)rr=instance_segments(address_table tab aa')rr).
{ intros tab h rr aa aa' (B1 & W1 & L1 & C1)(B2 & W2 & L2 & C2).
assert(Eq:aa=aa')by(eapply contents_identify_arrays;[apply fresh_contents_reusable;exact C2|apply fresh_contents_reusable;exact C1]).
now subst. }
destruct(block_address_instance _ _ _ _ _ Block)as(ab & BR & _).
destruct(initial_address_instance _ _ _ _ Rt ltac:(unfold sourceBase;lia))as(ar & RR & _).
destruct(initial_address_instance _ _ _ _ Wt ltac:(unfold sourceBase;lia))as(aw & WR & _).
assert(Later:forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot s ts(record_offset row)tab /\w2n endw<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell s tab 24=Word(n2w 0)).
{ intros row In;destruct(ordered_row_member _ _ _ _ _ row In More)as(tab & end_ & Lo & (Place & Size & ks & ns & ord & half & Layout & _) & Hi).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _);exists tab;split;[exact Place|split;[exact Lo|split;[lia|exact Count]]]. }
assert(Suf:w2n endw<=w2n storage).
{ set(row:=Build_record_table 32 20 24 8).
destruct(Later row ltac:(unfold row;cbn[tx_rows List.tl List.In];tauto))as(x & (_ & X) & Le & _).
change(gas_cell s ts 32=Word x)in X;rewrite(proj2 Slot)in X;injection X as <-;exact Le. }
exists rd,wr,storage,a,d,e;split;[exact(conj Rdom Rword)|split;[exact(conj Wdom Wword)|split;[exact Slot|split;[exact Lr|split;[exact Lw|split;[exact Ls|split;[exact End|]]]]]]].
exists endw;split;[lia|split;[exact Suf|split;[exact Later|]]].
split;[|exact Pairs];intros q In;destruct(Items q In)as(Ready & Apart).
split;[exact Ready|intros b n c k [Owned|(-> & ->)] Seg;[exact(Apart _ _ _ _ Owned Seg)|right]].
destruct In as[<-|[<-|[<-|[]]]];
first[rewrite(Span _ _ _ _ _ BR Ready)in Seg;pose proof(instance_span _ _ _ _ _ BR Seg);lia
|rewrite(Span _ _ _ _ _ RR Ready)in Seg;pose proof(instance_span _ _ _ _ _ RR Seg);lia
|rewrite(Span _ _ _ _ _ WR Ready)in Seg;pose proof(instance_span _ _ _ _ _ WR Seg);lia].
Qed.
End Qz1036.

Module Qz1037.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd6d Qzc01 Qzd57 Qzd52 Qzd4f Qzcd0 Qz6a5 Qz8c5 Qz8cb Qzc09 Qz6a6 Qzbfe Qz184 Qzd4 Qzc06 Qzc08 Qze96 Qze97 Qz1035 Qz4f Qz378 Qz44f.
Open Scope N_scope.
Import Qz1036 Qzd6e Qz8c7 Qz1e Qz18 Qz5 Qz81 Qz5d5 Qzce1 Qzd6c Qz159 Qz31b Qzce0 Qz6ac.
Lemma initialized_withdrawal_suffix {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
exists hp buf log bs bt ts,FLOOKUP(globals s)sk_key=Some(ValWord buf) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot t bs 72 bt /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\heap_ptr_at t hp /\
exists rd wr storage a d e,leaf_table_slot t ts 8 rd /\leaf_table_slot t ts 16 wr /\leaf_table_slot t ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
exists suffix, w2n wr+88<=w2n suffix /\w2n suffix<=w2n storage /\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,leaf_table_slot t ts(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n hp /\gas_cell t tab 24=Word(n2w 0)) /\
instance_group t hp(fun b n=>withdrawal_regions buf log bs bo arr ts storage b n \/ (b=suffix /\n=w2n hp-w2n suffix))[address_table bt a;address_table rd d;address_table wr e].
Proof.
intros M B At U P Cut Run S;destruct S as(hp & buf & log & bs & bt & H & Sk & J & Cap & Low & Key & Past & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
pose proof(prefix_keeps_owned_block s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_ & _ & (h & Ph & Fit & Hi) & _);rewrite H in Ph;injection Ph as <-.
exists stop,buf,log,bs,bt,hp;split;[exact Sk|split;[exact J|split;[exact(proj1 Old)|split;[exact(proj1(proj2 Old))|split;[exact Ts|split;[exact Q|]]]]]].
exact(initial_withdrawal_suffix_group t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New).
Qed.
End Qz1037.

Module Qz1038.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzdcf Qzd6f Qzd6e Qzc09 Qz3 Qz1 Qz18 Qz1e Qz159 Qz4f Qzd5b Qzc08 Qz670 Qz378 Qz6a5.
Open Scope N_scope.
Import Qz1034 Qz1037 Qzd6d Qz8c5 Qzd4 Qz184 Qz4a.
Definition passive_withdrawal_rows {F}(s:state 64 F)tx (suffix stop:word 64):=forall row,List.In row(List.tl(List.tl tx_rows)) ->
exists tab,leaf_table_slot s tx(record_offset row)tab /\w2n suffix<=w2n tab /\w2n tab+88<=w2n(stop:word 64) /\gas_cell s tab 24=Word(n2w 0).
Definition passive_withdrawal_regions w bo arr (suffix stop:word 64) b n:=
withdrawal_owned w bo arr b n \/(b=suffix /\n=w2n stop-w2n suffix).
Definition passive_withdrawal_state {F}(s:state 64 F) w bo arr (suffix stop:word 64):=
w2n(w_ts w)+72<=w2n suffix /\88<=w2n suffix /\w2n suffix+88<=w2n stop /\passive_withdrawal_rows s(w_ts w)suffix stop /\
exists hp a d e,heap_ptr_at s hp /\w2n stop<=w2n hp /\
instance_group s hp(passive_withdrawal_regions w bo arr suffix stop)(withdrawal_table_list w a d e).
Lemma passive_rows_frame {F}(s t:state 64 F)w suffix stop:
passive_withdrawal_rows s(w_ts w)suffix stop ->w2n(w_ts w)+72<dimword 64 ->memaddrs t=memaddrs s ->
(forall b n cell,((b=w_ts w /\n=72) \/ (b=suffix /\n=w2n stop-w2n suffix)) ->contained_word b n cell ->memory t cell=memory s cell) ->
passive_withdrawal_rows t(w_ts w)suffix stop.
Proof.
intros Rows Fit Domain Frame row In;destruct(Rows row In)as(tab & (D & W) & Lo & Hi & Count).
assert(Off:record_offset row+8<=72)by(cbn[tx_rows List.tl List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];lia).
assert(Ptr:gas_cell t(w_ts w)(record_offset row)=gas_cell s(w_ts w)(record_offset row)).
{ unfold gas_cell;apply(Frame(w_ts w)72);[left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
assert(C:gas_cell t tab 24=gas_cell s tab 24).
{ unfold gas_cell;apply(Frame suffix(w2n stop-w2n suffix));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia]. }
exists tab;split;[split;[rewrite Domain;exact D|now rewrite Ptr]|exact(conj Lo(conj Hi(eq_trans C Count)))].
Qed.
Theorem withdrawal_set_passive_rows {F}(s t:state 64 F)bo arr idx w suffix stop dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->passive_withdrawal_state s w bo arr suffix stop ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M State (Order & Low & Room & Rows & hp & a & d & e & H & Top & Group) Select L Bound T K V Run.
pose proof(withdrawal_set_bounds s bo arr idx w hp State H)as Size.
set(owns:=passive_withdrawal_regions w bo arr suffix stop)in *.
assert(Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n [Old|(-> & ->)];[exact(Size _ _ Old)|lia]).
destruct(withdrawal_set_frames_owned s t bo arr idx w dest key val ret hp a d e owns M State H Group ltac:(intros;left;assumption) Bounds Select L Bound T K V Run)
as(next & a' & d' & e' & N & Al & Span & G & Fm).
assert(End:w2n(w_ts w)+72<dimword 64).
{ destruct(Size (w_ts w) 72 ltac:(apply header_segment_owned;unfold header_segment;auto));pose proof(w2n_lt hp);lia. }
split;[exact Order|split;[exact Low|split;[exact Room|split;[|]]]].
- apply(passive_rows_frame s t w suffix stop Rows End (proj1(evaluate_invariants _ _ _ _ Run))).
intros b n x Sel C;apply(Fm b n x);[destruct Sel as[(-> & ->)|Suf];[left;apply header_segment_owned;unfold header_segment;auto|right;exact Suf]|exact C].
-
exists next,a',d',e';split;[exact N|split;[lia|exact G]].
Qed.
End Qz1038.

Module Qz1039.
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
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz1031 Qz67c Qz184 Qzd6e Qz8c Qz4f9.
Import Qz1032 Qz64e Qz629 Qz8f Qz4f5 Qz890.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1033 Qz1038 Qz6a5 Qz8c5 Qzd6e Qz670 Qz4a Qz1c6 Qz8f Qz17c.
Definition union_field_call off:=panLang.Call(Some(None,None))(strlit "htab_union_into")[field_load "bs" off;field_load "ts" off].
End Qz1039.

Module Qz103a.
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
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz1031 Qz67c Qz184 Qzd6e Qz8c Qz4f9.
Import Qz1032 Qz64e Qz629 Qz8f Qz4f5 Qz890.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1033 Qz1038 Qz6a5 Qz8c5 Qz670 Qz4a Qz1c6 Qz8f Qz17c.
Import Qz1039 Qzd6e.
Definition pinned_sources {F}(s:state 64 F)(ts:word 64)(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->leaf_table_slot s ts off tab /\gas_cell s tab 24=Word(n2w 0).
Definition pinned_word (ts cell:word 64)(pins:list(N*word 64))(a:word 64):=
a=cell \/ a=(ts+n2w 16)%w \/ exists off tab,List.In(off,tab)pins /\(a=(ts+n2w off)%w \/a=(tab+n2w 24)%w).
Lemma pinned_sources_frame {F}(s t:state 64 F)ts cell pins:
pinned_sources s ts pins ->memaddrs t=memaddrs s ->
(forall a,pinned_word ts cell pins a ->memory t a=memory s a) ->pinned_sources t ts pins.
Proof.
intros Rows D Keep off tab In;destruct(Rows off tab In)as((Dom & Slot) & Zero).
assert(Ptr:pinned_word ts cell pins (ts+n2w off)%w)by(right;right;exists off,tab;auto).
assert(Count:pinned_word ts cell pins (tab+n2w 24)%w)by(right;right;exists off,tab;auto).
split;[split;[now rewrite D|unfold gas_cell in *;now rewrite Keep by exact Ptr]|unfold gas_cell in *;now rewrite Keep by exact Count].
Qed.
Definition withdrawal_code_read_pins {F}(s:state 64 F) w suffix stop:
passive_withdrawal_rows s(w_ts w)suffix stop ->exists pins,map fst pins=[24;32;48] /\pinned_sources s(w_ts w)pins.
Proof.
intros Rows.
destruct(Rows (Build_record_table 24 52 56 32) ltac:(cbn[tx_rows List.tl List.In];tauto))as(x & A & _ & _ & B).
destruct(Rows (Build_record_table 32 20 24 8) ltac:(cbn[tx_rows List.tl List.In];tauto))as(y & C & _ & _ & D).
destruct(Rows (Build_record_table 48 32 32 8) ltac:(cbn[tx_rows List.tl List.In];tauto))as(z & E & _ & _ & G).
exists[(24,x);(32,y);(48,z)];split;[reflexivity|intros off tab [[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];auto].
Qed.
End Qz103a.

Module Qz103b.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qzc09 Qz6a5 Qzc08 Qz378 Qzc0c Qzc06 Qz6a4 Qzd60.
Import lemmas.
Import Parameters.
Import Qz103a.
Definition pinned_transaction_rows(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off(map record_offset tx_rows).

Lemma transaction_offset_room off:List.In off(map record_offset tx_rows) ->off+8<=72.
Proof.
cbn[tx_rows map record_offset List.In];intro H.
repeat(destruct H as[<-|H];[lia|]);contradiction.
Qed.

Lemma withdrawal_pinned_transaction_rows pins:
map fst pins=[24;32;48] ->pinned_transaction_rows pins.
Proof.
intros Off off tab In.
assert(H:List.In off [24;32;48])by(rewrite <-Off;exact(in_map fst pins (off,tab) In)).
destruct H as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma pinned_heap_interval_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder hp cell pins:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs<=w2n tx ->pinned_transaction_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall a,pinned_word tx cell pins a ->w2n cell<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(h & old & fresh & H & A & Hi & BsFit & TxFit & Bs & Ts & B & T & Unique & Gr & Bounds)
Ptr Low High Order Offsets Slots a Pin.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct Pin as[->|[->|(off & tab & Pin & Sel)]];[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
pose proof(Offsets off tab Pin)as Row.
pose proof(transaction_offset_room off Row)as Off.
destruct Sel as[->| ->];[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
apply in_map_iff in Row as(spec & <- & Member).
destruct(row_binding_member en tx _ _ spec T Member)as(pre & peer & post & Eq & (_ & Field) & _).
rewrite(Slots _ _ Pin)in Field;injection Field as Addr.
assert(I:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer I)as(Ready & Apart).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
pose proof(proj2(instance_span en hp peer _ _ Ready Head))as Bound.
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx (n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
specialize(Apart _ _ _ _ Prefix Head);unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Base;rewrite <-Addr in *;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
assert(88<=sourceBase)by(vm_compute;discriminate);lia.
Qed.
End Qz103b.

Module Qz103c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz103b.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Theorem block_mark_from_peer_for_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr cell pins ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->pinned_sources s tx pins ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Floor Before Offsets Pins Addr Fit Query Run.
pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(active_block_peer_set en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Me Ge Member Se T K V Fit Q Body)as(New & Words & Counts).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros a Own;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;change(memory fin a=memory en a).
destruct Own as[->|[->|(off & tab & I & [->| ->])]].
- apply(Words(n2w 88)(w2n bs+80-88));[left;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- apply(Words tx 72);[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- pose proof(transaction_offset_room off(Offsets off tab I))as FitOff.
apply(Words tx 72);[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(Counts off tab);[exact(Offsets off tab I)|].
change(gas_cell(state_frame en)tx off=Word tab);rewrite Entry;exact(proj2(proj1(Pins off tab I))).
Qed.
End Qz103c.

Module Qz103d.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition remove_last:=Op Sub [loc "n";Const(n2w 1)].
Definition remove_slot i:=Op Add[loc "p";Panop Mul[i;loc "esz"]].
Definition shuffle_last:=If(Cmp NotEqual(loc "i")remove_last)
(copy_call(remove_slot(loc "i"))(remove_slot remove_last)(loc "esz")) Skip.
Definition shorten_list:=Store(Op Add[loc "l";Const(n2w 8)])remove_last.
Definition remove_match:=Seq shuffle_last(Seq shorten_list(panLang.Return(Const(n2w 0)))).
Lemma shuffle_last_frame {F}(s t:state 64 F) data i n width:
code s=guest_table ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(shuffle_last,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t (w2n data)(n*width).
Proof.
intros C P I W Less Pos Small Fit E.
unfold shuffle_last in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s(Cmp NotEqual(loc "i")remove_last))as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|rewrite(evaluate_eqn Skip)in E;injection E as <-;split;[reflexivity|intros a _;reflexivity]].
assert(D:eval s(remove_slot(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ unfold remove_slot;cbn [eval extra.OPT_MMAP loc];rewrite P,I,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(End:(i+1)*width<=n*width)by(apply N.mul_le_mono_r;lia).
assert(Addr:w2n(data+n2w(i*width))%w=w2n data+i*width)by(apply frame_slot_offset;nia).
destruct(copy_call_range s t (remove_slot(loc "i")) (remove_slot remove_last) (loc "esz") _ width C D W Small ltac:(rewrite Addr;nia) E)as(L & Writes).
split;[exact L|intros a [Before|After];apply Writes;rewrite Addr;[left|right];nia].
Qed.
Theorem remove_match_frame {F}(s t:state 64 F) l data i n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(remove_match,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L P I Nn W Less Pos Small Fit E a NotHeader Outside.
destruct(returning_sequence shuffle_last _ s t ret eq_refl E)as(u & Move & Tail).
destruct(shuffle_last_frame s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(returning_sequence shorten_list _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u remove_last=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold remove_last;cbn [eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(stored_word u z _ _ _ _ A V Store)as(_ & _ & Other).
change(memory z a=memory s a);rewrite Other by exact NotHeader;exact(Frame a Outside).
Qed.
End Qz103d.

Module Qz103e.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Definition row_matches:=Cmp Equal(panLang.Load One(remove_slot(loc "i")))(loc "idx").
Definition remove_step:=Seq(If row_matches remove_match Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition remove_guard:=Cmp Less(loc "i")(loc "n").
Lemma remove_match_exit {F}(s t:state 64 F) r:evaluate(remove_match,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold remove_match;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(shuffle_last,s))as[[z|]u]eqn:A.
- intros [= <- <-];pose proof(falls_through_sound shuffle_last eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(shorten_list,u))as[[z|]v]eqn:B.
+ intros [= <- <-];pose proof(falls_through_sound shorten_list eq_refl _ _ _ B)as E;destruct z;simpl in *;auto.
+ rewrite evaluate_eqn;cbn [evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma remove_step_cases {F}(s t:state 64 F)i r:has_word s(strlit "i")(n2w i) ->evaluate(remove_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(remove_match,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold remove_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s row_matches)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(remove_match,s))as[[res|]u]eqn:R in E;[|contradiction(remove_match_exit _ _ _ R)].
injection E as <- <-;pose proof(remove_match_exit _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem remove_loop_frame {F}(l data:word 64)n width a:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->
forall i(s t:state 64 F)r,i<=n ->code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(While remove_guard remove_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Pos Small Fit Head Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(remove_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(remove_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(remove_match_frame (dec_clock s)u l data i n width);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.

Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Lemma returning_list_field {F}(s:state 64 F)l off value v:
has_word s(strlit "l")l ->gas_cell s l off=panSem.Word value ->
eval s(header_load(strlit "l")off)=Some v ->v=ValWord value.
Proof.
intros L H E;destruct(scalar_load_word _ _ _ E)as(w & ->).
destruct(local_field_pointer s _ _ w E)as(p & P & Cell);unfold has_word in P;rewrite L in P;injection P as <-;congruence.
Qed.
Theorem builder_remove_list_frame {F}(s t:state 64 F)l data n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L W D Nn Pos Small Fit E a Head Away.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w n) count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard remove_step)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard remove_step,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->memory u a=memory s a).
{ intros q r Run Flow;apply(remove_loop_frame l data n width a Pos Small Fit Head Away 0 start q r ltac:(lia) C);try assumption;
unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard remove_step,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;apply(H q _ R);auto.
Qed.
End Qz103e.

Module Qz103f.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Definition list_growth:=match function_body guestFn_lst_push with
|Dec _ _ _ (Dec _ _ _ (Seq (If _ yes _) _))=>yes|_=>panLang.Skip end.
Local Lemma split_normal {F} p q (s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto]. Qed.

Theorem growing_log_storage {F}(s t:state 64 F) l hp count:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "esz")(n2w 8) ->has_word s(strlit "cap")(n2w count) ->
has_word s(strlit "n")(n2w count) ->has_word s(strlit "l")l ->
evaluate(list_growth,s)=(None,t) ->
gas_cell t l 0=panSem.Word hp /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(8*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w 8:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(8*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by lia.
destruct(split_normal _ _ _ _ Tail)as(u & Copy & Stores);destruct(split_normal _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:has_word b(strlit "np")hp /\has_word b(strlit "esz")(n2w 8) /\has_word b(strlit "n")(n2w count) /\has_word b(strlit "cap")(n2w count) /\has_word b(strlit "l")l)by(unfold has_word;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _ [?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(8*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w 8:word 64)*n2w count)%w))=Some(ValWord(n2w(8*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp (8*count) (proj1 Mb) Np Len ltac:(change(w2n(heap_next hp(n2w(8*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Copy)as(Loc & Keep)
end.
assert(Lu:has_word u(strlit "l")l)by(unfold has_word;now rewrite Loc).
assert(Npu:has_word u(strlit "np")hp)by(unfold has_word;now rewrite Loc).
destruct(stored_word u v _ (Var Local(strlit "np")) _ hp (increment_eval u _ l (n2w 0) Lu) Npu Put)as(_ & Base & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Lv.
assert(Lv':has_word v(strlit "l")l)by(unfold has_word;now rewrite Lv,Loc).
assert(Cv:has_word v(strlit "cap")(n2w count))by(unfold has_word;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ l (n2w 16) Lv') Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold gas_cell;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold gas_cell;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold leave_local;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(store_keeps_bindings _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End Qz103f.

Module Qz1040.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c.
Theorem growing_builder_list {F}(s t:state 64 F) l hp count width:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w count) ->
has_word s(strlit "n")(n2w count) ->has_word s(strlit "l")l ->
evaluate(list_growth,s)=(None,t) ->
gas_cell t l 0=panSem.Word hp /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+width*count*2<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(seq_done _ _ _ _ Tail)as(u & Copy & Stores);destruct(seq_done _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:has_word b(strlit "np")hp /\has_word b(strlit "esz")(n2w width) /\has_word b(strlit "n")(n2w count) /\has_word b(strlit "cap")(n2w count) /\has_word b(strlit "l")l)by(unfold has_word;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _ [?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(width*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(width*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp (width*count) (proj1 Mb) Np Len ltac:(change(w2n(heap_next hp(n2w(width*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Copy)as(Loc & Keep)
end.
assert(Lu:has_word u(strlit "l")l)by(unfold has_word;now rewrite Loc).
assert(Npu:has_word u(strlit "np")hp)by(unfold has_word;now rewrite Loc).
destruct(stored_word u v _ (Var Local(strlit "np")) _ hp (increment_eval u _ l (n2w 0) Lu) Npu Put)as(_ & Base & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Lv.
assert(Lv':has_word v(strlit "l")l)by(unfold has_word;now rewrite Lv,Loc).
assert(Cv:has_word v(strlit "cap")(n2w count))by(unfold has_word;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ l (n2w 16) Lv') Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold gas_cell;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold gas_cell;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold leave_local;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(store_keeps_bindings _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End Qz1040.

Module Qz1041.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Theorem full_builder_slot {F}(s t:state 64 F) l hp count width rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w width)%w /\gas_cell t l 0=panSem.Word hp /\gas_cell t l 8=panSem.Word(n2w(count+1)) /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\w2n hp+width*count*2<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")n /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(growing_builder_list entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:has_word g(strlit "l")l /\has_word g(strlit "n")n /\has_word g(strlit "esz")esz)by(unfold has_word;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval g _ l (n2w 8) Lg) (increment_eval g _ n (n2w 1) Ng) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word hp).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u (l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u (l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
End Qz1041.

Module Qz1042.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Theorem full_log_slot_state {F}(s t:state 64 F) l hp count rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 8) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w /\gas_cell t l 0=panSem.Word hp /\gas_cell t l 8=panSem.Word(n2w(count+1)) /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w 8:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")n /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(growing_log_storage entry g l hp count M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:has_word g(strlit "l")l /\has_word g(strlit "n")n /\has_word g(strlit "esz")esz)by(unfold has_word;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval g _ l (n2w 8) Lg) (increment_eval g _ n (n2w 1) Ng) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word hp).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u (l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u (l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.

Theorem full_log_slot {F}(s t:state 64 F) l hp count rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*count<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 8) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w 8)%w /\w2n hp+16*count<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
destruct(full_log_slot_state s t l hp count rv M H Lim Room List Size N Cap Run)as(Ptr & _ & _ & _ & Span & Keep);auto.
Qed.
End Qz1042.

Module Qz1043.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz1042 Qz378.
Definition growing_log_cells (l hp:word 64)(count:N):footprint:=fun a=>
(exists i,List.In i [0;8;16] /\a=(l+n2w i)%w) \/
(w2n hp<w2n a+8 /\w2n a<w2n hp+8*(count+1)).
Definition spare_log_cells (l data n:word 64):footprint:=fun a=>a=(l+n2w 8)%w \/a=(data+n*n2w 8)%w.
Lemma log_slot_from_layout {F}(s:state 64 F)l data hp count cap P:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w cap) ->
(count<cap ->disjoint_cells P (spare_log_cells l data (n2w count))) ->
(count=cap ->w2n hp+16*count<=w2n heap_limit ->disjoint_cells P (growing_log_cells l hp count)) ->
returning_log_slot s l P.
Proof.
intros M H Limit Size Fit Base N Cap Spare Grow z rv Run;set(en:=log_push_entry s l)in *.
destruct(N.lt_ge_cases count cap)as[Room|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(spare_list_slot en z l data (n2w count) (n2w cap) (n2w 8) rv eq_refl eq_refl Base N Cap Lt Run)as(-> & _ & Keep).
exists(data+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Spare Room a Read);split;[intro Eq;apply Spare;now right|apply Keep;intro Eq;apply Spare;now left]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(full_log_slot en z l hp count rv M H Limit Size eq_refl eq_refl N Cap Run)as(-> & Span & Keep).
assert(Addr:w2n(hp+n2w count*n2w 8)%w=w2n hp+count*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);reflexivity).
exists(hp+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Grow eq_refl Span a Read);split].
+ intro Eq;subst a;apply Grow;right;rewrite Addr;lia.
+ apply Keep;[destruct(N.le_gt_cases(w2n a+8)(w2n hp));[auto|right;apply NNPP;intro No;apply Grow;right;lia]|].
intros i I Eq;apply Grow;left;exists i;auto.
Qed.
End Qz1043.

Module Qz1044.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz1042 Qz1043 Qz378.
Definition vector_words {F}(s:state 64 F) l data count cap:=
gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word(n2w count) /\gas_cell s l 16=panSem.Word(n2w cap).
Theorem pushed_log_header {F}(s t:state 64 F) l data hp count cap rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
vector_words s l data count cap ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
rv=ValWord(base+n2w count*n2w 8)%w /\vector_words t l base (count+1) capacity /\
(spare=false ->w2n hp+16*cap<=w2n heap_limit).
Proof.
intros M Hp Limit Size Fit (Base & N & Cap) Run;cbn zeta;set(en:=log_push_entry s l)in *.
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(spare_list_slot en t l data (n2w count)(n2w cap)(n2w 8) rv eq_refl eq_refl Base N Cap Lt Run)as(-> & Count & Keep).
split;[reflexivity|split;[|discriminate]];unfold vector_words;rewrite <-word_add_n2w;split;[|split;[exact Count|]];
unfold gas_cell;rewrite Keep;[exact Base|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact Cap|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst cap.
destruct(full_log_slot_state en t l hp count rv M Hp Limit Size eq_refl eq_refl N Cap Run)as(-> & B & C & K & Span & _).
unfold vector_words;rewrite(N.mul_comm 2 count);auto.
Qed.
End Qz1044.

Module Qz1045.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Definition outside_bytes(a ptr:word 64)(bytes:N):=w2n a+8<=w2n ptr \/w2n ptr+bytes<=w2n a.
Definition builder_list_layout {F}(s:state 64 F) l data (hp:word 64) count cap width frame:=
vector_words s l data count cap /\count<=cap /\0<cap /\0<width /\w2n data+cap*width<=w2n heap_limit /\
forall a,cells frame a ->w2n a+8<=w2n hp /\outside_bytes a data(cap*width) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w.
Theorem pushed_builder_slot {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\
forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H Limit L W ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(N.lt_ge_cases count cap)as[Spare|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Spare).
destruct(spare_list_slot s t l data (n2w count)(n2w cap)(n2w width) rv L W D Nn K Lt Run)as(-> & New & Keep).
exists(data+n2w count*n2w width)%w;split;[reflexivity|].
assert(R:count*width+width<=cap*width)by nia.
rewrite word_mul_n2w;assert(Index:w2n(data+n2w(count*width))%w=w2n data+count*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
split;[rewrite Index;lia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[unfold outside_bytes in *;rewrite Index;lia|apply Keep,Head;cbn;auto]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(full_builder_slot s t l hp count width rv M H Limit (proj2 Fit) L W Nn K Run)as(-> & _ & _ & _ & Room & Keep).
exists(hp+n2w count*n2w width)%w;split;[reflexivity|];rewrite word_mul_n2w.
assert(End:count*width+width<=width*count*2)by nia.
assert(Index:w2n(hp+n2w(count*width))%w=w2n hp+count*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia).
split;[rewrite Index;nia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[left;rewrite Index;lia|apply Keep;[left;exact Old|exact Head]]].
Qed.
End Qz1045.

Module Qz1046.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Definition upsert_hit:=panLang.Return(remove_slot(loc "i")).
Definition upsert_step:=Seq(If row_matches upsert_hit Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition upsert_search:=While remove_guard upsert_step.
Lemma upsert_step_cases {F}(s t:state 64 F)data i width r:has_word s(strlit "i")(n2w i) ->
has_word s(strlit "p")data ->has_word s(strlit "esz")(n2w width) ->evaluate(upsert_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>rv=ValWord(data+n2w(i*width))%w
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id P W E;unfold upsert_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s row_matches)as[[[test]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- unfold upsert_hit in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body remove_slot loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as <- <-;change(ValWord(data+((n2w i*n2w width)+n2w 0))%w=ValWord(data+n2w(i*width))%w);rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem upsert_found_slot {F}data n width i(s t:state 64 F)rv:
i<=n ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(upsert_search,s)=(Some(panSem.Return rv),t) ->
exists j,j<n /\rv=ValWord(data+n2w(j*width))%w.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Le P Id Nn W E.
unfold upsert_search in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try discriminate E.
destruct(negb _)eqn:On in E;[|discriminate E].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(upsert_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(upsert_step_cases (dec_clock s)u data i width _ Id P W Row)as Case.
- destruct res;try discriminate E;try contradiction;injection E as <- <-;exists i;auto.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qz1046.

Module Qz1047.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Definition upsert_append:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";loc "esz"]
(Seq(Store(loc "e")(loc "idx"))(panLang.Return(loc "e"))).
Lemma append_indexed_slot {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:builder_list_layout entry l data hp count cap width frame)by exact Layout.
destruct(pushed_builder_slot entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(ptr & -> & End & Keep).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn [evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
exists ptr;split;[reflexivity|split;[exact End|]].
intros a Owned;destruct(Keep a Owned)as(Away & Before);split;[exact Away|change(memory u a=memory s a);rewrite Cells;[exact Before|]].
intros ->;destruct Layout as(_ & _ & _ & Pos & _);unfold outside_bytes in Away;lia.
Qed.
End Qz1047.

Module Qz1048.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz1047 Qz88a.
Theorem builder_upsert_slot {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(upsert_found_slot data count width 0 start z rv ltac:(lia) P J N Sz R)as(j & Lt & ->).
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
exists(data+n2w(j*width))%w;split;[reflexivity|split;[rewrite Addr;lia|]].
intros a A;destruct(Apart a A)as(_ & Away & _);split;[unfold outside_bytes in *;rewrite Addr;lia|exact(f_equal(fun x=>memory x a)Fr)].
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
destruct(append_indexed_slot q z l data hp count cap width frame idx rv (mapped_preserved _ _ _ _ R M) Hq High Lq Wq Iq Aq Final)as(ptr & V & End & Keep).
exists ptr;split;[exact V|split;[exact End|]];intros a Own;destruct(Keep a Own)as(SlotAway & E);split;[exact SlotAway|change(memory z a=memory s a);now rewrite E,Mem].
Qed.
End Qz1048.

Module Qz1049.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz7ed.
Definition index_tag:=scalar_writer(strlit "st_le64")(loc "kb")(Var Global(strlit "bal_index")).
Definition index_part src off len:=copy_call(increment(strlit "kb")(n2w off))(Var Local src)(Const(n2w len)).
Definition index_key_piece p:=p=index_tag \/p=index_part(strlit "addr")8 20 \/p=index_part(strlit "key")28 32.
Lemma builder_key_piece_frame {F}(s t:state 64 F) buf p:
index_key_piece p ->code s=guest_table ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
evaluate(p,s)=(None,t) ->locals t=locals s /\unchanged_around_bytes s t(w2n buf)64.
Proof.
intros Piece C K Fit Run.
assert(Part:forall src off len,0<len ->off+len<=64 ->evaluate(index_part src off len,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t(w2n buf)64).
{ intros src off len Pos Room E;assert(A:w2n(buf+n2w off)%w=w2n buf+off)by(apply frame_slot_offset;lia).
destruct(Qz156.copy_call_range s t _ (Var Local src) (Const(n2w len)) _ len C (increment_eval s _ _ (n2w off) K) eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite A;lia) E)as(L & W).
split;[exact L|intros a Away;apply W;rewrite A;lia]. }
destruct Piece as[->|[->| ->]];[|apply(Part _ 8 20 ltac:(lia) ltac:(lia) Run)|apply(Part _ 28 32 ltac:(lia) ltac:(lia) Run)].
assert(Fn:FLOOKUP guest_table(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le64,One)))by(vm_compute;reflexivity).
destruct(scalar_writer_range _ _ _ _ _ Fn ltac:(discriminate) st_le64_range F s t (loc "kb") _ buf C K ltac:(lia) Run)as(L & W).
split;[exact L|intros a Away;apply W;lia].
Qed.
End Qz1049.

Module Qz104a.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Definition index_record_dst off:exp 64:=match off with 0=>loc "rec"|_=>increment(strlit "rec")(n2w off) end.
Lemma index_record_address {F}(s:state 64 F) rec off:
has_word s(strlit "rec")rec ->eval s(index_record_dst off)=Some(ValWord(rec+n2w off)%w).
Proof. intros R;destruct off;[rewrite(proj1 WORD_ADD_0);exact R|apply increment_eval;exact R]. Qed.
Lemma index_record_store {F}(s t:state 64 F) rec width off value a:
mapped s ->has_word s(strlit "rec")rec ->off<width ->w2n rec+width<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(Store(index_record_dst off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M R Off Fit Old Put.
eapply(store_above s t _ _ _ (w2n rec) M (index_record_address s rec off R));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma index_record_copy {F}(s t:state 64 F)rec src a:code s=guest_table ->has_word s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32)),s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E;assert(A:w2n(rec+n2w 48)%w=w2n rec+48)by(apply frame_slot_offset;lia).
destruct(Qz156.copy_call_range s t _ src (Const(n2w 32)) _ 32 C (increment_eval s _ _ (n2w 48) R) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite A;lia) E)as(_ & W).
apply W;left;rewrite A;lia.
Qed.
Definition zero_index_record:prog 64:=Call(Some(None,None))(strlit "memzero")[loc "rec";Const(n2w 80)].
Lemma index_record_zero {F}(s t:state 64 F)rec a:code s=guest_table ->has_word s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(zero_index_record,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & b & ls & rt & val & u & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP eval loc]in Args;rewrite R in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(memzero_separate_range entry rec 80 a eq_refl eq_refl ltac:(vm_compute;reflexivity) Fit (or_introl Old))as Sep.
exact(run_memory_cell (function_body guestFn_memzero) entry a C Sep (_,entry) (reached_root _ _) eq_refl _ _ Run).
Qed.
End Qz104a.

Module Qz104b.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Section Fill.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64)(width:N).
Hypothesis M:mapped start.
Hypothesis Key:w2n buf+64<=w2n a.
Hypothesis Old:w2n a+8<=w2n rec.
Hypothesis Fit:w2n rec+width<=dimword 64.
Hypothesis Setter:forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Definition index_norm p:=forall(s t:state 64 F),reached root start p s ->has_word s(strlit "kb")buf ->
has_word s(strlit "rec")rec ->evaluate(p,s)=(None,t) ->memory t a=memory s a.


Lemma index_norm_store off value:off<width ->index_norm(Store(index_record_dst off)value).
Proof. intros Off s t At K R E;exact(index_record_store s t rec width off value a (path_mapped _ _ _ _ M At) R Off Fit Old E). Qed.
Lemma index_norm_copy src:80<=width ->index_norm(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32))).
Proof. intros Size s t At K R E;apply(index_record_copy s t rec src a (path_code _ _ (proj1 M) _ _ At) R ltac:(lia) Old E). Qed.
Lemma index_norm_zero:80<=width ->index_norm zero_index_record.
Proof. intros Size s t At K R E;exact(index_record_zero s t rec a (path_code _ _ (proj1 M) _ _ At) R ltac:(lia) Old E). Qed.
Lemma index_norm_set args:index_norm(Call(Some(None,None))(strlit "htab_set")args).
Proof.
intros s t At K R E;destruct(returning_local_call s t None _ _ E)as(b & ls & rt & val & u & Entry & Run & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & A & Look & Tick);rewrite(path_code _ _ (proj1 M) _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Setter vs b ls rt _ u val Look Enter Run)).
Qed.
Lemma index_norm_seq p q:framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->index_norm p ->index_norm q ->index_norm(Seq p q).
Proof.
intros Fk Fr P Q s t At K R E;destruct(seq_done _ _ _ _ E)as(u & A & B).
pose proof(P _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) K R A)as First.
rewrite <-First;apply(Q _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)));[unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ A Logic.I)|unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma index_norm_if g p:index_norm p ->index_norm(If g p Skip).
Proof.
intros P s t At K R E;destruct(normal_branch_reach _ _ _ _ _ _ _ At E)as[(Sub & A)|(_ & SkipE)];[exact(P _ _ Sub K R A)|rewrite evaluate_eqn in SkipE;now injection SkipE as <-].
Qed.
Definition index_ret p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
has_word s(strlit "rec")rec ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Lemma index_ret_seq p q:falls_through p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->index_norm p ->index_ret q ->index_ret(Seq p q).
Proof.
intros Fall Fk Fr P Q s t rv At K R E;destruct(returning_sequence _ _ _ _ _ Fall E)as(u & A & B).
pose proof(P _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) K R A)as First.
rewrite <-First;apply(Q _ _ rv (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)));[unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ A Logic.I)|unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma index_return e:index_ret(panLang.Return e).
Proof. intros s t rv At K R E;now rewrite(return_state _ _ _ _ E). Qed.
End Fill.
Definition allocated_index_fields (p:prog 64):=match p with
|Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))))))=>q
|Dec _ _ _ (Seq _ (Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q)))))))=>q
|_=>Skip end.
Definition index_fields (storage:bool):=allocated_index_fields(function_body(if storage then guestFn_idx_start_storage else guestFn_idx_start_account)).
Definition index_width(storage:bool):N:=if storage then 32 else 80.
End Qz104b.

Module Qz104c.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Definition block_list_key (receipt:bool):=if receipt then strlit "rls" else strlit "logs".
Definition block_list_args:list(exp 64):=[Const(n2w 8);Const(n2w 16)].
Definition block_list_mark receipt (p:prog 64):=match p with
|DecCall k One f [Const w;Const n] _=>bool_decide(k=block_list_key receipt) &&
bool_decide(f=strlit "lst_new") && bool_decide(w=n2w 8) &&bool_decide(n=n2w 16)
|_=>false end.
Definition list_tail_check(p:prog 64):=match p with DecCall _ _ _ _ q=>output_tail_floor_check q|_=>false end.
Definition heap_list_family:=fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"alloc";"trap_with"]).
Example block_list_cuts:forall receipt,
forallb(cut_entry(block_list_mark receipt)message_alloc_head before_block_output)(functions guestAst)=true /\
before_cut(block_list_mark receipt)message_alloc_head before_block_output Qz1e.entry_call=true /\
before_cut(block_list_mark receipt)message_alloc_head before_block_output message_wrapper=false /\
forallb list_tail_check(guest_sites(block_list_mark receipt)Qz1e.entry_call)=true /\
forallb(excluded_entry message_alloc_head heap_list_family)(functions guestAst)=true /\
forallb(excluded_entry(block_list_mark receipt)arena_family)(functions guestAst)=true /\
forallb(excluded_entry(block_list_mark receipt)init_only)(functions guestAst)=true.
Proof. destruct receipt;vm_compute;repeat split;reflexivity. Qed.
Lemma block_list_syntax receipt p:block_list_mark receipt p=true ->exists tail,
p=DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail.
Proof. destruct p;try discriminate;unfold block_list_mark;repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as(((K & N) & W) & Cap).
apply bool_decide_spec in K,N,W,Cap;subst;eauto.
Qed.
Definition initial_vector_entry {F}(s:state 64 F):=set_locals
((FEMPTY |+ (strlit "esz",ValWord(n2w 8))) |+ (strlit "cap",ValWord(n2w 16)))(dec_clock s).
Lemma block_list_entry {F}(s:state 64 F)b ls rt:
code s=guest_table ->Qz81.entry_call s(strlit "lst_new")block_list_args b ls rt ->
b=function_body guestFn_lst_new /\set_locals ls(dec_clock s)=initial_vector_entry s.
Proof.
intros C(vs & A & L & _);injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;split;reflexivity|discriminate L].
Qed.

Local Opaque guestAst guest_table guest_sites message_wrapper.
Theorem initial_block_list_before_message {F} receipt (start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start message_wrapper en ->lower<=clock en ->
exists tail s ret l data hp,
reached Qz1e.entry_call start (DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail)s /\
evaluate(function_body guestFn_lst_new,initial_vector_entry s)=(Some(panSem.Return(ValWord l)),ret) /\
heap_ptr_at s l /\
reached Qz1e.entry_call start tail(set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret)) /\
vector_words ret l data 0 16 /\ w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp /\
reached tail(set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret))message_wrapper en.
Proof.
intros M Base Prior Saved Visit Time.
destruct(block_list_cuts receipt)as(Closed & Root & Bad & Tails & Ex & NoArena & NoInit).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(cmd & s & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as Member.
apply forallb_forall with(x:=cmd)in Tails;[|exact Member].
destruct(block_list_syntax _ _ Mark)as(tail & ->).
pose proof(path_code _ _ (proj1 M) _ _ Seen)as C.
assert(A:guest_arenas s).
{ eapply(paired_source_arena (block_list_mark receipt) start s _ lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|destruct receipt;vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(l & fp & sp & Ptr & Ord).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & caller & Edge & Rest)];[discriminate E|];inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
pose proof(excluded_body _ _ Ex _ _ _ _ _ _ C H (eq_refl:heap_list_family(strlit "lst_new")=true))as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ C Edge) No Rest)as X;
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Yes);congruence.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
destruct(block_list_entry _ _ _ _ C H)as(Body & State);subst;rewrite State in * end.
match goal with Run:evaluate(function_body guestFn_lst_new,initial_vector_entry s)=(Some(panSem.Return ?rv),?ret) |- _ =>
destruct(heap_list_vector_storage (initial_vector_entry s) ret l rv C (proj1 Ptr)(proj1(proj2 Ord)) Run)
as(esz & cap & Esz & Cap & Next & Room & -> & Header & Words);
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap;
injection Esz as <-;injection Cap as <-;
set(data:=heap_next l(n2w 24))in *;set(next:=heap_next data(n2w 128))in *;
change(heap_ptr_at ret next)in Next;change(w2n data+128<=w2n next<=w2n heap_limit)in Room end.
lazymatch type of Rest with reached ?tail0 ?st _ _=>set(caller:=st)in * end.
assert(Floor:pointer_property(above_floor(w2n data+128))caller)by(exists next;exact(conj Next Room)).
destruct block_output_dominates_messages as(_ & _ & _ & _ & Writers & _ & Yes).
destruct(observed_output_floor _ _ _ _ _ _ Writers (child_code _ _ _ _ C Edge) Tails Floor Rest Yes)as(hp & Heap & Lo).
lazymatch type of Rest with reached ?tail0 _ _ _=>eexists tail0,s,_,l,data,hp end;split;[exact Seen|split;[eassumption|split;[exact(proj1 Ptr)|split;[eapply reached_child;eassumption|split;[exact Words|]]]]].
exact(conj(proj1 Header)(conj Lo(conj Heap Rest))).
Qed.
End Qz104c.

Module Qz104d.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Definition receipt_alloc_mark(p:prog 64):=match p with DecCall k One f _ _=>bool_decide(k=strlit "rcs") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition publish_receipt_array:=Store(gas_addr(strlit "bo")32)(Var Local(strlit "rcs")).
Definition after_receipt_array:=match receipt_tail with Seq _ q=>q|_=>Skip end.
Example receipt_array_cuts:
forallb(cut_entry receipt_alloc_mark message_alloc_head before_block_output)(functions guestAst)=true /\
before_cut receipt_alloc_mark message_alloc_head before_block_output Qz1e.entry_call=true /\
before_cut receipt_alloc_mark message_alloc_head before_block_output message_wrapper=false /\
guest_sites receipt_alloc_mark Qz1e.entry_call=[receipt_alloc] /\
forallb(excluded_entry receipt_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry receipt_alloc_mark init_only)(functions guestAst)=true /\
output_tail_floor_check receipt_tail=true /\
receipt_tail=Seq publish_receipt_array after_receipt_array.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz104d.

Module Qz104e.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzd4 Qz4a Qz17c Qz51 Qz50 Qz8c Qz150.
Definition vector_offset (receipt:bool):N:=if receipt then 72 else 40.
Definition publish_block_vector receipt:=Store(gas_addr(strlit "bo")(vector_offset receipt))(Var Local(block_list_key receipt)).
Definition first_list_command(p:prog 64):=match p with DecCall _ _ _ _ (Seq w _) => Some w |_=>None end.
Example vector_publication_syntax:forall receipt,
map first_list_command(guest_sites(block_list_mark receipt)Qz1e.entry_call)=[Some(publish_block_vector receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Example vector_observer_checked:forall receipt tail,
let mark:=block_list_mark receipt in
let site:=DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail in
forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site mark Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true.
Proof. intros [] tail;vm_compute;repeat split;reflexivity. Qed.
Definition vector_return_tail(p:prog 64):=match p with DecCall _ _ _ _ (Seq _ q)=>Some q|_=>None end.
Definition vector_continuation receipt:=match guest_sites(block_list_mark receipt)Qz1e.entry_call with
|p::_=>match vector_return_tail p with Some q=>q|None=>Skip end|_=>Skip end.
Example vector_return_unique:forall receipt,map vector_return_tail(guest_sites(block_list_mark receipt)Qz1e.entry_call)=[Some(vector_continuation receipt)].
Proof. destruct receipt;vm_compute;reflexivity. Qed.
Local Opaque vector_continuation guestAst guest_table message_wrapper guest_sites.
Import Qz3ab.
Theorem funded_published_vector_canonical {F} receipt (start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start message_wrapper en ->lower<=clock en ->
exists rest t bo l data hp,rest=vector_continuation receipt /\
reached Qz1e.entry_call start rest t /\reached rest t message_wrapper en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n data+128)(globals t) /\
gas_cell t bo(vector_offset receipt)=panSem.Word l /\vector_words t l data 0 16 /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp /\data=heap_next l(n2w 24).
Proof.
intros M Base Prior Saved Visit Time.
destruct(initial_block_list_before_message receipt start en lower M Base Prior Saved Visit Time)
as(tail & s & ret & l & data & hp & Seen & Run & Ptr & Root & Words & Header & Room & Heap & Path).
set(caller:=set_var(block_list_key receipt)(ValWord l)(set_locals(locals s)ret))in *.
assert(Ts:lower<=clock s).
{ pose proof(path_clock_bound _ _ _ _ Path)as P;change(clock en<=clock ret)in P;
pose proof(evaluate_clock _ _ _ _ Run)as R;change(clock ret<=clock s-1)in R;lia. }
destruct(block_record_at_observer _ _ start s lower (vector_observer_checked receipt tail) M Base Prior Saved Seen Ts)
as(bo & h & Bo & H & Old).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
assert(C:=path_code _ _ (proj1 M) _ _ Seen).
assert(Bc:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo));
rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (function_body guestFn_lst_new,initial_vector_entry s) C eq_refl _ _ Run);exact Bo. }
assert(Mark:block_list_mark receipt(DecCall(block_list_key receipt)One(strlit "lst_new")block_list_args tail)=true)
by(destruct receipt;reflexivity).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as Member.
pose proof(in_map vector_return_tail _ _ Member)as Which;rewrite vector_return_unique in Which.
apply(in_map first_list_command)in Member;rewrite vector_publication_syntax in Member.
destruct Member as[Eq|[]];destruct tail;try discriminate Eq;cbn [first_list_command]in Eq;injection Eq as <-.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cc.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & t & Edge & Last)];[discriminate E|];inversion Edge;subst.
- destruct block_output_dominates_messages as(_ & _ & _ & _ & Writers & _ & Yes).
assert(No:excludes_site message_alloc_head Qz3ad.writer_family(publish_block_vector receipt)=true)by(destruct receipt;reflexivity).
pose proof(excluded_reach _ _ Writers _ _ _ _ Cc No Last);congruence.
- destruct(stored_word caller t (gas_addr(strlit "bo")(vector_offset receipt))(Var Local(block_list_key receipt))
_ l (gas_address_eval _ _ _ _ Bc)(bind_same _ _ _) H4)as(_ & Cell & Keep).
assert(Canonical:data=heap_next l(n2w 24)).
{ destruct(heap_list_vector_header (initial_vector_entry s) ret l (ValWord l) C Ptr (proj2 Old) Run)as(cap & _ & _ & _ & W & _).
destruct Words as(W0 & _);rewrite W0 in W;now injection W. }
exists q,t,bo,l,data,hp.
split;[destruct Which as[Eq|[]];injection Eq;auto|].
split;[eapply reached_child;eassumption|split;[exact Last|]].
pose proof(proj2(store_keeps_bindings _ _ _ _ H4))as G.
split;[rewrite G;exact Bc|].
assert(Fund:allocated_through(w2n data+128)(globals ret)).
{ destruct(heap_list_vector_storage (initial_vector_entry s) ret l (ValWord l) C Ptr (proj2 Old) Run)
as(esz & cap & Esz & Cap & Next & Space & _ & _ & W & _).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-.
destruct Words as(W0 & _);rewrite W0 in W;injection W as ->.
eexists;split;[exact Next|exact Space]. }
split;[rewrite G;exact Fund|split;[exact Cell|]].
split;[|tauto].
assert(Off:vector_offset receipt<=72)by(destruct receipt;cbn;lia).
change(w2n data+128<=w2n hp<=2952790016)in Room.
destruct Words as(W0 & W8 & W16);unfold vector_words,gas_cell in *.
repeat split;rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;
rewrite !frame_slot_offset in Clash by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz104e.

Module Qz104f.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qzcae Qz3ab Qz378 Qze3 Qz1c6 Qz74 Qz4a Qz51.
Local Opaque guestAst guest_table message_wrapper.
Definition after_output_factories:=checked_suffix "bal_init" output_tail.
Definition receipt_field_ready {F}(s:state 64 F) bo arr:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals s) /\
gas_cell s bo 32=panSem.Word arr.
Definition receipt_factory_route p:=forall F(s en:state 64 F) bo arr,
mapped s ->receipt_field_ready s bo arr ->reached p s message_wrapper en ->
exists t,reached p s after_output_factories t /\reached after_output_factories t message_wrapper en /\receipt_field_ready t bo arr.
Lemma receipt_route_end:receipt_factory_route after_output_factories.
Proof. intros F s en bo arr M L R;exists s;split;[constructor|auto]. Qed.
Lemma receipt_route_store off e q:32<off<88 ->receipt_factory_route q ->
receipt_factory_route(Seq(Store(gas_addr(strlit "bo")off)e)q).
Proof.
intros O Next F s en bo arr M (Bo & Floor & Cell) Path.
destruct block_output_dominates_messages as(_ & _ & _ & _ & Ex & _ & Yes).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & u & Edge & Tail)];[rewrite <-E in Yes;discriminate Yes|];inversion Edge;subst.
- pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 M)
(eq_refl:excludes_site message_alloc_head Qz3ad.writer_family(Store(gas_addr(strlit "bo")off)e)=true)Tail);congruence.
- lazymatch goal with W:evaluate(Store _ _,_)=(None,_)|-_=>pose proof(proj2(store_keeps_bindings _ _ _ _ W))as G;
pose proof(store_above s u (gas_addr(strlit "bo")off) e _ (w2n bo+off) M(gas_address_eval s _ _ _ Bo))as Keep;
pose proof(mapped_preserved _ _ _ _ W M)as Mu end.
assert(Space:w2n bo+88<dimword 64)by(destruct Floor as(h & H & Bounds);pose proof(w2n_lt h);lia).
assert(Ready:receipt_field_ready u bo arr).
{ split;[now rewrite G|split;[now rewrite G|]]. unfold gas_cell in *.
rewrite Keep;try assumption;rewrite frame_slot_offset by lia;lia. }
destruct(Next F u en bo arr Mu Ready Tail)as(t & A & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact A]|exact Rest].
Qed.
Lemma receipt_route_factory k key sh args q:
heap_list_family(block_factory_name k)=true ->receipt_factory_route q ->
receipt_factory_route(DecCall key sh(block_factory_name k)args q).
Proof.
intros A Next F s en bo arr M (Bo & Floor & Cell) Path.
destruct(block_list_cuts false)as(_ & _ & _ & _ & Ex & _).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Yes).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & u & Edge & Tail)];[rewrite <-E in Yes;discriminate Yes|];inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Ex _ _ _ _ _ _ (proj1 M) H A)as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);congruence.
- set(frame:=word_points_to(bo+n2w 32)%w(panSem.Word arr)).
assert(Owned:forall a,cells frame a ->w2n a+8<=w2n bo+88).
{ intros a ->;rewrite frame_slot_offset;[lia|destruct Floor as(h & _ & Space);pose proof(w2n_lt h);lia]. }
lazymatch goal with H:Qz81.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st)=(Some(panSem.Return _),_)|-_=>
destruct(block_factory_frame k _ _ _ _ _ _ _ _ frame M H Floor Owned Cell W)as(Floor' & Cell');
pose proof(mapped_preserved _ _ _ _ W M)as Mu;
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) H ltac:(destruct k;reflexivity))as Allowed;
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (pr,st) (proj1 M) Allowed _ _ W)as G end.
lazymatch type of Tail with reached _ ?caller _ _=>assert(Ready:receipt_field_ready caller bo arr)
by(split;[cbn [set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Cell')]);destruct(Next F caller en bo arr Mu Ready Tail)as(t & At & Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|exact Rest].
Qed.
Theorem receipt_array_crosses_factories:receipt_factory_route after_receipt_array.
Proof.
repeat first[apply receipt_route_end|apply receipt_route_store;[cbn;lia|]|
apply(receipt_route_factory BlockAllocate);[reflexivity|]|apply(receipt_route_factory BlockList);[reflexivity|]].
Qed.
Import Qz104e.
Definition after_logs_binding:=match after_receipt_array with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem published_receipt_field_after_factories {F}(start t en:state 64 F) lower bo arr:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start after_receipt_array t ->reached after_receipt_array t message_wrapper en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->gas_cell t bo 32=panSem.Word arr ->
exists ready,reached Qz1e.entry_call start after_output_factories ready /\reached after_output_factories ready message_wrapper en /\
receipt_field_ready ready bo arr.
Proof.
intros M B Prior Saved Root Path Time Bo Cell.
destruct(block_record_at_observer _ _ start t lower (vector_observer_checked false after_logs_binding)
M B Prior Saved Root ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia))as(b & hp & Name & Heap & Room).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mt)
(eq_refl:keeps_key(strlit "bo")outside_block_callers after_receipt_array=true) Path))as Same.
rewrite Same,Name in Bo;injection Bo as <-.
assert(Ready:receipt_field_ready t b arr)by(split;[exact Name|split;[exists hp;auto|exact Cell]]).
destruct(receipt_array_crosses_factories F t en b arr Mt Ready Path)as(z & At & Rest).
exists z;split;[eapply reached_trans;eassumption|exact Rest].
Qed.
End Qz104f.

Module Qz1050.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qzcae Qz3ab Qz378 Qze3 Qz1c6 Qz74 Qz4a Qz51.
Local Opaque guestAst guest_table message_wrapper.
Import Qz104f Qz3b7 Qz55 Qz8f Qz40 Qz1d0.
Definition first_system_site:=checked_suffix "process_unchecked_system_transaction" after_output_factories.
Definition setup_builder_call:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Definition builder_family f:=existsb(fun k=>bool_decide(f=k))(map strlit["bal_init";"htab_new";"alloc";"memzero";"trap_with"]).
Example receipt_builder_checks:
after_output_factories=Seq setup_builder_call(Seq Skip first_system_site) /\
forallb(excluded_entry message_alloc_head builder_family)(functions guestAst)=true /\
excludes_site message_alloc_head builder_family setup_builder_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition funded_block_frame {F}(s:state 64 F)bo low frame:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\allocated_through low(globals s) /\holds frame(memory s).
Lemma receipt_global_factory {F} k key args (s t:state 64 F) bo low frame:
(forall x,cells frame x ->w2n x+8<=low) ->key<>strlit "bo" ->key<>strlit "heap_ptr" ->mapped s ->funded_block_frame s bo low frame ->
evaluate(panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args,s)=(None,t) ->funded_block_frame t bo low frame.
Proof.
intros Owned Nb Nh M (Bo & Floor & Cell) Exec;rewrite evaluate_eqn in Exec;cbn [evaluate_body]in Exec.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate Exec].
destruct(lookup_code(code s)(block_factory_name k)vs)as[[pc [ls rt]]|]eqn:L;[|discriminate Exec].
destruct(clock s=?0)eqn:Tick;[discriminate Exec|];rewrite fix_clock_evaluate in Exec.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Run;[destruct r|];try discriminate Exec.
destruct(negb _)in Exec;[discriminate Exec|];destruct(is_valid_value _ _ _ _)in Exec;[|discriminate Exec].
injection Exec as <-.
assert(C:Qz81.entry_call s(block_factory_name k)args pc ls rt)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(block_factory_frame k s mid args pc ls rt _ _ frame M C Floor Owned Cell Run)as((hp & Heap & Room) & Kept).
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 M) C ltac:(destruct k;reflexivity))as Ok.
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked) (pc,set_locals ls(dec_clock s)) (proj1 M) Ok _ _ Run)as G.
split;[|split;[exists hp;split;[|exact Room]|exact Kept]];cbn [set_kvar set_global set_globals set_locals globals];
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[congruence|rewrite G;exact Bo|congruence|exact Heap].
Qed.
Definition builder_fields_framed (p:prog 64):=forall F(s t:state 64 F)bo low frame ret,
(forall x,cells frame x ->w2n x+8<=low) ->mapped s ->funded_block_frame s bo low frame ->evaluate(p,s)=(Some(panSem.Return ret),t) ->funded_block_frame t bo low frame.
Lemma builder_field_step k key args q:key<>strlit "bo" ->key<>strlit "heap_ptr" ->builder_fields_framed q ->
builder_fields_framed(Seq(panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args)q).
Proof.
intros Nb Nh More F s t bo low frame ret Owned M L R;destruct(returning_sequence (panLang.Call(Some(Some(Global,key),None))(block_factory_name k)args) q s t ret eq_refl R)as(u & W & Tail).
exact(More F u t bo low frame ret Owned (mapped_preserved _ _ _ _ W M)(receipt_global_factory k key args s u bo low frame Owned Nb Nh M L W) Tail).
Qed.
Lemma builder_field_done:builder_fields_framed(Seq(Assign Global(strlit "bal_index")(Const(n2w 0)))(panLang.Return(Const(n2w 0)))).
Proof.
intros F s t bo low frame ret Owned M (B & (hp & H & Room) & W)E.
destruct(returning_sequence (Assign Global(strlit "bal_index")(Const(n2w 0))) _ s t ret eq_refl E)as(u & Put & R).
rewrite evaluate_eqn in Put;cbn [evaluate_body eval]in Put;destruct(is_valid_value _ _ _ _)in Put;[injection Put as <-|discriminate Put].
rewrite evaluate_eqn in R;injection R as _ <-.
split;[|split;[exists hp;split;[|exact Room]|exact W]].
all:cbn [set_kvar set_global set_globals globals set_locals];try rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem builder_framed_prior:builder_fields_framed(function_body guestFn_bal_init).
Proof.
repeat first[apply builder_field_done|apply(builder_field_step BlockHashTable);[discriminate|discriminate|]|
apply(builder_field_step BlockAllocate);[discriminate|discriminate|]].
Qed.


Theorem prior_frame_at_first_system {F}(start z en:state 64 F) bo low frame:
(forall a,cells frame a ->w2n a+8<=low) ->mapped start ->reached Qz1e.entry_call start after_output_factories z ->reached after_output_factories z message_wrapper en ->
funded_block_frame z bo low frame ->exists t,reached Qz1e.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
funded_block_frame t bo low frame.
Proof.
intros Owned M Root Path Ready;destruct receipt_builder_checks as(Syntax & Ex & No).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Mark).
pose proof(path_mapped _ _ _ _ M Root)as Mz.
rewrite Syntax in Root,Path.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 Mz) No Tail);congruence. }
match goal with W:evaluate(setup_builder_call,_)=(None,?st) |- _=>pose proof(mapped_preserved _ _ _ _ W Mz)as Mt;
assert(Rt:funded_block_frame st bo low frame)end.
{ match goal with W:evaluate(setup_builder_call,_)=(None,_)|-_=>destruct(ordinary_call_exit _ _ _ _ _ W Logic.I)
as(vs & pc & ls & rt & rv & mid & _ & L & Run & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mz),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(builder_framed_prior F (set_locals ls(dec_clock z)) mid bo low frame rv Owned Mz Ready Run). }
assert(RootT:reached Qz1e.entry_call start (Seq Skip first_system_site)t)by(eapply reached_child;[exact Root|exact Edge]).
destruct(reach_first _ _ _ _ Tail)as[(E & _)|(q & u & Step & Last)].
{ pose proof(f_equal message_alloc_head E)as Bad;change(false=true)in Bad;discriminate Bad. }
inversion Step;subst.
{ pose proof(excluded_reach _ _ Ex _ _ _ _ (proj1 Mt)(eq_refl:excludes_site message_alloc_head builder_family Skip=true) Last);congruence. }
match goal with W:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in W;injection W as <- end.
exists t;split;[eapply reached_child;[exact RootT|exact Step]|auto].
Qed.
Theorem receipt_field_at_first_system {F}(start z en:state 64 F) bo arr:
mapped start ->reached Qz1e.entry_call start after_output_factories z ->reached after_output_factories z message_wrapper en ->
receipt_field_ready z bo arr ->exists t,reached Qz1e.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
receipt_field_ready t bo arr.
Proof.
intros M R Path Ready;apply(prior_frame_at_first_system start z en bo (w2n bo+88)(word_points_to(bo+n2w 32)%w(panSem.Word arr)));try assumption.
intros x ->;destruct Ready as(_ & (h & _ & S) & _);rewrite frame_slot_offset;pose proof(w2n_lt h);lia.
Qed.
End Qz1050.

Module Qz1051.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qzcae Qz3ab Qz378 Qze3 Qz1c6 Qz74 Qz4a Qz51.
Local Opaque guestAst guest_table message_wrapper.
Import Qz104f Qz3b7 Qz55 Qz8f Qz40 Qz1d0.
Import Qz1050 Qz17c Qz3b3 Qz5fa Qz3ad Qz18.


Definition builder_key:=strlit "bal_key_buf".
Definition after_builder_name:=fun f=>outside_block_callers f &&negb(bool_decide(f=strlit "bal_init")).


Example builder_key_checks:
forallb(Qz17c.entry_ok builder_key after_builder_name)(functions guestAst)=true /\
keeps_key builder_key after_builder_name (Seq Skip first_system_site)=true /\
output_tail_floor_check(Seq Skip first_system_site)=true /\
keeps_key builder_key after_builder_name message_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qzcb5 Qz679 Qze3 Qz630 Qz4d Qz3b3 Qz5fa.




Import Qz890 Qz173.
End Qz1051.

Module Qz1052.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qz104b Qz1051 Qz629 Qz488.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Definition index_record_alloc storage:=DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(index_width storage))](index_fields storage).
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Low:w2n buf+64<=w2n a.
Hypothesis Writers:forall f (vs:list(panSem.v 64)) body ls rt en u val,
(index_pre_reader f \/f=strlit "htab_set") ->lookup_code guest_table f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(index_record_alloc storage)u ->
exists hp,heap_ptr_at u hp /\w2n a+8<=w2n hp<=w2n heap_limit.
Definition pending_index p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.










End Index.
End Qz1052.

Module Qz1053.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz318 Qze78 Qz629 Qz64e Qz17a Qz1052 Qze3.
Open Scope N_scope.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Local Abbreviation account_body := (function_body guestFn_get_pre_tx_account).
Local Abbreviation mark_body := (function_body guestFn_record_pre_state_read).
Local Abbreviation setter := (function_body guestFn_htab_set).
Local Abbreviation witness := (function_body guestFn_ws_get_account_optional).
Definition index_family := Eval vm_compute in (call_closure 5000 [] [strlit "idx_start_account"]).
Definition in_index_family (f:funname) := existsb (fun g=>bool_decide(g=f)) index_family.





Section Index.
Context {F:Type}(start:state 64 F)(a:word 64).
Hypothesis Code:code start=guest_table.
Definition index_writer_word (p:prog 64):=forall u v rv,
reached index_body start p u ->evaluate(p,u)=(Some(panSem.Return rv),v) ->memory v a=memory u a.
Hypothesis SetterKeeps:index_writer_word setter.
Hypothesis Read:index_writer_word witness.











End Index.
End Qz1053.

Module Qz1054.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz81 Qze1 Qze3 Qz1e Qz18 Qz23 Qz2ac Qz159 Qz4f Qz600 Qz5bf Qz318 Qz3ad Qzcee Qzd14 Qz8d7 Qz8e9 Qz44f Qz5d5 Qz17c Qz8b8 Qz1053 Qz1052.
Open Scope N_scope.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition witness_binding(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Example index_witness_checked:
forallb(excluded_entry witness_binding Qz3ad.writer_family)(functions guestAst)=true /\
witness_binding after_block_read=true /\output_tail_floor_check index_body=true /\
forallb(Qz17c.entry_ok nibble_key in_index_family)(functions guestAst)=true /\
keeps_key nibble_key in_index_family index_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1054.

Module Qz1055.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz184 Qze97 Qzc08 Qz670 Qzc06.
Open Scope N_scope.

Definition retained_read_row {F}(s:state 64 F) cap bo out bs r:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 (table_address r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\reusable_instance_ready s cap r /\Qzc08.table_stride r=24 /\
(let ar:=table_arrays_at r in table_outside_segment bo 72 (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qzc08.table_stride r)) /\
(bs+n2w 72)%w<>(out+n2w 40)%w /\
forall b n a,instance_segments r b n ->contained_word b n a ->a<>(out+n2w 40)%w.
End Qz1055.

Module Qz1056.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1055 Qze97 Qz4a Qzc08 Qz670 Qz184 Qzd4 Qzc06 Qz675 Qz159.
Open Scope N_scope.

Theorem updated_retained_read_row {F}(s t:state 64 F) cap hp bs bo out r q:
retained_read_row s cap bo out bs r ->reusable_instance_ready t hp q ->
table_address q=table_address r ->table_stride q=table_stride r ->w2n cap<=w2n hp ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
leaf_table_slot t bs 72(table_address r) ->w2n bo+72<=w2n cap ->w2n out+48<=w2n cap ->
(q=r \/w2n cap<=w2n(array_keys(table_arrays_at q))) ->retained_read_row t hp bo out bs q.
Proof.
intros(Bs & _ & BL & BH & Lo & _ & Stride & Outside & Miss & Sep) New Address Width Grow Name Slot Bo Out Placement.
split;[now rewrite Name|split;[now rewrite Address|split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|split;[congruence|]]]]]]].
destruct Placement as[->|Keys];[auto|].
pose proof New as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & _).
destruct Lay as((H & N & O) & Tk & Kn & _).
destruct Outside as(Header & _).
split.
- unfold table_outside_segment;split;[now rewrite Address|].
unfold segment_apart;repeat split;left;lia.
- split;[exact Miss|].
intros b n a [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] Cell.
+ eapply(Sep (table_address r) 88 a);[left;auto|now rewrite <-Address].
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
+ unfold contained_word in Cell;intro E;subst a;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt cap);lia);lia.
Qed.
End Qz1056.

Module Qz1057.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qzdf Qz42.
Open Scope N_scope.

Import Classical.
Import string.
Import Qze0 Qz42.
Definition bound_shape {F}(s:state 64 F) key sh:=
exists v,FLOOKUP(locals s)key=Some v /\ shape_of v=sh.
Definition shape_after_bind key (accept:shape->bool) name actual known:=
if bool_decide(key=name:>mlstring) then accept actual else known.
Fixpoint shape_spine (mark:prog 64->bool) key (accept:shape->bool) known p:bool:=
if mark p then known else match p with
|Dec k actual _ b|DecCall k actual _ _ b=>shape_spine mark key accept (shape_after_bind key accept k actual known)b
|Seq a b=>shape_spine mark key accept (known && framed key a)b
|_=>false end.
Lemma bound_shape_after {F} key sh accept k actual known (s t:state 64 F) v:
(forall sh',accept sh'=true -> sh'=sh) -> shape_of v=actual -> (known=true ->bound_shape s key sh) ->
shape_after_bind key accept k actual known=true ->bound_shape(set_var k v(set_locals(locals s)t))key sh.
Proof.
intros Sound A Before;unfold shape_after_bind;destruct(bool_decide(key=k))eqn:K.
- apply bool_decide_spec in K;subst k;intro S;apply Sound in S;subst actual.
exists v;split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|congruence].
- intro Live;destruct(Before Live)as(w & W & S);exists w;split;[|exact S].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;assert(bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);congruence|exact W].
Qed.
Theorem shape_spine_sound {F} mark target (u:state 64 F) p s key sh accept :
(forall sh',accept sh'=true ->sh'=sh) ->
caller_path mark target u p s ->forall known,shape_spine mark key accept known p=true ->
(known=true ->bound_shape s key sh) ->bound_shape u key sh.
Proof.
intro Sound;induction 1;intros known Check Live.
- destruct target;cbn [shape_spine]in Check;rewrite H in Check;exact(Live Check).
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
change(set_var k v s)with(set_var k v(set_locals(locals s)s));apply bound_shape_after;auto.
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
intros Both;apply andb_true_iff in Both as(K & Frame);destruct(Live K)as(v & V & S).
exists v;split;[rewrite(framed_sound _ _ Frame _ _ _ H0 Logic.I);exact V|exact S].
- cbn [shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check);apply bound_shape_after;auto.
Qed.
End Qz1057.

Module Qz1058.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qzfeb Qzfec Qzfda Qz876 Qz32a Qz44a Qz64 Qz4f9 Qz31b.
Definition stable_element_mark(p:prog 64):=match p with
|Store(Op asm.Add [Var Local k;_])_=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition outside_transaction f:=outside_block_callers f &&negb(bool_decide(f=strlit "process_transaction")).
Definition zero_log_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition read_signature(p:prog 64):=match p with
|Dec k sh e (Seq a (Seq b c))=>Some(k,sh,e,a,b,excludes_site stable_element_mark outside_transaction c)
|_=>None end.
Definition stable_signature:=Some(strlit "stable_lp",One,stable_ptr_read,zero_log_index,stable_copy_loop,true).
Example stable_element_paths:
forallb(cut_entry stable_read_mark stable_element_mark (fun _=>true))(functions guestAst)=true /\
before_cut stable_read_mark stable_element_mark (fun _=>true) receipt_prefix=true /\
before_cut stable_read_mark stable_element_mark (fun _=>true) stable_element_store=false /\
map read_signature(guest_sites stable_read_mark receipt_prefix)=[stable_signature;stable_signature] /\
forallb(excluded_entry stable_element_mark outside_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma stable_read_spine p:read_signature p=stable_signature ->
exists rest,p=Dec(strlit "stable_lp")One stable_ptr_read (Seq zero_log_index(Seq stable_copy_loop rest)) /\
excludes_site stable_element_mark outside_transaction rest=true.
Proof.
destruct p;try discriminate;destruct p;try discriminate;destruct p2;try discriminate.
unfold stable_signature;intros E;injection E as -> -> -> -> -> Ex;eauto.
Qed.

Local Opaque receipt_prefix guestAst guest_table.
End Qz1058.

Module Qz1059.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qz1057 Qz1058 Qzef.
Inductive receipt_payload:= receipt_first |receipt_second | receipt_log_pointer.
Definition payload_name k:=match k with receipt_log_pointer=>strlit "stable_logs"|_=>strlit "rc" end.
Definition payload_shape k:=match k with receipt_log_pointer=>One|_=>Comb[One;One] end.
Definition payload_mark k (p:prog 64):=match k,p with
|receipt_first,Store _ (RField 0 (Var Local n))=>bool_decide(n=strlit "rc")
|receipt_second,Store _ (RField 1 (Var Local n))=>bool_decide(n=strlit "rc")
|receipt_log_pointer,Store (Var Local x)(Var Local n)=>bool_decide(x=strlit "rl") &&bool_decide(n=strlit "stable_logs")
|_,_=>false end.
Definition payload_parent k (p:prog 64):=match p with Seq a b=>payload_mark k a &&negb(payload_mark k b)|_=>false end.
Definition payload_accept k s:=match k,s with
|receipt_log_pointer,One=>true|receipt_first,Comb[One;One]|receipt_second,Comb[One;One]=>true|_,_=>false end.
Lemma accepted_payload_shape k sh:payload_accept k sh=true ->sh=payload_shape k.
Proof. destruct k,sh;cbn [payload_accept payload_shape];try discriminate;try reflexivity;
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end;reflexivity. Qed.
Example receipt_payload_sites:forall k,
receipt_origins(payload_mark k)(payload_parent k) /\
forallb(excluded_entry(payload_parent k) outside_transaction_entry)(functions guestAst)=true /\
checked_spine(payload_parent k)outside_transaction_entry receipt_prefix=true /\
shape_spine(payload_parent k)(payload_name k)(payload_accept k)false receipt_prefix=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.

Theorem typed_receipt_store {F}(s u:state 64 F) k a e v:
code s=guest_table ->reached receipt_prefix s (Store a e) u ->payload_mark k (Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct(receipt_payload_sites k)as(Origin & Closed & Check & Shape).
destruct(receipt_parent _ _ _ _ _ Origin C At Mark)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(shape_spine_sound _ _ _ _ _ _ _ _ (accepted_payload_shape k) Way false Shape ltac:(discriminate))as(raw & Var & Sh).
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
destruct k;cbn [payload_mark]in Mark.
all:repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
all:try apply andb_true_iff in Mark as(_ & Mark);apply bool_decide_spec in Mark;subst.
all:cbn [payload_name]in Var;cbn [payload_shape]in Sh.
1,2:destruct(shaped_pair raw Sh)as(w & z & ->);cbn [eval]in V;rewrite Var in V;injection V as <-;eauto.
destruct(shaped_one raw Sh)as(w & ->);cbn [eval]in V;rewrite Var in V;injection V as <-;eauto.
Qed.
End Qz1059.

Module Qz105a.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Definition receipt_field_address high:exp 64:=Op asm.Add
([gas_load(strlit "bo")32;Panop Mul[Var Local(strlit "index");Const(n2w 16)]]++
(if high:bool then [Const(n2w 8)]else [])).
Definition remaining_receipt_stores :list(exp 64*exp 64):=
[(receipt_field_address false,RField 0 (Var Local(strlit "rc")));
(receipt_field_address true,RField 1 (Var Local(strlit "rc")));
(Var Local(strlit "slot"),panLang.Load One(log_index_address(strlit "lp")));
(Var Local(strlit "rl"),Var Local(strlit "stable_logs"))].
Definition direct_receipt_store p:=receipt_store p && negb(receipt_block_store p || stable_write_mark p || stable_element_mark p).
Example remaining_stores_checked:
filter direct_receipt_store (invariant_sites receipt_leaf receipt_prefix) =
map(fun ae=>Store(fst ae)(snd ae))remaining_receipt_stores /\
filter stable_element_mark(invariant_sites receipt_leaf receipt_prefix)=[stable_element_store].
Proof. vm_compute;split;reflexivity. Qed.

Theorem remaining_receipt_store_shape {F}(s u:state 64 F) a e v:
code s=guest_table ->reached receipt_prefix s (Store a e) u ->List.In(a,e)remaining_receipt_stores ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At [E|[E|[E|[E|[]]]]] V;injection E as <- <-.
- exact(typed_receipt_store s u receipt_first _ _ v C At eq_refl V).
- exact(typed_receipt_store s u receipt_second _ _ v C At eq_refl V).
- exact(scalar_load_word u _ v V).
- exact(typed_receipt_store s u receipt_log_pointer _ _ v C At eq_refl V).
Qed.
End Qz105a.

Module Qz105b.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz5 Qz3 Qz48d Qz49.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz4c2 Qz4bd Qz4e.
Import Qz4c3 Qz159 Qz473 Qz67.
Lemma heap_alloc_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_alloc).
Proof.
apply(avoids_exception_sound _ (fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L.
rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply trap_excludes_evm|discriminate L].
- vm_compute;reflexivity.
Qed.
Lemma list_push_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_lst_push).
Proof.
apply(avoids_exception_sound _ (fun f=>(bool_decide(f=strlit "alloc") || bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+ rewrite alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply heap_alloc_excludes_evm|discriminate L].
+ rewrite(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t err _;exact(memcpy_never_throws s t _ err).
- vm_compute;reflexivity.
Qed.

Lemma receipt_push_returns {F}(s t:state 64 F) r:
code s=guest_table -> evaluate(function_body guestFn_lst_push,s)=(r,t) ->finish_or_error r ->
exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
cbn [finish_or_error]in Flow;subst tag;exfalso;exact(list_push_excludes_evm s t err C E).
Qed.
End Qz105b.

Module Qz105c.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz32a Qz105b Qz105a Qz710 Qz473.
Definition list_slot_name (stable:bool):=if stable then strlit "rl" else strlit "slot".
Definition list_slot_offset (stable:bool):N:=if stable then 72 else 40.
Definition receipt_list_args stable: list(exp 64):=[gas_load(strlit "bo")(list_slot_offset stable);Const(n2w 8)].
Definition push_store_payload stable:exp 64:=if stable:bool then Var Local(strlit "stable_logs") else panLang.Load One(log_index_address(strlit "lp")).
Definition pushed_store stable:=Store(Var Local(list_slot_name stable))(push_store_payload stable).
Definition pushed_store_mark stable (p:prog 64):=if stable:bool then payload_mark receipt_log_pointer p else
match p with Store(Var Local k)(panLang.Load One(Op asm.Add [Var Local name;_]))=>
bool_decide(k=strlit "slot") && bool_decide(name=strlit "lp")|_=>false end.
Definition pushed_store_parent stable (p:prog 64):=match p with Seq a b=>pushed_store_mark stable a &&negb(pushed_store_mark stable b)|_=>false end.
Definition push_parent_mark (p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")|_=>false end.
Definition bound_call_signature (p:prog 64):=match p with DecCall k sh f args _=>Some(k,sh,f,args)|_=>None end.
Definition receipt_push_signature stable:=Some(list_slot_name stable,One,strlit "lst_push",receipt_list_args stable).
Definition push_command (p:prog 64):=match p with DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "lst_push")|_=>false end.
Example receipt_push_bindings :
map bound_call_signature(filter push_command(invariant_sites receipt_leaf receipt_prefix))=
[receipt_push_signature false;receipt_push_signature true].
Proof. vm_compute;reflexivity. Qed.
Example pushed_store_origins:forall stable,
receipt_origins(pushed_store_mark stable)(pushed_store_parent stable) /\
receipt_origins(pushed_store_parent stable)push_parent_mark /\
map bound_call_signature(guest_sites(immediate_mark(pushed_store_parent stable))receipt_prefix)=
[receipt_push_signature stable;receipt_push_signature stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition receipt_vector_slots {F}(s:state 64 F) frame:=forall stable tail u l,
reached receipt_prefix s (DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail)u ->
eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->returning_log_slot u l (cells frame).

Lemma receipt_push_entry {F}stable (u:state 64 F)b ls rt:
code u=guest_table ->Qz81.entry_call u (strlit "lst_push")(receipt_list_args stable)b ls rt ->
exists l,eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) /\ b=function_body guestFn_lst_push /\
set_locals ls(dec_clock u)=log_push_entry u l.
Proof.
intros C(vs & A & L & _);cbn [receipt_list_args extra.OPT_MMAP]in A.
destruct(eval u (gas_load(strlit "bo")(list_slot_offset stable)))as[val|]eqn:E;[|discriminate A].
destruct(scalar_load_word u _ _ E)as[l ->];injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exists l;repeat split.
Qed.

Lemma push_signature_site stable p:bound_call_signature p=receipt_push_signature stable ->
exists tail,p=DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail.
Proof. destruct p;try discriminate;intro E;injection E as -> -> -> ->;eauto. Qed.

Theorem receipt_push_invocation {F}(s:state 64 F) frame p args:
code s=guest_table -> receipt_vector_slots s frame ->List.In p(invariant_sites receipt_leaf receipt_prefix) ->
calls_here p (strlit "lst_push") args ->
preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p (strlit "lst_push")args.
Proof.
intros C Slots In Here.
assert(Push:push_command p=true)by(destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Member:List.In p(filter push_command(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
pose proof(in_map bound_call_signature _ _ Member)as Sig;rewrite receipt_push_bindings in Sig.
assert(Site:exists stable tail,p=DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply push_signature_site;symmetry;exact E. }
destruct Site as(stable & tail & ->);destruct Here as(_ & <-).
intros u b ls rt r z At Live Enter Run Flow.
pose proof(path_code _ _ C _ _ At)as Cu.
destruct(receipt_push_entry stable u b ls rt Cu Enter)as(l & Operand & -> & State).
destruct(receipt_push_returns (set_locals ls(dec_clock u)) z r Cu Run Flow)as[v ->].
rewrite State in Run;destruct(Slots stable tail u l At Operand z v Run)as(ptr & _ & Keep).
apply(holds_local frame(memory u)(memory z));[|exact Live];intros a Own;exact(proj2(Keep a Own)).
Qed.

Theorem pushed_destination_separate {F}stable (s u:state 64 F) frame dst:
code s=guest_table ->receipt_vector_slots s frame ->reached receipt_prefix s (pushed_store stable)u ->
eval u (Var Local(list_slot_name stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(pushed_store_origins stable)as(First & Second & Shapes).
assert(Mark:pushed_store_mark stable(pushed_store stable)=true)by(destruct stable;reflexivity).
destruct(receipt_parent _ _ _ _ _ First C At Mark)as(q & y & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [pushed_store_parent]in Q;apply andb_true_iff in Q as(L & R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:pushed_store_parent stable(Seq(pushed_store stable) q2)=true)by(cbn [pushed_store_parent];rewrite Mark,R;reflexivity).
destruct(receipt_parent _ _ _ _ _ Second C Seen SeqMark)as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [push_parent_mark]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup) as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(reached_selected (immediate_mark(pushed_store_parent stable)) _ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map bound_call_signature _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:bound_call_signature cmd=receipt_push_signature stable)by(destruct Sig as[<-|[<-|[]]];reflexivity) end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
destruct(receipt_push_entry stable _ _ _ _ Cx H)as(l0 & Operand & Body & State);subst;rewrite State in * end.
rewrite Eshape in Prev.
match goal with H:evaluate(function_body guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _ =>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr & Value & Keep)end.
rewrite Value in Addr.
cbn [eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as <-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
End Qz105c.

Module Qz105d.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Definition receipt_field_source high:= RField(if high:bool then 1 else 0)(Var Local(strlit "rc")):exp 64.
End Qz105d.

Module Qz105e.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz105d Qz1043 Qz1044 Qz710.
Definition separate_from_output (out base:word 64) bytes:=
(w2n base+bytes<=w2n out \/ w2n out+96<=w2n base) /\w2n base+bytes<=w2n heap_limit.








Example push_excludes_heap_writers:forallb(excluded_entry push_parent_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz105e.

Module Qz105f.
Import Base Classical.
Import panLang.
Import panSem.
Import Qz81 Qz31e Qze0 Qzfc Qz36f Qz44a Qze3.
Local Opaque evaluate.
Section Origin.
Context {F:Type}.
Definition call_origins (p:prog 64)(s:state 64 F)(q:prog 64)(t:state 64 F):=
forall site u f args b ls rt,reached q t site u ->calls_here site f args ->
Qz81.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Lemma enter_observed_call p(s:state 64 F)site u f args b ls rt:
reached p s site u ->calls_here site f args ->Qz81.entry_call u f args b ls rt ->
reached p s b(set_locals ls(dec_clock u)).
Proof.
intros At Here Enter;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply reached_child;[exact At|eapply called_run;exact Enter|exact At|eapply bound_run;exact Enter].
Qed.
Lemma before_mark_call_origins mark p(s:state 64 F):call_origins p s (before_mark mark p)s.
Proof.
revert s;induction p;intros origin site0 state0 fn argv body0 vars retshape At Here Enter;
cbn[before_mark]in At;destruct(mark _)eqn:Hit in At.
all:try solve[destruct(reach_first _ _ _ _ At)as[(<- & <-)|(q & z & Edge & _)];[contradiction|inversion Edge]].
all:try solve[eapply enter_observed_call;[exact At|exact Here|exact Enter]].
all:destruct(reach_first _ _ _ _ At)as[(<- & <-)|(q & z & Edge & Tail)];try contradiction.
all:try solve[eapply reached_child;[apply reached_root|cbn[calls_here]in Here;destruct Here as[-> ->];eapply bound_run;exact Enter]].
all:inversion Edge;subst.
all: first [
eapply reached_trans;[eapply reached_child;[constructor|eapply dec_run;[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply reached_trans;[eapply reached_child;[constructor|apply seq_left_run]|eapply enter_observed_call;[exact Tail|exact Here|exact Enter]]
|eapply reached_trans;[eapply reached_child;[constructor|eapply seq_right_run;eassumption]|exact(IHp2 _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply reached_trans;[eapply reached_child;[constructor|eapply bound_run;eassumption]|eapply enter_observed_call;[exact Tail|exact Here|exact Enter]]
|eapply reached_trans;[eapply reached_child;[constructor|eapply continuation_run;first[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]].
Qed.
End Origin.
End Qz105f.

Module Qz1060.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import Qze3 Qz31f Qz105f Qzfe6 Qz378 Qz318.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Definition optional_query_entry(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g [panLang.Load One(Op asm.Add[Var Global k;Const n]);_] _) =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(k=strlit "ts") &&bool_decide(n=n2w 16)
|_=>false end.
Definition optional_query_name f:=bool_decide(f=strlit "get_account_optional").
Example optional_query_origin:
forallb(declaration_origin optional_query_entry optional_query_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent optional_query_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
optional_query_entry query=true /\excludes_site(disallowed_parent optional_query_entry(fun _=>false))(fun _=>true)receipt_prefix=true /\
optional_query_entry receipt_prefix=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem receipt_lookup_source {F}(start caller en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start message_continuation caller ->
reached receipt_prefix caller query en ->reached Qz1e.entry_call start query en.
Proof.
intros C Root At;destruct optional_query_origin as(Decl & Parents & Mark & Good & Off).
pose proof(path_code _ _ C _ _ Root)as Cc.
destruct(reached_incoming optional_query_entry (fun _=>false)optional_query_name Decl Parents receipt_prefix caller en query Cc Good Off At Mark)
as(p & u & Visit & _ & [Bad|(f & args & ls & rt & _ & Here & Enter & ->)]);[discriminate Bad|].
exact(reached_trans _ _ _ _ _ _ Root (before_mark_call_origins tx_merge_marker message_continuation caller p u f args query ls rt Visit Here Enter)).
Qed.
End Qz1060.

Module Qz1061.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qze0 Qzfc Qz81 Qz55.
Open Scope N_scope.
Local Opaque evaluate.

Theorem before_mark_clock {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\clock t=clock u.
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
Import Qz630.
End Qz1061.

Module Qz1062.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzcef Qz600 Qz3ac Qz333 Qz5bf.
Lemma scoped_sole_parent {F} root mark parent (wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
mark root=false ->collect_sites(immediate_mark mark)root=[] ->code wrapper=guest_table ->
reached root wrapper q u ->mark q=true ->
exists x,reached root wrapper parent x /\child_run parent x q u.
Proof.
intros ((D & P) & Only & _) Good Off Empty C At Mark.
destruct(reached_incoming mark _ _ D P root wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Visit Here)as I.
unfold guest_sites in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map (collect_decl(immediate_mark mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma scoped_fresh_destination {F} root (wrapper caller:state 64 F)(floor:N) call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)root=true ->
mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qz3ad.writer_family)(functions guestAst)=true) ->
collect_sites(immediate_mark mark)root=[] ->collect_sites(immediate_mark seqmark)root=[] ->output_tail_floor_check root=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=guest_table ->pointer_property(above_floor floor)wrapper ->
reached root wrapper call caller ->
exists dst,has_word caller name dst /\floor<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(scoped_sole_parent root mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(scoped_sole_parent root seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
destruct(observed_output_floor allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(path_code _ _ C _ _ Alloc)as Ce.
unfold bind,packet_alloc_bind in Step;inversion Step;subst;
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(heap_ptr_at en dst)in Old;unfold heap_ptr_at in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Import Qzfe6 Qzfe8.
End Qz1062.

Module Qz1063.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzcef Qz600 Qz3ac Qz333 Qz5bf.
Import Qz5ff Qz1062 Qze6.
Definition storage_hash_args:list(exp 64):=[Var Local(strlit "key");Const(n2w 32);Var Local(strlit "h")].
Definition storage_hash:=Call(Some(None,None))(strlit "keccak256")storage_hash_args.
Definition storage_hash_tail:=match find_binding(strlit "h")(function_body guestFn_ws_get_storage)with
|Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition storage_hash_site(p:prog 64):=match p with Call(Some(None,None)) f [Var Local k;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256") &&bool_decide(k=strlit "key") &&bool_decide(n=n2w 32) &&bool_decide(h=strlit "h")|_=>false end.
Definition storage_hash_seq:=Seq storage_hash storage_hash_tail.
Definition storage_hash_seq_mark(p:prog 64):=match p with Seq a _=>storage_hash_site a|_=>false end.
Definition storage_hash_bind_mark(p:prog 64):=match p with DecCall _ _ _ _ b=>storage_hash_seq_mark b|_=>false end.
Example storage_hash_sources:sole_parent storage_hash_site storage_hash_seq /\sole_parent storage_hash_seq_mark(packet_alloc_bind(strlit "h")32 storage_hash_seq) /\
forallb(excluded_entry storage_hash_bind_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example merge_heap_track:output_tail_floor_check system_incorporate_call=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1063.

Module Qz1064.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz382 Qz1 Qz9d Qz378 Qz62d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz4f Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qzcfc Qz630 Qzab1.
Import Qzfdb Qz1060 Qz1061 Qz1062 Qzfe6 Qz2e9 Qzf7 Qz63 Qzfe5 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz333 Qz3ac Qz5bf Qzfe8 Qz600.
Lemma receipt_decoder_output_args {F}(s:state 64 F) args b ls rt dst:
code s=guest_table ->has_word s(strlit "a")dst ->calls_here decode_call(strlit "decode_account_from_leaf")args ->
Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "acct_out")dst.
Proof.
intros C A Here Enter.
cbn[calls_here]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a"))) with (FLOOKUP(locals s)(strlit "a")) in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal (fun opt=>match opt with Some (_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end)) in Lookup.
symmetry;exact Lookup.
Qed.
End Qz1064.

Module Qz1065.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5ff Qz3ad Qz31b Qz4f Qze3.
Import Qz600 Qz632 Qz3.
Import Qz5fe Qz159 Qzfe4 Qz630.
Import Qz63 Qz5f7 Qz459 Qz454 Qz8b8 Qz8f Qz62d Qz378.
Definition rlp_validator_head(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")|_=>false end.
End Qz1065.

Module Qz1066.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5ff Qz3ad Qz31b Qz4f Qze3.
Import Qz600 Qz632 Qz3.
Import Qz5fe Qz159 Qzfe4 Qz630.
Import Qz63 Qz5f7 Qz459 Qz454 Qz8b8 Qz8f Qz62d Qz378.
Import Qz1063 Qz887 Qz4a.
Definition witness_decoder_head(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq")|_=>false end.
Example witness_decoder_observed:forallb(excluded_entry witness_decoder_head Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1066.

Module Qz1067.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.


Import Qz8c2 Qz679.
Import Qz8c3 Qz1c6.
Import Qz8c4 Qz680 Qz682.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz8d5 Qz173.
Import Qz8d7 Qze0.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qz64f Qz629.
Local Abbreviation storage_get := (function_body guestFn_get_pre_tx_storage).
Definition after_storage_mark := match storage_get with DecCall _ _ _ _ (Seq _ (Seq _ q)) => q | _ => Skip end.
Lemma storage_lookup_return_frame {F}(s t:state 64 F) v:code s=guest_table ->
evaluate(function_body guestFn_stor_lookup,s)=(Some(panSem.Return v),t) ->state_frame t=state_frame s.
Proof.
intros C Run;set (p:=function_body guestFn_stor_lookup) in *.
refine(checked_normal_frame_control p s (fun st=>st=state_frame s) C (fun _=>false)
(fun f=>bool_decide(f=strlit "htab_get")) _ ltac:(intros q H;discriminate H) p eq_refl s t _ (reached_root _ _) Run I eq_refl).
intros f vs q ls rt H L entry finish r At E Initial;apply bool_decide_spec in H;subst f.
lookup_merge_table_body L (function_body guestFn_htab_get).
rewrite(get_return_frame entry finish r (path_code _ _ C _ _ At) E);exact Initial.
Qed.
Theorem storage_lookup_frame_reached_read {F} root (start s t:state 64 F) addr val:
reached root start storage_get s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(storage_get,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(storage_lookup_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load (Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip)(Seq record_call after_storage_mark),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call after_storage_mark,after)=(Some(panSem.Return val),last))in Tail.
destruct(returning_sequence record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start (Seq record_call after_storage_mark) after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_storage_mark before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:Qz81.entry_call after (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K|auto]]]]].
Qed.
End Qz1067.

Module Qz1068.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17b Qz17c Qz318 Qz4c2 Qz48d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Closed.
Variable tag:mlstring.
Variable allowed:funname->bool.
Definition exception_leaf (p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>false
|panLang.Break|panLang.Continue|Primitive _ _ _=>false
|_=>negb(avoids_exception tag (fun _=>false) p) end.
Hypothesis table_closed:forallb(excluded_entry exception_leaf allowed)(functions guestAst)=true.
Local Lemma leaf_contracts {F} (f:funname)(vs:list(panSem.v 64)) b ls rt:
(fun _:funname=>false) f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@excludes_tag tag F b.
Proof. discriminate 1. Qed.
Lemma closed_exception_free {F}(x:prog 64*state 64 F):
code(snd x)=guest_table ->excludes_site exception_leaf allowed(fst x)=true ->
forall err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q err t E.
assert(Desc:forall q u,child_run p st q u ->forall z,evaluate(q,u)<>(Some(Exception tag err),z)).
{ intros q u Step;apply(IH(q,u)(child_decreases _ _ _ _ Step)).
- exact(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root p st) Step)).
- exact(exclusion_step _ _ table_closed _ _ _ _ Cs Step Q). }
assert(Leaf:avoids_exception tag (fun _=>false) p=true ->False).
{ intros Safe;exact(@avoids_exception_sound tag (fun _=>false) (@leaf_contracts) F p Safe st t err Cs E). }
clear IH;destruct p;try solve[apply Leaf;cbn [excludes_site exception_leaf] in Q;
rewrite Bool.andb_true_r,Bool.negb_involutive in Q;exact Q].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try discriminate E.
all:try solve[destruct(OPT_MMAP _ _) as [vs|] in E;[destruct(pan_primop _ _) in E;[destruct(is_valid_value _ _ _ _) in E|]|];discriminate E].
- destruct(eval st e) as [v|] eqn:V;[|discriminate E];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ B).
- destruct(evaluate(p1,st)) as [[res|] u] eqn:L.
+ injection E as -> <-;exact(Desc _ _ (seq_left_run _ _ _) _ L).
+ exact(Desc _ _ (seq_right_run _ _ _ _ L) _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate E;pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by(intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ R)].
all:exact(Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto)) _ E).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res as [| | | |val|label exn|event]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct o as [[[[k name]|] h]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
+ pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) u) as D.
destruct o as [[dst [[caught [binding body]]|]]|];try solve[injection E as -> -> _;exact(D B)].
destruct(bool_decide(label=caught)) eqn:T;[apply bool_decide_spec in T;subst caught|injection E as -> -> _;exact(D B)].
destruct(FLOOKUP(eshapes st)label) as [shape|] eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E];apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ E).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock st=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Ent:entry_call st m0 l b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res|];try discriminate E.
+ destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
exact(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent B S T) _ Tail).
+ injection E as -> -> _;exact(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Ent) _ B).
Qed.
End Closed.
End Qz1068.

Module Qz1069.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Definition receipt_helper_names:=map strlit ["create_ether";"encode_receipt";"clear_account_preserving_balance"].
Definition receipt_helper_family:=map strlit [
"_rlp_validate_items_body";"acct_copy";"acct_empty";"acct_is_empty";"acct_new";
"add_to_bloom";"alloc";"clear_account_preserving_balance";"create_ether";"decode_account_from_leaf";
"destroy_account";"destroy_storage";"encode_logs";"encode_receipt";"get_account";
"get_account_optional";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_del";
"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";
"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";
"jset";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";
"logs_bloom";"logs_encoded_bound";"memcpy";"memeq";"memzero";
"modify_state_commit";"mpt_fail";"record_pre_state_read";"rlp_be_len";"rlp_decode_fully";
"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_fail";"rlp_finish_list";
"rlp_header_len";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_header_len";"rlp_list_to_slices";"rlp_put_be";"rlp_read_length";
"rlp_validate_items";"rlp_write_header";"scratch_alloc";"scratch_mark";"scratch_release";
"set_account";"sk_make";"trap_with";"trie_lookup";"trie_walk";
"u256_add";"u256_is_zero";"ws_account_leaf";"ws_get_account_optional"].
Definition receipt_family_member (f:funname):=existsb(fun k=>bool_decide(f=k))receipt_helper_family.
Example checked_receipt_family:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))receipt_family_member)(functions guestAst)=true /\
forallb receipt_family_member receipt_helper_names=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1069.

Module Qz106a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz382 Qz1 Qz9d Qz378 Qz62d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).




Example lookup_nibble_arguments:
forallb(excluded_entry invalid_key_copy receipt_family_member)(functions guestAst)=true /\
excludes_site invalid_key_copy receipt_family_member query=true /\keeps_key nibble_key after_mpt_calls receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz106a.

Module Qz106b.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz382 Qz1 Qz9d Qz378 Qz62d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Import Qzfe2 Qz64f Qz106a Qz8f Qz1c6 Qz2ac.
Definition walk_key_tail:prog 64:=Call None(strlit "trie_walk")[Var Local(strlit "root");Var Global nibble_key;Const(n2w 64)].
Example walk_keeps_cells:checked_frame_control writes_global(frame_call(fun _=>false)8)walk_key_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qz106b.

Module Qz106c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz382 Qz1 Qz378 Qz62d Qz32a Qz32b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3 Qz333 Qz3ac Qz3ad.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Definition lookup_family_member f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"_rlp_validate_items_body";"alloc";"decode_account_from_leaf";"get_account_optional";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";
"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";
"memeq";"memzero";"mpt_fail";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"trap_with";"trie_lookup";"trie_walk";
"ws_account_leaf";"ws_get_account_optional"]).
Example only_lookup_hash:forallb(excluded_entry other_dispatch_hash lookup_family_member)(functions guestAst)=true /\
excludes_site other_dispatch_hash lookup_family_member query=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition receipt_sponge {F}(s:state 64 F)(base:word 64):=w2n sponge_frontier<=w2n base /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Example fixed_receipt_sponge:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->
keeps_key k after_keccak_init message_wrapper=true /\keeps_key k after_keccak_init receipt_prefix=true /\scratch_key_table k=true.
Proof. intros k[<-|[<-|[]]];vm_compute;repeat split;reflexivity. Qed.
Theorem returned_receipt_sponge {F}(start wrapper ret:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start message_wrapper wrapper ->
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord base)),ret) ->receipt_sponge ret base.
Proof.
intros M B Enter Run;pose proof(path_code _ _ (proj1 M) _ _ Enter)as C.
destruct(message_buffer_allocated _ _ _ C Run)as(out & V & Hp & _);unfold ValWord in V;injection V as <-.
destruct(wrapper_sponge_region start wrapper base M B Enter Hp)as(Floor & Layout).
destruct(Layout _ _ (reached_root _ _))as(St & Pad & Rest).
assert(Keep:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals ret)k=FLOOKUP(globals wrapper)k).
{ intros k Name;destruct(fixed_receipt_sponge k Name)as(G & _ & T);exact(run_keeps_key _ _ T (message_wrapper,wrapper) C G _ _ Run). }
split;[exact Floor|unfold keccak_scratch_layout;rewrite(Keep _ ltac:(left;reflexivity)),(Keep _ ltac:(right;left;reflexivity));auto].
Qed.


Lemma exact_account_hash p:hash_site p=true ->p=account_hash.
Proof.
destruct p;try discriminate 1;unfold hash_site;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F & A) & N) & H);apply bool_decide_spec in F,A,N,H;subst;reflexivity.
Qed.
End Qz106c.

Module Qz106d.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5ff Qz3ad Qz31b Qz4f Qze3.
Import Qz600 Qz632 Qz3.
Import Qz5fe Qz159 Qzfe4 Qz630.
Import Qz63 Qz5f7 Qz459 Qz454 Qz8b8 Qz8f Qz62d Qz378.
Import Qz1063 Qz887 Qz4a.
Import Qz1066 Qz1067.
Example storage_suffix_tracks_floor:output_tail_floor_check after_storage_mark=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_witness_decoder_word {F}(start suffix en t:state 64 F) cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_storage_mark suffix ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->88<=w2n a ->
reached after_storage_mark suffix(function_body guestFn_decode_witness_to_mpt)en ->
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return rv),t) ->lower<=clock en ->
memory t a=memory en a.
Proof.
intros M B Root U P H Hi Old Low Here Run Time.
destruct(observed_output_floor witness_decoder_head after_storage_mark suffix en _ (w2n cap)
witness_decoder_observed (path_code _ _ (proj1 M) _ _ Root) storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _) Hi))) Here eq_refl)as(hp & Ptr & Grow & Top).
pose proof(reached_trans _ _ _ _ _ _ Root Here)as At.
assert(A:guest_arenas en).
{ eapply(paired_source_arena witness_decoder_head start en (function_body guestFn_decode_witness_to_mpt) lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h & frame & sp & Ps & Ord);pose proof(proj1 Ps)as L;rewrite Ptr in L;injection L as <-.
apply(public_decoder_old_heap en t hp frame sp rv a (path_mapped _ _ _ _ M At) Ps Ord Run);[lia|].
intro Eq;apply(f_equal w2n)in Eq;change(w2n a=24)in Eq;lia.
Qed.

Import Qz1065 Qz106b Qz106a Qz42 Qz150 Qz9d Qz67 Qzfe2 Qz64f Qze0 Qz382 Qz378 Qz106c.
Theorem storage_validator_word {F}(start en t:state 64 F) a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_rlp_validate_items)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n a+8<=w2n heap_limit ->lower<=clock en ->
evaluate(function_body guestFn_rlp_validate_items,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros M B At U P Low Cut Run.
assert(A:guest_arenas en).
{ eapply(paired_source_arena rlp_validator_head start en (function_body guestFn_rlp_validate_items)lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h & frame & sp & Ptr & Ord).
destruct(validate_items_restores_frame en t h frame sp rv (path_mapped _ _ _ _ M At) Ptr Ord Run)as(_ & (_ & _ & Cells) & _).
apply Cells;change(w2n a+8<=scratchStart)in Low;destruct Ord as(_ & _ & Floor & _);lia.
Qed.
Import extra.
Import Qz4f5 Qz8e9 Qz4a Qz41a Qz40 Qzaac Qz1c6.
Lemma storage_trie_word {F}(s t:state 64 F)buf a rv:
code s=guest_table ->FLOOKUP(globals s)nibble_buffer=Some(ValWord buf) ->w2n buf+64<=w2n a ->
evaluate(function_body guestFn_trie_lookup,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C K Low Run;pose proof(w2n_lt a)as Fit.
destruct(returning_sequence (Call(Some(None,None))(strlit "key_to_nibbles")trie_key_args) walk_key_tail s t rv eq_refl Run)as(u & Put & Walk).
pose proof(evaluate_code_invariant _ _ _ _ Put)as Cu.
assert(After:memory t a=memory u a).
{ exact(checked_returning_heap_frame walk_key_tail u (word_points_to a(memory u a)) (fun _=>false) 8 _ (eq_trans Cu C) ltac:(intros f vs b ls rt Bad;discriminate Bad) walk_keeps_cells u t rv (reached_root _ _) Walk eq_refl). }
rewrite After.
destruct(ordinary_call_exit _ _ _ _ _ Put Logic.I)as(vs & b & ls & rt & val & z & Args & Look & Done & _ & ->).
change(FLOOKUP(globals s)nibble_buffer=Some(ValWord buf))in K.
cbn [trie_key_args extra.OPT_MMAP eval]in Args;rewrite K in Args;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[x|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Done with evaluate(_,?st)=_=>destruct(nibble_output_range st z buf(n2w 32)val eq_refl eq_refl
ltac:(change(36<18446744073709551616);lia) ltac:(change(w2n buf+64<=dimword 64);lia) Done)as(_ & Keep)end.
apply Keep;right;change(w2n buf+64<=w2n a);exact Low.
Qed.
End Qz106d.

Module Qz106e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz382 Qz1 Qz9d Qz378 Qz62d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz4f Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qzcfc Qzab1.
Import Qzfdb Qz1060 Qz1061 Qz1062 Qzfe6 Qz2e9 Qzf7 Qz63 Qzfe5 Qze0 Qzfc Qz5f7 Qz2ac Qz333 Qz3ac Qz5bf Qzfe8 Qz600.
Import Qz5ff Qz1063 Qz1064 Qz1065 Qz630 Qz628 Qzfe4.
Import Qz106d Qz1067 Qzcef.
Theorem storage_account_decoder_word {F}(start suffix u t:state 64 F) cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_storage_mark suffix ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall key,List.In key root_constants ->global_word start key) ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->
reached after_storage_mark suffix decoder_body u ->evaluate(decoder_body,u)=(Some(panSem.Return rv),t) ->lower<=clock u ->
memory t a=memory u a.
Proof.
intros M B Root U P Constants Hp Hi Old At Run Cut.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Floor:pointer_property(above_floor(w2n cap))suffix)by(exists cap;split;[exact Hp|lia]).
destruct checked_decoder_header as(Decl & Parents & Mark).
destruct(reached_incoming decoder_header (fun _=>false)decoder_name Decl Parents after_storage_mark suffix u decoder_body C eq_refl eq_refl At Mark)
as(site & v & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
assert(Mat:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mat)as ->.
assert(Fresh:exists dst,has_word v(strlit "a")dst /\w2n cap<=w2n dst /\w2n dst+56<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix v (w2n cap) decode_call decode_tail (strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj2 decode_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & A & Low & End).
pose proof(receipt_decoder_output_args v args _ ls rt dst (path_code _ _ C _ _ Visit) A Here Enter)as Name.
pose proof Enter as(vs & Args & Look & Tick).
assert(Arenas:guest_arenas v).
{ refine(paired_source_arena decode_site start v decode_call lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl All _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- change(lower<=clock v-1)in Cut;lia. }
destruct Arenas as(h & f & sc & Ps & O).
destruct(observed_output_floor decode_site after_storage_mark suffix v decode_call _ decoder_call_allocations C storage_suffix_tracks_floor Floor Visit eq_refl)as(hp & Heap & Above & Top).
pose proof(proj1 Ps)as Ph;rewrite Heap in Ph;injection Ph as <-.
refine(older_decoder_cell start v t decode_call args decoder_body ls rt rv a dst M B All Here Enter Constants Name ltac:(lia) ltac:(pose proof(w2n_lt heap_limit);lia) _ Run).
exists hp,f,sc;split;[exact Ps|split;[exact O|lia]].
Qed.
End Qz106e.

Module Qz106f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz382 Qz1 Qz378 Qz62d Qz32a Qz32b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3 Qz333 Qz3ac Qz3ad.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1063 Qz1052 Qz629 Qz106c.
Definition reader_hash_member f:=existsb(fun k=>bool_decide(f=k))(map strlit["_decode_step";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"compact_to_nibbles";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"_decode_witness_node";"_rlp_validate_items_body";"alloc";"bswap64";"decode_account_from_leaf";"decode_witness_to_mpt";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_from_be";"ws_account_leaf";"ws_get_account_optional";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"]).
Definition other_reader_hash(p:prog 64):=match p with Call _ f _ |DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256") && negb(hash_site p ||storage_hash_site p)|_=>false end.
Example reader_hash_entries:forallb(excluded_entry other_reader_hash reader_hash_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Lemma reader_hash_kind {F} root(en caller:state 64 F)site args:code en=guest_table ->
excludes_site other_reader_hash reader_hash_member root=true ->reached root en site caller ->
calls_here site(strlit "keccak256")args ->hash_site site=true \/storage_hash_site site=true.
Proof.
intros C Check At Here;pose proof(excluded_reach _ _ reader_hash_entries _ _ _ _ C Check At)as Good.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
lazymatch type of Good with other_reader_hash ?p=false =>change(negb(hash_site p ||storage_hash_site p)=false)in Good end;apply Bool.negb_false_iff in Good;apply Bool.orb_true_iff;exact Good.
Qed.
End Qz106f.

Module Qz1070.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz382 Qz1 Qz378 Qz62d Qz32a Qz32b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3 Qz333 Qz3ac Qz3ad.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1063 Qz106c.
Definition reader_hash_args(key:mlstring)(n:N):list(exp 64):=[Var Local key;Const(n2w n);Var Local(strlit "h")].
End Qz1070.

Module Qz1071.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz382 Qz1 Qz378 Qz62d Qz32a Qz32b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3 Qz333 Qz3ac Qz3ad.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1063 Qz1052 Qz629.
Import Qz31b Qz5d5 Qz330 Qz2e9 Qzf7 Qz106f Qz1070 Qz106c Qz5ff Qzfe4.
Lemma exact_storage_hash p:storage_hash_site p=true ->p=storage_hash.
Proof.
destruct p;try discriminate 1;unfold storage_hash_site;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F & A) & N) & O);apply bool_decide_spec in F,A,N,O;subst;reflexivity.
Qed.
End Qz1071.

Module Qz1072.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz382 Qz1 Qz378 Qz62d Qz32a Qz32b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3 Qz333 Qz3ac Qz3ad.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Qz1063 Qz106c.
Import Qz1071 Qz106f Qz1070 Qz1067 Qz106d Qzab2 Qz318 Qz44a Qz44e Qz41a Qz450 Qz0 Qz608 Qz44d.
Example early_storage_hash_exclusion:forallb(excluded_entry storage_hash_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_storage_hash {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site storage_hash_site early_calls a=true ->storage_hash_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_storage_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_storage_hash_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
storage_hash_site p=true ->reached Qz1e.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_storage_hash first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_storage_hash sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_storage_hash sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Lemma reader_hash_older_word {F}(caller t:state 64 F)key n dst a ls rt ret:
code caller=guest_table ->n<2^64 ->has_word caller(strlit "h")dst ->w2n a+8<=w2n dst ->w2n dst+32<=w2n heap_limit ->
w2n sponge_frontier<=w2n a ->keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->Qz81.entry_call caller(strlit "keccak256")(reader_hash_args key n)hash_body ls rt ->
evaluate(hash_body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
memory t a=memory(set_locals ls(dec_clock caller))a.
Proof.
intros C Len Out Low End Floor (St & Pad & As_ & Ap & Rs & Rp)(vs & A & L & Tick) Run.
cbn [reader_hash_args extra.OPT_MMAP eval]in A;unfold has_word in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)key)as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address dst n ret
C St Pad eq_refl eq_refl Len As_ Ap
ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem storage_witness_hash_word {F}(start suffix u t:state 64 F) cap a rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_storage_mark suffix ->
heap_ptr_at suffix cap ->w2n cap<=w2n heap_limit ->w2n a+8<=w2n cap ->w2n sponge_frontier<=w2n a ->
reached after_storage_mark suffix hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Floor:pointer_property(above_floor(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(reached_incoming sponge_header (fun _=>false)sponge_name Decl Parents after_storage_mark suffix u hash_body C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
pose proof(path_code _ _ C _ _ Visit)as Cc.
destruct(reader_hash_kind after_storage_mark suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply exact_account_hash in Hsh;subst site;cbn[calls_here]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,has_word caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix caller (w2n cap) account_hash hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(reader_hash_older_word caller t (strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity) D ltac:(lia) Top Low (source_account_hash_workspace start caller account_hash M B eq_refl All) Enter Run).
- apply exact_storage_hash in Hsh;subst site;cbn[calls_here]in Here;destruct Here as[_ <-].
assert(Fresh:exists dst,has_word caller(strlit "h")dst /\w2n cap<=w2n dst /\w2n dst+32<=w2n heap_limit).
{ apply(scoped_fresh_destination after_storage_mark suffix caller (w2n cap) storage_hash storage_hash_tail (strlit "h")32 storage_hash_site storage_hash_seq_mark storage_hash_bind_mark);
first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst & D & New & Top).
exact(reader_hash_older_word caller t (strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity) D ltac:(lia) Top Low (source_storage_hash_workspace start caller storage_hash M B eq_refl All) Enter Run).
Qed.
End Qz1072.

Module Qz1073.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qz35 Qz40 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.
Import Qz318.
Import Qz649 Qz61c Qz1067.
Definition storage_reader_names:=Eval vm_compute in grow_preparation 18 [strlit "ws_get_storage"].
Definition storage_reader f:=negb(bool_decide(f=strlit "htab_set")) && existsb(fun k=>bool_decide(f=k))storage_reader_names.
Definition cache_free_body:=excludes_site setter_header storage_reader.
Definition cache_body:=function_body guestFn_ws_storage_trie.
Definition cache_call_check(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_storage_trie")||excluded_entry setter_header storage_reader d.
Example closed_cache_call_check:forallb cache_call_check(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_decl:FLOOKUP guest_table(strlit "ws_storage_trie")=Some([(strlit "root",One)],(cache_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma cache_table_entry fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb cache_call_check fs=true ->
f<>strlit "ws_storage_trie" ->storage_reader f=true ->cache_free_body b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [v|] eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold cache_call_check,excluded_entry in T;cbn [fst snd] in T;rewrite A in T;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma enter_cache_or_safe {F}(s:state 64 F) f args b ls rt:code s=guest_table ->Qz81.entry_call s f args b ls rt ->storage_reader f=true ->cache_free_body b=true \/b=cache_body.
Proof.
intros C (vs & _ & L & _) A;destruct(decide(f=strlit "ws_storage_trie")) as [->|N];[right;exact(mapped_body _ _ _ _ _ _ _ _ _ C cache_decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q sh]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(cache_table_entry _ _ _ _ _ D closed_cache_call_check N A).
Qed.
Lemma cache_path_step {F} p (s:state 64 F) q u:code s=guest_table ->child_run p s q u ->cache_free_body p=true ->cache_free_body q=true \/q=cache_body.
Proof.
intros C Step;destruct Step;unfold cache_free_body;cbn [excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as [_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(enter_cache_or_safe _ _ _ _ _ _ C H);destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(enter_cache_or_safe _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem storage_cache_dominates_setter {F}(start s:state 64 F):code start=guest_table ->
reached after_storage_mark start (function_body guestFn_htab_set) s ->exists en,reached after_storage_mark start cache_body en /\reached cache_body en (function_body guestFn_htab_set) s.
Proof.
intros C R;assert(All:forall p u,reached after_storage_mark start p u ->cache_free_body p=true \/exists en,reached after_storage_mark start cache_body en /\reached cache_body en p u).
{ intros p u Site;induction Site;[left;reflexivity|].
destruct IHSite as [Safe|(en & At & Within)].
- destruct(cache_path_step _ _ _ _ (path_code _ _ C _ _ Site) H Safe) as [S| ->];[left;exact S|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R) as [Bad|Ok];[discriminate Bad|exact Ok].
Qed.
End Qz1073.

Module Qz1074.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qz35 Qz40 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.
Import Qz318.
Import Qz61c Qz1067.
Import Qz1073 Qz651 Qz1031 Qz31f Qz32b Qz649 Qz1 Qze3 Qz44a.
Import extra.
Definition cache_helpers:=Eval vm_compute in grow_preparation 18 [strlit "htab_get";strlit "decode_witness_to_mpt";strlit "htab_set"].
Definition cache_helper f:=existsb(fun k=>bool_decide(f=k))cache_helpers.
Definition cache_writer (p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>named_setter f|_=>false end.
Definition cache_operand (args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "t")|_=>false end.
Definition bad_operand (p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(cache_operand args)|_=>false end.
Definition cache_tail:=match function_body guestFn_ws_storage_trie with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition cache_source:=(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 32)]):exp 64).
Example cache_operands_checked:
forallb(excluded_entry cache_writer cache_helper)(functions guestAst)=true /\
forallb(excluded_entry bad_operand cache_helper)(functions guestAst)=true /\
excludes_site bad_operand cache_helper cache_body=true /\local_path_check(strlit "t")cache_helper cache_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem scoped_storage_cache_setter_source {F}(cache en:state 64 F):
code cache=guest_table ->reached cache_body cache (function_body guestFn_htab_set)en ->
exists tab key value,eval cache cache_source=Some(ValWord tab) /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")value.
Proof.
intros Code Path.
destruct setter_incoming_checked as [Decl Parent].
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parent cache_body cache en (function_body guestFn_htab_set)
Code eq_refl eq_refl Path eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Lookup & Tick) & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
destruct cache_operands_checked as(NoWriter & Safe & Root & Locals).
pose proof(excluded_reach _ _ Safe _ _ _ _ Code Root Site)as Ok.
assert(Mark:cache_writer site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Arg:cache_operand args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[bad_operand named_setter]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(path_code _ _ Code _ _ Site)in Lookup.
destruct(setter_lookup_words _ _ _ Lookup)as(tab & key & value & -> & T & K & V).
assert(Bound:has_word caller(strlit "t")tab).
{ destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[cache_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E. }
exists tab,key,value;split;[|auto].
destruct(reach_first _ _ _ _ Site)as[(<- & _)|(part & st & Step & Rest)];[discriminate Mark|].
change(child_run (Dec(strlit "t")One cache_source cache_tail)cache part st)in Step;inversion Step;subst.
pose proof(checked_local_at_site cache_writer cache_helper (strlit "t") cache_tail (set_var (strlit "t") val cache) NoWriter Code Locals site caller Rest Mark)as Same.
unfold has_word in Bound;rewrite Same in Bound;cbn[set_var set_locals locals]in Bound;rewrite FLOOKUP_UPDATE in Bound;injection Bound as <-;assumption.
Qed.

Theorem storage_cache_setter_source {F}(s t:state 64 F):
code s=guest_table ->reached after_storage_mark s (function_body guestFn_htab_set)t ->
exists cache tab key value,reached after_storage_mark s cache_body cache /\
eval cache cache_source=Some(ValWord tab) /\has_word t(strlit "t")tab /\has_word t(strlit "key")key /\has_word t(strlit "value")value.
Proof.
intros C At.
destruct(storage_cache_dominates_setter s t C At)as(cache & EnterCache & Path).
destruct(scoped_storage_cache_setter_source cache t (path_code _ _ C _ _ EnterCache) Path)
as(tab & key & value & Read & T & K & V).
exists cache,tab,key,value;exact(conj EnterCache(conj Read(conj T(conj K V)))).
Qed.
End Qz1074.

Module Qz1075.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qzfe2 Qz64f Qz1052 Qz629 Qz627 Qz17b.
Definition index_query_leaf(f:funname):=existsb(fun k=>bool_decide(f=k))
(map strlit["htab_set";"decode_account_from_leaf";"trie_lookup";"keccak256";"decode_witness_to_mpt";"rlp_validate_items"]).
End Qz1075.

Module Qz1076.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz1055 Qz378 Qzc08 Qz670 Qz4a Qze98 Qz18 Qz3ab Qz5ff Qze97 ProtectedGlobal Qzcd8 Qze99 Qz184 Qzd4 Qz3 Qz17c.
Import Ast.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Open Scope N_scope.


Import Qz81 Qz1 Qz159.
Definition retained_read_regions bs r b n:Prop:=(b=bs /\n=80) \/instance_segments r b n.
End Qz1076.

Module Qz1077.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97 Qz8eb.
Import Qz1055 Qzeed Qzebc Qzef0 Qz1056.
Import Qz106e Qz106d Qz1072 Qz1067 Qz1074 Qz1073 Qz1075 Qz1076 Qzfe2 Qz64f Qz629 Qz649 Qz18 Qzefe Qz5bf Qz3ac Qz333 Qz600 Qz0 Qz1e Qz54 Qzef Qz378 Qz632 Qz630 Qz3de Qzcfc.
Local Abbreviation body:=after_storage_mark.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Definition storage_cache_sites {F}(suffix:state 64 F) regions:=
forall origin en tab,reached body suffix cache_body origin ->eval origin cache_source=Some(ValWord tab) ->
reached body suffix setter en ->has_word en(strlit "t")tab ->
exists hp cache,heap_ptr_at en hp /\table_address cache=tab /\reusable_instance_ready en hp cache /\apart_from regions cache.

Theorem storage_suffix_word input ctxt s0 k sys s t rv bs cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n a ->
(exists b n,regions b n /\contained_word b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
storage_cache_sites s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Bs Floor Low (b & n & Region & Cell & BL & Size & Top) Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C;pose proof Cell as [Lo End].
refine(checked_returning_heap_frame body s (word_points_to a(memory s a)) index_query_leaf 14 body C _ ltac:(vm_compute;reflexivity) s t rv (reached_root _ _) Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold index_query_leaf in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(storage_cache_setter_source s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(observed_output_floor table_set_entry_observer body s en setter (w2n cap) setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi))) Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(reusable_set_segment en z hp row key value val Ready Ptr Limit (path_mapped _ _ _ _ M All) T K V Done b n a BL Size ltac:(lia) (proj1(apart_as_segments _ _)Sep b n Region) Cell).
- lookup_merge_table_body Look (function_body guestFn_decode_account_from_leaf).
exact(storage_account_decoder_word start s en z cap a lower val M Base Root U P (installed_root_constants _ _ _ k D) H Hi ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
destruct(initialized_system_nibble_order input ctxt s0 k sys _ en D Sys (reached_trans _ _ _ _ _ _ At Here))as(owner & nib & B & N & Order).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) body s _ en C eq_refl Here)),Bs in B;injection B as <-.
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) N ltac:(lia) Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(storage_witness_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_decode_witness_to_mpt).
exact(storage_witness_decoder_word start s en z cap a lower val M Base Root U P H Hi ltac:(lia) ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.
End Qz1077.

Module Qz1078.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97 Qz8eb.
Import Qz1055 Qzeed Qzebc Qzef0 Qz1056.
Import Qz1077 Qz1067 Qz1076.
Theorem storage_witness_retains_read_index input ctxt s0 k sys en last lower bs bo out hp r rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
retained_read_row en hp bo out bs r ->truncate_row en hp r ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(table_address r) ->
storage_cache_sites en (retained_read_regions bs r) ->
evaluate(after_storage_mark,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists next,heap_ptr_at last next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
truncate_row last next r /\retained_read_row last next bo out bs r.
Proof.
intros D start Sys Here U P Row Link Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Row as(Bs & (SlotD & SlotV) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
assert(Old:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower (retained_read_regions bs r) D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L & Width & Wide & Content);exact(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg). }
destruct(returning_marked_heap_floor after_storage_mark en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(New:truncate_row last next r).
{ apply(widen_truncate_row last hp next r (proj1 Span));apply(truncate_row_segments en last hp r Link Dom Byte).
intros b n a Seg [Low End];destruct Ready as(L & Width & Wide & Content).
destruct(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg)as(_ & _ & Fit).
apply(Old b n a (or_intror Seg)(conj Low End)). destruct Content as(_ & _ & _ & _ & _ & pos & nx & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[exact New|]]]].
split;[rewrite(run_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (after_storage_mark,en) C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Old bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold contained_word|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact(proj1 New)|auto]]]].
Qed.
End Qz1078.

Module Qz1079.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz184 Qze97 Qzc08 Qz670 Qzc06.
Open Scope N_scope.

Import Qz1055.
Import Qz54 Qze98 Qzd4.
Lemma retained_read_row_frame {F}(s t:state 64 F) cap bo out bs r:
state_frame t=state_frame s ->retained_read_row s cap bo out bs r ->retained_read_row t cap bo out bs r.
Proof.
intros Frame (Bs & (D & W) & BL & BH & Lo & (Base & Width & Wide & Content) & Stride & Outside & Miss & Sep).
pose proof(f_equal (@memory 64 F) Frame)as Mem;change(memory t=memory s)in Mem.
pose proof(f_equal (@globals 64 F) Frame)as Gl;change(globals t=globals s)in Gl.
pose proof(f_equal (@memaddrs 64 F) Frame)as Dom;change(memaddrs t=memaddrs s)in Dom.
pose proof(f_equal (@be 64 F) Frame)as Byte;change(be t=be s)in Byte.
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold gas_cell in *;now rewrite Mem]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[|auto]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t cap cap _ _ _ (table_lanes r) _ Content (N.le_refl _) Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qz1079.

Module Qz107a.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qz104b.
Lemma index_norm_apart_key {F} root(start:state 64 F)a buf rec p:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
index_key_piece p ->index_norm root start a buf rec p.
Proof.
intros M Fit Away Piece s t At K R Run.
destruct(builder_key_piece_frame s t buf p Piece (path_code _ _ (proj1 M) _ _ At) K Fit Run)as(_ & Words).
apply Words;exact Away.
Qed.
Theorem fill_index_record_apart {F}(storage:bool)root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->w2n a+8<=w2n rec ->w2n rec+index_width storage<=dimword 64 ->
(forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
index_ret root start a buf rec(index_fields storage).
Proof.
intros M Buffer Key Old Fit Setter;destruct storage;cbn [index_width] in Fit;
cbn [index_fields allocated_index_fields function_body guestFn_idx_start_account guestFn_idx_start_storage body].
all:repeat first[apply index_ret_seq;[reflexivity|reflexivity|reflexivity| |]|apply index_norm_seq;[reflexivity|reflexivity| |]|
apply index_norm_if|apply index_return|
solve[apply(index_norm_apart_key root start a buf rec _ M Buffer Key);unfold index_key_piece;auto 6]|
solve[apply(index_norm_set root start a buf rec M Setter)]|
solve[eapply(index_norm_store root start a buf rec _ M Old Fit 0);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Fit 8);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Fit 16);lia]|
solve[eapply index_norm_copy;first[exact M|exact Old|exact Fit|lia];lia]|
solve[eapply index_norm_zero;first[exact M|exact Key|exact Old|exact Fit|lia]]].
all:intros st t At K R Run.
all:first[exact(index_record_zero st t rec a (path_code _ _ (proj1 M) _ _ At) R Fit Old Run)|
eapply(index_record_copy st t rec _ a (path_code _ _ (proj1 M) _ _ At) R Fit Old);exact Run].
Qed.
End Qz107a.

Module Qz107b.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qz104b Qz1051 Qz629 Qz488.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz107a Qz1052.
Import Qz1079.
Definition builder_read_name(storage:bool):=if storage then strlit "get_pre_tx_storage" else strlit "get_pre_tx_account".
Definition builder_read_body(storage:bool):=function_body(if storage then guestFn_get_pre_tx_storage else guestFn_get_pre_tx_account).
Definition builder_read_bind(storage:bool):=
DecCall(if storage then strlit "v" else strlit "pre")(if storage then Comb[One;One;One;One] else One)(builder_read_name storage)
(if storage then [Var Local(strlit "addr");Var Local(strlit "key")] else [Var Local(strlit "addr")])(index_record_alloc storage).
Theorem builder_after_getter {F}(storage:bool)root(start s t:state 64 F) addr buf rv:
code start=guest_table ->reached root start(builder_read_bind storage)s ->
has_word s(strlit "addr")addr ->has_word s(strlit "kb")buf ->
evaluate(builder_read_bind storage,s)=(Some(panSem.Return rv),t) ->
exists getter mid pre last val,reached root start(builder_read_body storage)getter /\
state_frame getter=state_frame s /\has_word getter(strlit "addr")addr /\
evaluate(builder_read_body storage,getter)=(Some(panSem.Return val),mid) /\
reached root start(index_record_alloc storage)pre /\state_frame pre=state_frame mid /\
has_word pre(strlit "kb")buf /\evaluate(index_record_alloc storage,pre)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\clock t=clock last /\clock last<=clock mid.
Proof.
intros C At Addr Buf Run;unfold builder_read_bind in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(path_code _ _ C _ _ At)in Look.
destruct storage;cbn[builder_read_name]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args.
- destruct(FLOOKUP(locals s)(strlit "key"))as[key|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(builder_read_body true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
- injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_account")=Some([(strlit "addr",One)],(builder_read_body false,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
Qed.
End Qz107b.

Module Qz107c.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97 Qz8eb.
Import Qz1055 Qzeed Qzebc Qzef0 Qz1056.
Import Qzcdb Qz630 Qz1079 Qzf83.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
End Qz107c.

Module Qz107d.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97 Qz8eb.
Import Qz1055 Qzeed Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz630 Qz1079 Qzf83.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
End Qz107d.

Module Qz107e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qz35 Qz40 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.
Import Qz318.
Import Qz61c Qz1067.
Import Qz1073 Qz651 Qz1031 Qz31f Qz32b Qz649 Qz1 Qze3 Qz44a.
Import extra.
Import Qz1052 Qz629 Qz2e9.
Definition builder_index_name(storage:bool):=if storage then strlit "bal_idx_stor" else strlit "bal_idx_accts".
Definition builder_fill_names:=Eval vm_compute in grow_preparation 18 [strlit "alloc";strlit "memzero";strlit "memcpy";strlit "st_le64";strlit "htab_set"].
Definition builder_fill_member f:=existsb(fun k=>bool_decide(f=k))builder_fill_names.
Definition builder_operand storage (args:list(exp 64)):=match args with Var Global k::_=>bool_decide(k=builder_index_name storage)|_=>false end.
Definition other_builder_operand storage(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(builder_operand storage args)|_=>false end.
Example builder_fill_targets storage:
forallb(excluded_entry(other_builder_operand storage)builder_fill_member)(functions guestAst)=true /\
excludes_site(other_builder_operand storage)builder_fill_member(index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_fill_setter_source {F}storage (s en:state 64 F):
code s=guest_table ->reached(index_record_alloc storage)s (function_body guestFn_htab_set)en ->
exists tab key value,FLOOKUP(globals en)(builder_index_name storage)=Some(ValWord tab) /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")value.
Proof.
intros C At;destruct setter_incoming_checked as(Decl & Parent).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parent (index_record_alloc storage) s en (function_body guestFn_htab_set)
C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Look & Tick) & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
destruct(builder_fill_targets storage)as(Safe & Root).
pose proof(excluded_reach _ _ Safe _ _ _ _ C Root Site)as Ok.
assert(Arg:builder_operand storage args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[other_builder_operand named_setter]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(path_code _ _ C _ _ Site)in Look.
destruct(setter_lookup_words _ _ _ Look)as(tab & key & value & -> & T & K & V).
exists tab,key,value;split;[|auto].
destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[builder_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E.
Qed.
End Qz107e.

Module Qz107f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1055 Qz1056 Qze97 Qz4a Qzc08 Qz670 Qz184 Qzd4 Qzc06 Qz159 Qzefe Qzf83 Qz64c Qz17c Qzcd8 Qzef0 Qzed5 Qzebc Qz3 Qz18 Qz1 Qz4f.
Open Scope N_scope.

Import Qzeef.
Import Qz1049 Qz378 ProtectedGlobal Qz1076 Qz74 Qze99 Qzeed.
Theorem key_piece_read_index {F}(s t:state 64 F) p buf hp bs bo out r:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
retained_read_row s hp bo out bs r ->truncate_row s hp r ->heap_ptr_at s hp ->
(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
evaluate(p,s)=(None,t) ->
locals t=locals s /\heap_ptr_at t hp /\truncate_row t hp r /\retained_read_row t hp bo out bs r.
Proof.
intros Piece M K Fit Row Link H Apart Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K Fit Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->memory t a=memory s a).
{ intros b n a Region [Low End];specialize(Apart b n Region);unfold segment_apart in Apart;apply Around;lia. }
assert(Linked:truncate_row t hp r).
{ apply(truncate_row_segments s t hp r Link Dom Byte);intros b n a Seg Cell;exact(Keep b n a (or_intror Seg) Cell). }
split;[exact Loc|split;[unfold heap_ptr_at;now rewrite Same|split;[exact Linked|]]].
destruct Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Keep bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact Old|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact(proj1 Linked)|auto]]]].
Qed.
End Qz107f.
