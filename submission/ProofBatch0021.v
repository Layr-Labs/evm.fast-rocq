From Candidate Require Import ProofBatch0013 ProofBatch0012 ProofBatch0020 ProofBatch0014 ProofBatch0003 ProofBatch0000 ProofBatch0009 ProofBatch0004 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0007 ProofBatch0019 ProofBatch0010 ProofBatch0005 ProofBatch0001 ProofBatch0011 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src Require list.

Module Qz2a0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1a3 Qz195 Qz29f Qz29e Qz1c7 Qz1a2 Qz191 Qz7e Qz19b Qz5 Qz1 Qz131 Qz8c Qz3.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition attempt_body:=function_body guestFn_run_attempt.
Definition before_call name (p:prog 64):=match p with
|Seq (panLang.Call (Some(None,None)) f _) _=>bool_decide(f=strlit name)|_=>false end.
Definition checked_suffix name p:=match prefix_target (before_call name) [] p with Some q=>q|_=>panLang.Skip end.
Definition validation_site:=checked_suffix "validate_header" attempt_body.
Definition environment_setup:=match validation_site with Seq _ q=>q|_=>panLang.Skip end.
Definition validation_call:prog 64:=panLang.Call(Some(None,None))(strlit "validate_header")[loc "parent";loc "hdr"].
Example attempt_validation:prefix_target(before_call "validate_header") [] attempt_body=Some(Seq validation_call environment_setup).
Proof. reflexivity. Qed.
Definition setup_after_alloc:=match environment_setup with Seq _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition env_alloc:prog 64:=panLang.Call(Some(Some(Global,strlit "be"),None))(strlit "alloc")[Const(n2w 120)].
Example setup_shape:environment_setup=Seq panLang.Skip (Seq env_alloc setup_after_alloc).
Proof. reflexivity. Qed.
Definition exec_call:prog 64:=panLang.Call(Some(None,None))(strlit "execute_block")[loc "si";loc "hdr"].
Definition exec_tail:=match checked_suffix "execute_block" setup_after_alloc with Seq _ q=>q|_=>panLang.Skip end.



Import asm.
Import Qz48 Qz7f Qzdb.


Definition header_body:=function_body guestFn_validate_header.








Lemma returning_sequence {F} p q (s t:state 64 F) ret:
falls_through p=true ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Fall E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as [[out|] u] eqn:B;[injection E as -> _;exact(False_rect _ (falls_through_sound p Fall _ _ _ B))|eauto].
Qed.




Import Qz192 Qzdb.









Import GasLimit.
End Qz2a0.

Module Qz2a1.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz24f Qz24a Qz24e Qz24d Qz251 Qz1c5 Qz1c2 Qz1bf Qz250 Qz1c6 Qz17 Qzc Qz10 Qz3 Qz7f Qz90 Qz125 Qz1 Qz50 Qz248 Qz191.
Open Scope N_scope.

Import Qz252 Qz256 Qz126 Qz5 Qz7e Qze6 Qz254 Qz255.
Import Qz253 Qz259 Qz248 Qz7d Qzfd Qzd6 Qzce Qz11.
Import Qz25b Qz25a Qz25c Qz1a3 Qz19b Qz1c8.
Import Qz25d Qz264.
Definition is_call_kind op f:=(op=244 /\ f=guestFn_op_delegatecall \/ op=250 /\ f=guestFn_op_staticcall).
Definition call_price cap:=launch_event_cap+child_setup_cap+cap.
Local Opaque chained_price function_body.







(** The precompile allowance is required only at the observed program counter
    of a returning call that selects its corresponding opcode body. *)
Definition funded_call_site {F} pre (s:state 64 F) e:=match e with
|opcode_returned b _=>forall pc f,eval s (gas_load(strlit "ev")0)=Some pc ->
let at_call:=frame_call_state(before_selection s)pc in eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) ->
is_call_kind (w2n b) f ->
reached_budget (function_body f)(set_locals FEMPTY(dec_clock(dispatch_entry at_call (w2w b))))(function_body guestFn_run_precompile)pre
| _=>True end.
Inductive funded_sites {F} pre:state 64 F->state 64 F->list frame_event->Prop:=
| funded_end s:funded_sites pre s s []
| funded_next s u t e es:funded_call_site pre (dec_clock s)e -> event_step (dec_clock s) u e ->
evaluate(frame_iteration,dec_clock s)=(None,u) -> funded_sites pre u t es -> funded_sites pre s t (e::es).
End Qz2a1.

Module Qz2a2.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz24f Qz24a Qz24e Qz24d Qz251 Qz1c5 Qz1c2 Qz1bf Qz250 Qz1c6 Qz17 Qzc Qz10 Qz3 Qz7f Qz90 Qz125 Qz1 Qz50 Qz248 Qz191.
Open Scope N_scope.

Import Qz252 Qz256 Qz126 Qz5 Qz7e Qze6 Qz254 Qz255.
Import Qz253 Qz259 Qz248 Qz7d Qzfd Qzd6 Qzce Qz11.
Import Qz25b Qz25a Qz25c Qz1a3 Qz19b Qz1c8.
Import Qz25d Qz264.
Import Qz2a1.
Record frame_cost_row := { row_work:N; row_fees:N; row_uncounted:N; row_calls:N }.


Local Opaque chained_price call_price.
End Qz2a2.

Module Qz2a3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2a0 Qz29f Qz191 Qz7e Qz19b Qz3 Qz5 Qz195 Qzc Qz10 Qz11 Qz248 Qz1c8 Qz17 Qz2a2 Qz1c6 Qz2a1 Qz1a3 Qz8c Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Definition process_body:=function_body guestFn_process_message.
Definition prepare_mark(p:prog 64):=match p with Seq(If _ (DecCall k _ _ _ _) _) _=>bool_decide(k=strlit "prep_snapshot")|_=>false end.
Definition prep_site:=match prefix_target prepare_mark [] process_body with Some p=>p|_=>Skip end.
Definition preparation:=match prep_site with Seq p _=>p|_=>Skip end.
Definition prepared:=match prep_site with Seq _ q=>q|_=>Skip end.


Definition drive:prog 64:=Call(Some(None,None))(strlit "run_frames")[].
Definition driver_tail:=Seq drive (panLang.Return(loc "child")).


Definition driver:=function_body guestFn_run_frames.
Theorem driver_tail_exit_work {F} (s t:state 64 F) ret k:
mapped s ->evaluate(driver_tail,s)=(Some(panSem.Return ret),t) ->source_work statement_steps driver_tail s=Some k ->
exists entry mid rv j,reached driver_tail s driver entry /\mapped entry /\evaluate(driver,entry)=(Some(panSem.Return rv),mid) /\
source_work statement_steps driver entry=Some j /\k=4+j /\memory mid=memory t /\
FLOOKUP(locals s)(strlit "child")=Some ret /\memory entry=memory s /\globals entry=globals s.
Proof.
intros M E W;destruct(returning_sequence drive _ _ _ _ eq_refl E) as (u & Call & End).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
injection A as <-;assert(D:FLOOKUP guest_table(strlit "run_frames")=Some([], (driver,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L) as ->.
assert(Clock:clock s<>0) by (intro Z;pose proof Call as X;unfold drive in X;rewrite evaluate_eqn in X;cbn [evaluate_body extra.OPT_MMAP option.OPTION_BIND] in X;rewrite L,Z in X;discriminate X).
assert(Ent:entry_call s (strlit "run_frames") [] driver ls sh) by (exists [];auto).
set(entry:=set_locals ls (dec_clock s)) in *.
assert(R:reached driver_tail s driver entry) by (eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
destruct(source_work_total statement_steps driver entry) as (j & J).
unfold driver_tail in W;rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite Call in W;unfold drive in W;cbn [work_layer] in W.
unfold call_work in W;change(extra.OPT_MMAP (eval s) []) with (@Some (list(panSem.v 64)) []) in W;cbn [option.OPTION_BIND] in W;rewrite L in W.
destruct(clock s=?0) eqn:Z;[apply N.eqb_eq in Z;contradiction|];fold entry in W;rewrite Run,J in W.
rewrite evaluate_eqn in End;cbn [evaluate_body eval loc set_locals locals] in End.
destruct(FLOOKUP(locals s)(strlit "child")) as [child|] eqn:Child;[|discriminate End].
destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
exists entry,mid,rv,j;split;[exact R|];split;[exact M|];split;[exact Run|];split;[exact J|split;[injection W as <-;change(1+((1+(j+0))+2)=4+j);lia|auto]].
Qed.




Definition process_prefix:=before_mark prepare_mark process_body.
Definition driver_prefix:=before_mark(before_call "run_frames") prepared.
Inductive process_driver_split {F} (s:state 64 F) (k:N):option (state 64 F*N)->N->Prop:=
| prepared_return pre prep paid x last ret:
source_work statement_steps process_prefix s=Some pre ->reached process_body s preparation x ->
evaluate(preparation,x)=(Some(panSem.Return ret),last) ->source_work statement_steps preparation x=Some prep ->
paid=pre+prep ->k=paid ->process_driver_split s k None paid
| executed_driver pre prep setup x y entry mid out j paid:
source_work statement_steps process_prefix s=Some pre ->reached process_body s preparation x ->
evaluate(preparation,x)=(None,y) ->source_work statement_steps preparation x=Some prep ->
source_work statement_steps driver_prefix y=Some setup ->reached process_body s driver entry ->mapped entry ->
evaluate(driver,entry)=(Some(panSem.Return out),mid) ->source_work statement_steps driver entry=Some j ->
paid=pre+prep+setup+3 ->k=paid+j ->process_driver_split s k (Some(entry,j)) paid.
End Qz2a3.

Module Qz2a4.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz297 Qz299 Qz261 Qz262 Qz3 Qz5 Qzc Qz10 Qz7b Qzce Qz7d Qzd6 Qzb Qz72 Qzcf Qz2a3.
Open Scope N_scope.
Definition depth_seed:=auth_table |+ (strlit "set_delegation",delegation_price) |+ (strlit "prepare_dispatch",dispatch_prep_price) |+ (strlit "state_restore",mapped_restore_price).
Definition depth_helpers:=List.map strlit ["frame_state_gas_used";"depth0_prepare";"state_snapshot";"scratch_release";"frame_mem_release";"refill_frame_state_gas";"frame_halt"].
Definition depth_table:=List.fold_left add_with_ticks depth_helpers depth_seed.







Local Opaque normal_lookup auth_table ready_table add_with_ticks.
Lemma depth_env {F}:@normal_env F (normal_lookup depth_table).
Proof.
assert(D:FLOOKUP guest_table(strlit "set_delegation")=Some([],(function_body guestFn_set_delegation,One))) by (vm_compute;reflexivity).
assert(P:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(function_body guestFn_prepare_dispatch,One))) by (vm_compute;reflexivity).
assert(R:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One))) by (vm_compute;reflexivity).
pose proof(@put_body_bound F _ _ _ _ _ _ auth_env D delegation_budget) as Sd.
pose proof(@put_body_bound F _ _ _ _ _ _ Sd P dispatch_prep_bound) as Sp.
pose proof(@put_body_bound F _ _ _ _ _ _ Sp R mapped_restore_budget) as Sr.
exact(fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F) depth_helpers depth_seed Sr).
Qed.
End Qz2a4.

Module Qz2a5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4a.
Open Scope N_scope.
Import Qz51 Qz52 Qz3.
Import Ast.
Import Qz50.
Import ProtectedGlobal.
Section CallGlobals.
Variable key:mlstring.
Context {F:Type}.
Fixpoint call_global_check (key:mlstring) (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| Seq a b|If _ a b=>call_global_check key allow a && call_global_check key allow b
| Dec _ _ _ b|While _ b=>call_global_check key allow b
| DecCall _ _ f _ b=>allow f && call_global_check key allow b
| Call (Some(Some(Global,_),_)) _ _=>false
| Call (Some(_,Some(_,(_,b)))) f _=>allow f && call_global_check key allow b
| Call _ f _=>allow f
| Primitive _ _ _=>true| _=>elementary_global_frame key p end.
Local Opaque evaluate guest_table.

Lemma full_call_globals kind name args allow:@global_env key F allow ->
(match kind with Some(Some(Global,_),_)=>false|Some(_,Some(_,(_,b)))=>allow name && call_global_check key allow b|_=>allow name end)=true ->
(forall dst tag k b,kind=Some(dst,Some(tag,(k,b))) ->call_global_check key allow b=true ->@global_frame key F b) ->
@global_frame key F (Call kind name args).
Proof.
intros Env Check Handler s t r C E.
assert(A:allow name=true) by (destruct kind as [[[ [k nm]|] [ [tag [x body]]|]]|];try destruct k;try discriminate Check;try apply Bool.andb_true_iff in Check;tauto).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _) as [[p [ls rt]]|] eqn:Look;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_)) as [o u] eqn:Run;pose proof(Env _ A _ _ _ _ Look (set_locals ls (dec_clock s)) _ _ C Run) as G.
destruct o as [[| | | |val|tag exn|event]|];try solve [injection E as <- <-;exact G].
- destruct(negb _) in E;[injection E as <- <-;exact G|].
destruct kind as [[[ [k nm]|] handler]|];try solve [injection E as <- <-;exact G].
destruct k;[destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;exact G|discriminate Check].
- destruct kind as [[dst [[label [k body]]|]]|];try solve [injection E as <- <-;exact G].
destruct(bool_decide(tag=label));[|injection E as <- <-;exact G].
destruct(FLOOKUP(eshapes s)tag);[|injection E as <- <-;exact G].
destruct(_ && _)%bool in E;[|injection E as <- <-;exact G].
assert(B:call_global_check key allow body=true) by (destruct dst as [[vk nm]|];try destruct vk;try discriminate Check;apply Bool.andb_true_iff in Check;tauto).
lazymatch type of E with evaluate(_,?entry)=_=>exact(eq_trans (Handler _ _ _ _ eq_refl B entry t r (eq_trans (evaluate_code_invariant _ _ _ _ Run) C) E) G) end.
Qed.
Lemma full_globals_sound allow:@global_env key F allow ->forall p,call_global_check key allow p=true ->@global_frame key F p.
Proof.
intro Env;fix IH 1;intro p;destruct p;try solve [apply elementary_globals|intros Q;apply while_keeps_global,IH,Q].
all:try lazymatch goal with |- _ ->global_frame _ (Call ?kind ?name ?args)=>
intros Q;refine(full_call_globals kind name args allow Env _ _);[exact Q|];
destruct kind as [[dst [[tag [k body]]|]]|];intros d tag' k' b Eq B;
[injection Eq as _ _ _ <-;exact(IH body B)|discriminate Eq|discriminate Eq] end.
all:cbn [call_global_check];intros Check st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;reflexivity];destruct (bool_decide _);[|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?x)=_=>exact (IH p Check x _ _ C B) end.
- destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Check as [L R];destruct (evaluate(p1,st)) as [[res|] u] eqn:B;
[injection E as <- <-;exact (IH p1 L _ _ _ C B)|].
rewrite (IH p2 R _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact (IH p1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as [L R];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IH p1 L _ _ _ C E)|exact (IH p2 R _ _ _ C E)].
- apply Bool.andb_true_iff in Check as [Cf Cp];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];pose proof (Env _ Cf _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try solve [injection E as <- <-;exact G].
destruct (_ && _)%bool;[|injection E as <- <-;exact G];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?x)=_=>exact (eq_trans (IH p Cp x _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) T) G) end.
Qed.
End CallGlobals.
Fixpoint preserves_key (key:mlstring) (depth:nat) f:=match depth with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>call_global_check key (preserves_key key d) p|None=>false end end.
Local Opaque guest_table evaluate.
Lemma preserves_key_sound {F} key d:@global_env key F (preserves_key key d).
Proof.
induction d as [|d IH];intros f Q;[discriminate Q|].
cbn [preserves_key] in Q;destruct(FLOOKUP guest_table f) as [[params [b sh]]|] eqn:D;[|discriminate Q].
intros vs p ls rt L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(full_globals_sound key _ IH _ Q).
Qed.
Example checked_open_helpers:forallb (preserves_key(strlit "cur_cont") 12)
(List.map strlit ["frame_new";"scratch_alloc";"memzero"])=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1b Qz150 Qze5 Qz49 Qz4d Qzdb.
Lemma open_helper {F} f:List.In f (List.map strlit ["frame_new";"scratch_alloc";"memzero"]) ->
@global_call (strlit "cur_cont") F f.
Proof. intro H;apply(preserves_key_sound _ 12);pose proof checked_open_helpers as Q;apply forallb_forall with (x:=f) in Q;auto. Qed.
Lemma open_saved_binding {F} (s t:state 64 F) key f args tail ret prev:
code s=guest_table ->@global_call (strlit "cur_cont") F f ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists w (entry last:state 64 F),locals entry=locals s |+ (key,ValWord w) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord prev) /\code entry=guest_table /\
evaluate(tail,entry)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last.
Proof.
intros Code Global Cont E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];try discriminate E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:Look;try discriminate E.
destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] u] eqn:Call;try discriminate E;destruct r;try discriminate E.
destruct (_ && _)%bool eqn:Shapes;try discriminate E;apply Bool.andb_true_iff in Shapes as [OneVal _];apply bool_decide_spec in OneVal.
destruct v as [[w]|fs|name fs];try discriminate OneVal.
destruct (evaluate(tail,_)) as [o last] eqn:Tail;injection E as -> <-.
exists w,(set_var key (ValWord w) (set_locals (locals s) u)),last.
split;[reflexivity|];rewrite Code in Look;pose proof(Global _ _ _ _ Look (set_locals ls (dec_clock s)) _ _ Code Call) as G.
split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev));rewrite G;exact Cont|].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) Code)|auto].
Qed.
Theorem frame_open_saved_link {F} (s t:state 64 F) parent prev kind msg ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->has_word s (strlit "kind") kind ->has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\frame_link t rec parent prev kind msg.
Proof.
intros Code Ev Cont K M E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & z & Parent & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Parent;rewrite Ev in Parent;injection Parent as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set (start:=st) in * end.
destruct (open_saved_binding start z _ (strlit "frame_new") _ _ _ prev Code (open_helper (strlit "frame_new") ltac:(cbn;auto)) Cont Body) as (child & u & v & Lu & Cu & CodeU & Call & Mv & Gv).
destruct (open_saved_binding _ _ _ (strlit "scratch_alloc") _ _ _ prev CodeU (open_helper (strlit "scratch_alloc") ltac:(cbn;auto)) Cu Call) as (rec & a & b & La & Ca & CodeA & Clear & Mb & Gb).
rewrite evaluate_eqn in Clear;cbn [evaluate_body] in Clear;rewrite fix_clock_evaluate in Clear.
lazymatch type of Clear with context [evaluate(?p,a)]=>destruct (evaluate(p,a)) as [[r|] d] eqn:Zero end.
{ injection Clear as -> ->;exfalso;lazymatch type of Zero with evaluate(?p,_)=_=>exact (frame_statement_exit p eq_refl _ _ _ Zero) end. }
destruct (discard_done _ _ _ _ Zero) as (Ld & _).
assert(Current:FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord prev)).
{ lazymatch type of Zero with evaluate(?p,_)=_=>assert(Check:ProtectedGlobal.globals_check (strlit "cur_cont") (preserves_key (strlit "cur_cont") 12) p=true) by (vm_compute;reflexivity);
pose proof(ProtectedGlobal.globals_check_sound (strlit "cur_cont") (preserves_key (strlit "cur_cont") 12)
(preserves_key_sound _ _) p Check a d None CodeA Zero) as G end.
rewrite G;exact Ca. }
assert (D:forall key,FLOOKUP (locals d) key=FLOOKUP (((locals start |+ (strlit "child",ValWord child)) |+ (strlit "rec",ValWord rec))) key)
by (intro key;rewrite Ld,La,Lu;reflexivity).
destruct (install_continuation_return d b rec parent prev child kind msg ret) as (-> & EvB & RecB & Link);
try exact Current;try exact Clear;
try solve [unfold has_word;rewrite D;unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first [reflexivity|exact K|exact M]].
exists child,rec;split;[reflexivity|];cbn [set_locals globals];rewrite Gv,Gb.
split;[exact EvB|split;[exact RecB|]];unfold frame_link,gas_cell in *;cbn [set_locals memory];rewrite Mv,Mb;exact Link.
Qed.
End Qz2a5.

Module Qz2a6.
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
Import Qz5 Qz1 Qz49 Qz4a Qz63 Qza5 Qz4c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition scratch_key:=strlit "scratch_ptr".
Definition frame_key:=strlit "frame_mem_ptr".
Definition scratch_state {F} (s:state 64 F) orig fp sp:=
globals s=orig |+ (scratch_key,ValWord sp) /\ FLOOKUP orig frame_key=Some(ValWord fp) /\ w2n fp<=w2n sp.
Definition word_arg (e:exp 64):=match e with panLang.Const _|Op _ _|Panop _ _=>true|_=>false end.
Lemma word_arg_value {F} e (s:state 64 F) v : word_arg e=true -> eval s e=Some v -> exists w,v=ValWord w.
Proof.
destruct e;try discriminate;cbn [word_arg];intros _ E.
- injection E as <-;eauto.
- exact (op_returns_word _ _ _ _ E).
- cbn [eval] in E;destruct (extra.OPT_MMAP _ _) in E;try discriminate E;destruct (list.EVERY _ _) in E;try discriminate E.
lazymatch type of E with context [option_map _ ?o]=>destruct o in E end;try discriminate E;injection E as <-;eauto.
Qed.
Lemma scratch_scope {F} name expr tail (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) frame_key=Some(ValWord fp) ->
FLOOKUP (globals s) scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> word_arg expr=true ->
evaluate(DecCall name One (strlit "scratch_alloc") [expr] tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) ptr bytes,eval s expr=Some(ValWord bytes) /\
locals u=locals s |+ (name,ValWord ptr) /\ memory u=memory s /\ code u=guest_table /\
globals u=globals s |+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr /\ w2n ptr+w2n bytes<=w2n sp /\
memory t=memory last /\ globals t=globals last /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Alloc & Run & ->).
cbn [extra.OPT_MMAP] in A;destruct (eval s expr) as [v|] eqn:V in A;try discriminate A;injection A as <-.
destruct (word_arg_value _ _ _ Arg V) as [bytes ->];unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return bytes _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) scratch_key=Some(ValWord p)) in S0;rewrite Sp in S0;injection S0 as <-.
change (FLOOKUP (globals s) frame_key=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(scratch_base bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact (eq_trans Cz C)|apply Room,Order].
Qed.
Definition scratch_field key size names (a rhs:exp 64):=match a with
|Op Add [Var Local k;panLang.Const off]=>bool_decide(k=key) && (w2n off+8<=?size) && scalar_field names rhs
|_=>false end.
Fixpoint scratch_fields key size names (p:prog 64):bool:=
match p with
| Seq (Store a e) q=>scratch_field key size names a e && scratch_fields key size names q
| DecCall k One f [e] q=>bool_decide(k<>key) && bool_decide(f=strlit "scratch_alloc") && word_arg e && scratch_fields key size (k::names) q
| panLang.Return (Var Local k)=>bool_decide(k=key)
|_=>false end.
Lemma scratch_field_run {F} key size names a rhs tail (s t:state 64 F) base ret :
scratch_field key size names a rhs=true -> has_word s key base -> scalar_bindings names s -> w2n base+size<=dimword 64 ->
evaluate(Seq (Store a rhs) tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ code u=code s /\
(forall x,outside_allocation base size x -> memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
destruct a;try discriminate;destruct b;try discriminate;destruct l as [|ea [|eb [|ec rest]]];try discriminate;destruct ea;try discriminate;destruct v;try discriminate;destruct eb;try discriminate.
cbn [scratch_field];intros Check W S Room E;repeat rewrite Bool.andb_true_iff in Check;destruct Check as [[K Off] Scalar];apply bool_decide_spec in K;subst;apply N.leb_le in Off.
destruct (scalar_value _ _ _ Scalar S) as (val & V).
destruct (single_store_tail _ _ _ _ _ _ _ _ (increment_eval s key base w W) V E) as (u & Lu & Gu & Other & Run).
exists u;repeat split;try assumption.
- pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (evaluate_code_invariant _ _ _ _ Run) as Cu;congruence.
- intros x Outside;apply Other;intro Eq;subst x;unfold outside_allocation in Outside;unfold word_add in Outside;rewrite w2n_n2w,N.mod_small in Outside by lia;lia.
Qed.
Definition header_result {F} (s t:state 64 F) orig (fp sp base:word 64) size ret:=
ret=ValWord base /\ (exists low,scratch_state t orig fp low /\ w2n low<=w2n sp) /\
forall a,outside_allocation base size a -> memory t a=memory s a.
Theorem scratch_fields_sound {F} key size : forall p names,scratch_fields key size names p=true ->
forall (s t:state 64 F) orig fp sp base ret,code s=guest_table -> scratch_state s orig fp sp ->
has_word s key base -> scalar_bindings names s -> w2n base+size<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> header_result s t orig fp sp base size ret.
Proof.
fix IH 1;intros p names Check s t orig fp sp base ret C Arena W Scalars Room E.
destruct p;cbn [scratch_fields] in Check;try discriminate Check.
- destruct p1;try discriminate Check;apply Bool.andb_true_iff in Check as [Field Rest].
destruct (scratch_field_run _ _ _ _ _ _ _ _ _ _ Field W Scalars Room E) as (u & L & G & Cu & Mem & Run).
assert (A:scratch_state u orig fp sp) by (unfold scratch_state;rewrite G;exact Arena).
assert (K:has_word u key base) by (unfold has_word;rewrite L;exact W).
assert (S:scalar_bindings names u) by (intros k In;rewrite L;apply Scalars,In).
destruct (IH _ _ Rest u t orig fp sp base ret (eq_trans Cu C) A K S Room Run) as (-> & Low & Out).
split;[reflexivity|split;[exact Low|intros a O;rewrite Out,Mem by exact O;reflexivity]].
- destruct s0;try discriminate Check;destruct l as [|e [|b rest]];try discriminate Check.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as [[[Diff Fn] Arg] Q];apply bool_decide_spec in Diff,Fn;subst m0.
destruct Arena as (Gs & F0 & Order).
assert (Ptrs:FLOOKUP (globals s) frame_key=Some(ValWord fp) /\ FLOOKUP (globals s) scratch_key=Some(ValWord sp))
by (rewrite Gs,!FLOOKUP_UPDATE;split;[exact F0|reflexivity]).
destruct Ptrs as [Fp Sp];destruct (scratch_scope _ _ _ _ _ _ _ _ C Fp Sp Order Arg E) as (u & last & ptr & bytes & V & L & M & Cu & Gu & Low & Space & Mt & Gt & Run).
assert (Au:scratch_state u orig fp ptr) by (unfold scratch_state;rewrite Gu,Gs,FUPDATE_EQ;auto).
assert (K:has_word u key base) by (unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct (decide _);congruence || exact W).
assert (S:scalar_bindings (m::names) u).
{ intros k In;rewrite L,FLOOKUP_UPDATE;destruct (decide _) as [Eq|Ne];[eexists;reflexivity|].
destruct In as [Eq|I];[congruence|apply Scalars,I]. }
destruct (IH _ _ Q u last orig fp ptr base ret Cu Au K S Room Run) as (-> & (low & Al & Le) & Out).
split;[reflexivity|split;[exists low;split;[unfold scratch_state;rewrite Gt;exact Al|lia]|intros a O;rewrite Mt,Out,M by exact O;reflexivity]].
- destruct e;try discriminate Check;destruct v;try discriminate Check;apply bool_decide_spec in Check;subst.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite W in E;destruct (_<=?_) in E;[injection E as <- <-|discriminate E].
split;[reflexivity|split;[exists sp;split;[exact Arena|lia]|intros;reflexivity]].
Qed.
End Qz2a6.

Module Qz2a7.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Definition destination_slot n:=Qz1.increment (strlit "e") (n2w n).
Definition source_slot n:=Qz1.increment (strlit "msg") (n2w n).
Fixpoint copy_message_fields (fields:list(N*N)) (tail:prog 64) :=
match fields with []=>tail|(dst,src)::rest=>
Seq (Store (destination_slot dst) (panLang.Load One (source_slot src))) (copy_message_fields rest tail) end.
Definition copy_fields_memory (e msg:word 64) (fields:list(N*N)) :=
fun (mem:word 64->word_lab 64) =>
List.fold_left (fun m f=>fun a=>if decide(a=(e+n2w(fst f))%w) then m (msg+n2w(snd f))%w else m a) fields mem.
Lemma message_copy_step {F} (s t:state 64 F) e msg dst src :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
evaluate(Store (destination_slot dst) (panLang.Load One (source_slot src)),s)=(None,t) ->
memory t=copy_fields_memory e msg [(dst,src)] (memory s).
Proof.
intros De Sr E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
unfold destination_slot,source_slot in E;rewrite (increment_eval _ _ _ _ De) in E.
cbn [eval] in E;rewrite (increment_eval _ _ _ _ Sr) in E.
cbn [ValWord mem_load mem_load_f is_wf_shape] in E;destruct (classical_dec _) in E;try discriminate E.
cbn [flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec _) in E;try discriminate E.
injection E as <-;apply functional_extensionality;intro a.
cbn [set_memory memory copy_fields_memory List.fold_left fst snd];rewrite combin.APPLY_UPDATE_THM;repeat destruct (decide _);congruence.
Qed.
Lemma message_copies_run {F} fields tail (s t:state 64 F) e msg ret :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
evaluate(copy_message_fields fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ memory u=copy_fields_memory e msg fields (memory s) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as [|[dst src] rest IH];intros s De Sr E.
- exists s;auto.
- destruct (return_after_store _ _ _ _ _ _ E) as (v & W & T).
destruct (store_keeps_bindings _ _ _ _ W) as (L & G).
pose proof (message_copy_step _ _ _ _ _ _ De Sr W) as M.
assert (V:has_word v (strlit "e") e /\ has_word v (strlit "msg") msg) by (unfold has_word;rewrite L;auto).
destruct V as [V1 V2];destruct (IH _ V1 V2 T) as (u & Lu & Gu & Mu & Finish).
exists u;rewrite Lu,Gu,Mu,L,G,M;auto.
Qed.

Fixpoint after_memory_allocation (p:prog 64):prog 64:=
match p with DecCall k _ _ _ q => if bool_decide(k=strlit "mem") then q else after_memory_allocation q
| Seq _ q | Dec _ _ _ q => after_memory_allocation q | _ => Skip end.
Definition copied_header:=after_stores 3 (after_memory_allocation (function_body guestFn_frame_new)).
Definition after_header:=after_stores 4 copied_header.
Definition header_offsets:list(N*N):=[(48,112);(56,120);(64,40);(72,48)].
Lemma actual_header_copies : copied_header=copy_message_fields header_offsets after_header.
Proof. reflexivity. Qed.
Theorem installed_header_disjoint {F} (s t:state 64 F) e msg gas bank ret :
has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
w2n e+280<=dimword 64 ->
(w2n msg+176<=w2n e \/ w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(copied_header,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\
gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
(forall addr,(w2n addr<w2n e \/ w2n e+280<=w2n addr) -> memory u addr=memory s addr) /\
evaluate(after_header,u)=(Some(panSem.Return ret),t).
Proof.
intros E M Bounds Sep Room G B;rewrite actual_header_copies;intro Run.
destruct (message_copies_run header_offsets after_header s t e msg ret E M Run) as (u & L & Gl & Mem & Tail).
exists u;split;[exact L|split;[exact Gl|]].
assert (Eoff:forall i,i<=72 -> w2n(e+n2w i)%w=w2n e+i) by (intros;apply frame_slot_offset;lia).
assert (Moff:forall i,i<=120 -> w2n(msg+n2w i)%w=w2n msg+i) by (intros;apply frame_slot_offset;lia).
unfold gas_cell in *;rewrite Mem.
cbn [copy_fields_memory header_offsets List.fold_left fst snd].
Ltac slot_decide Eoff Moff := repeat match goal with
| |- context [decide (?a = ?b)] => let Eq:=fresh in let Ne:=fresh in destruct (decide(a=b)) as [Eq|Ne];
[try solve [pose proof (f_equal w2n Eq) as Bad;repeat rewrite Eoff in Bad by lia;repeat rewrite Moff in Bad by lia;lia]|try contradiction]
end.
split;[slot_decide Eoff Moff;exact G|split;[slot_decide Eoff Moff;exact B|]].
split;[intros addr Above;slot_decide Eoff Moff;reflexivity|exact Tail].
Qed.



Import Qzc Qz10 Qz11 Qz7b Qzd4.
Fixpoint copy_steps (fields:list(N*N)) : N:=
match fields with []=>0 |(dst,src)::rest=>
1+statement_steps (Store (destination_slot dst) (panLang.Load One (source_slot src)))+copy_steps rest end.
End Qz2a7.

Module Qz2a8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qzba.
Open Scope N_scope.













Lemma release_updates_pointer {F} (s t:state 64 F) key mark value :
has_word s (strlit "m") mark ->
evaluate(Seq (Assign Global key (Var Local (strlit "m"))) (panLang.Return (Const (n2w 0))),s)=
(Some(panSem.Return value),t) ->
globals t=globals s |+ (key,ValWord mark).
Proof.
intros arg E;rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite arg in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.







Import Qz4b Qz45 Qz46 Qz48 Qz49.
Import alignment.
Import lemmas.
Lemma arena_pointer_finish {F} field (s t:state 64 F) p q value :
has_word s (strlit "p") p -> has_word s (strlit "q") q ->
evaluate(Seq (Assign Global (field) (Var Local (strlit "q")))
(panLang.Return (Var Local (strlit "p"))),s)=(Some(panSem.Return value),t) ->
value=ValWord p /\ memory t=memory s /\ globals t=globals s |+ (field,ValWord q).
Proof.
intros P Q E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Q in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_kvar set_global globals locals set_globals] in E.
rewrite P in E;destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate E].
Qed.
End Qz2a8.

Module Qz2a9.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd7 Qz8c.
Local Opaque evaluate.
Import Qz60 Qz3c Qz3d Qz64 Qz11d.
Import Qz1b9 Qzd8 Qzba.
Import Qz1ba Qzfd.
Lemma jd_pc_delta {F} (s t:state 64 F) idx : has_word s (strlit "pc") idx ->
evaluate(jd_body,s)=(None,t) ->
exists d,1<=w2n d<=33 /\ has_word t (strlit "pc") (idx+d)%w.
Proof.
intros Idx E;destruct (normal_decl _ _ _ _ _ _ E) as (byte & u & Read & Inner & ->).
change (eval s (LoadByte jd_addr)=Some byte) in Read;cbn [eval] in Read;destruct (eval s jd_addr) as [[[addr]| | ]|] in Read;try discriminate Read;
destruct (mem_load_byte _ _ _ _) in Read;try discriminate Read;injection Read as <-.
match type of Inner with evaluate(_,?u0)=_=>set (opst:=u0) in * end.
destruct (normal_decl _ _ _ _ _ _ Inner) as (init & final & [= <-] & Run & ->).
match type of Run with evaluate(_,?u0)=_=>set (entry:=u0) in * end.
destruct (seq_done _ _ _ _ Run) as (mid & Choice & Inc).
change (evaluate(jd_choice,entry)=(None,mid)) in Choice.
assert (O:exists op,has_word entry (strlit "op") op) by (unfold entry,opst,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;eexists;reflexivity).
destruct O as [op O].
assert (A:adv_ok entry) by (exists (n2w 1);split;[unfold entry,opst,adv_key;msg_locals|change (1<=1<=33);lia]).
destruct (jd_choice_width entry mid op O A Choice) as (d & D & Small).
assert (I:has_word entry (strlit "pc") idx) by (unfold entry,opst;msg_locals).
pose proof (counter_effect_sound (strlit "pc") jd_choice 0 eq_refl entry idx I) as Same;rewrite Choice,(proj1 WORD_ADD_0) in Same.
destruct (assignment_state _ _ _ _ Inc) as (next & Val & ->).
pose proof (sum_of_loads mid (Var Local (strlit "pc")) (Var Local adv_key) idx d Same D) as Sum.
unfold adv_key in Sum;rewrite Sum in Val;injection Val as <-.
set (endst:=set_var (strlit "pc") (ValWord(idx+d)%w) mid).
assert (Pc:has_word (leave_local s (leave_local opst endst (strlit "adv")) (strlit "op")) (strlit "pc") (idx+d)%w).
{ apply leave_word;[discriminate|apply leave_word;[discriminate|unfold endst;msg_locals]]. }
exists d;auto.
Qed.


Lemma jd_live_index {F} (s:state 64 F) pc n flag :
has_word s (strlit "pc") pc -> has_word s (strlit "n") n ->
eval s jd_test=Some(ValWord flag) -> flag<>n2w 0 -> w2n pc<w2n n.
Proof.
intros P N G NZ;cbn [jd_test eval] in G;rewrite P,N in G.
change (Some(ValWord(if word_lo pc n then n2w 1 else n2w 0))=Some(ValWord flag)) in G.
rewrite word_lo_w2n in G;destruct (N.ltb_spec (w2n pc) (w2n n));[assumption|injection G as <-;contradiction].
Qed.
End Qz2a9.

Module Qz2aa.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Lemma ordered_frame_mem_return {F} (s t:state 64 F) ret :
code s=guest_table ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return ret),t) ->
exists p q,ret=ValWord p /\ FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord p) /\
memory t=memory s /\ globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q) /\
exists sp,FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n q<=w2n sp.
Proof.
intros C E;destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct (cmp_lower_false _ _ _ Test) as (avail & n & Diff & Narg & Enough).
destruct (subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & _).
cbn [eval set_var set_locals locals] in Plocal;rewrite FLOOKUP_UPDATE in Plocal;injection Plocal as ->.
destruct (returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & End).
destruct (cmp_lower_false _ _ _ Test2) as (sp & q & High2 & Qlocal & Order).
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as ->.
apply (arena_pointer_finish _ _ _ p q _) in End;try solve [unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
exists p,q;destruct End as (-> & M & G);repeat split;try assumption;try reflexivity;exists sp;auto.
Qed.


Definition before_header:=after_memory_allocation (function_body guestFn_frame_new).
Definition frame_memory_binding := DecCall (strlit "mem") One (strlit "frame_mem_alloc") [panLang.Const(n2w 1024)] before_header.


Lemma header_setup_store {F} dst rhs tail (s t:state 64 F) e val ret :
has_word s (strlit "e") e -> eval s rhs=Some(ValWord val) ->
evaluate(Seq (Store (destination_slot dst) rhs) tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\
(forall a,a<>(e+n2w dst)%w -> memory u a=memory s a) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros De R E;destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & End).
destruct (store_keeps_bindings _ _ _ _ Put) as [L G].
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ De) R Put) as (_ & _ & Other).
exists u;auto.
Qed.
Definition header_arena_change {F} (s u:state 64 F):=exists q sp,globals u=globals s |+ (strlit "frame_mem_ptr",ValWord q) /\ FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n q<=w2n sp.
Theorem frame_memory_to_gas_disjoint {F} (s t:state 64 F) e msg mark gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
has_word s (strlit "mem_mark") mark -> w2n e+280<=dimword 64 -> (w2n msg+176<=w2n e \/ w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
has_word u (strlit "msg") msg /\ has_word u (strlit "e") e /\
(forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory u a=memory s a) /\ t=leave_local s last (strlit "mem") /\ header_arena_change s u /\ (mapped s -> mapped u) /\ evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Bounds Sep Room G B E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert (Fn:FLOOKUP guest_table (strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by (vm_compute;reflexivity).
rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (proj1 (evaluate_invariants _ _ _ _ E)) as Dt.
apply ordered_frame_mem_return in Call;[|exact C];destruct Call as (p & q & -> & Prev & M & Gl & sp & High & Order).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Bind:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "mem_mark") mark /\ has_word entry (strlit "mem") p)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as (De0 & Sr0 & Mk & Mp).
destruct (header_setup_store 224 (local_arg "mem_mark") _ _ _ e mark ret De0 Mk Body) as (v & Lv & Gv & Ov & T1).
assert (Dev:has_word v (strlit "e") e /\ has_word v (strlit "mem") p) by (unfold has_word;rewrite Lv;auto).
destruct Dev as (Dev & Pv).
destruct (header_setup_store 24 (local_arg "mem") _ _ _ e p ret Dev Pv T1) as (w & Lw & Gw & Ow & T2).
assert (Dew:has_word w (strlit "e") e) by (unfold has_word;rewrite Lw;exact Dev).
destruct (header_setup_store 40 (panLang.Const(n2w 1024)) _ _ _ e (n2w 1024) ret Dew eq_refl T2) as (y & Ly & Gy & Oy & T3).
assert (Keys:has_word y (strlit "e") e /\ has_word y (strlit "msg") msg) by (unfold has_word;rewrite Ly,Lw,Lv;auto).
destruct Keys as [DeY SrY].
assert (Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory y a=memory s a).
{ intros a Above;rewrite Oy,Ow,Ov;[exact (f_equal (fun f=>f a) M)|..];intro Eq;subst a;rewrite !frame_slot_offset in Above by lia;lia. }
assert (Offset:forall i,i<=48 -> (w2n(msg+n2w i)%w<w2n e \/w2n e+280<=w2n(msg+n2w i)%w)) by (intros;rewrite frame_slot_offset by lia;lia).
destruct (installed_header_disjoint y last e msg gas bank ret DeY SrY Bounds Sep Room) as (u & Lu & Gu & Reg & Bank & Outside & End);
[unfold gas_cell;rewrite Far by (apply Offset;lia);exact G|unfold gas_cell;rewrite Far by (apply Offset;lia);exact B|exact T3|].
assert (Change:header_arena_change s u) by (exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert (Map:mapped s -> mapped u).
{ intros [Code Dom];rewrite Finish in Ct,Dt;change (code last=code s) in Ct;change (memaddrs last=memaddrs s) in Dt.
pose proof (evaluate_code_invariant _ _ _ _ End) as Cl;pose proof (proj1 (evaluate_invariants _ _ _ _ End)) as Dl;split;congruence. }
exists u,last;repeat first [assumption|reflexivity|split];try solve [unfold has_word;rewrite Lu;assumption].
intros a Above;rewrite Outside,Far by exact Above;reflexivity.
Qed.
End Qz2aa.

Module Qz2ab.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd7 Qz8c.
Local Opaque evaluate.
Import Qz60 Qz3c Qz3d Qz64 Qz11d.
Import Qz1b9 Qzd8 Qzba.
Import Qz1ba Qzfd.
Import Qz2a9 Qzd4 Qzfe Qzd2 Qzbc Qz11 Qz48.
Lemma declaration_work_with_locals {F} key sh f args tail a b (s:state 64 F) (post:state 64 F -> Prop) :
mapped s ->
(forall params body ret ls, FLOOKUP guest_table f=Some(params,(body,ret)) ->
let entry:=set_locals ls (dec_clock s) in work_at entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post u) ->
(forall (u:state 64 F) v, mapped u -> post u -> work_at (set_var key v (set_locals (locals s) u)) tail b) ->
work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table f) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch entry with set_locals ?ls _ => destruct (call ps body ret ls eq_refl) as [paid returns] end;
pose proof (paid res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry] =>
destruct (source_work_total statement_steps tail entry) as [z H];rewrite H in W;
destruct (evaluate(tail,entry)) as [o final] eqn:T;injection E as <- _;
pose proof (cont u _ mid (returns _ _ R) o final z T good H) end.
injection W as <-;lia.
Qed.


Definition bitmap_size_expr:=match function_body guestFn_compute_jumpdests with DecCall _ _ _ [a] _=>a|_=>panLang.Const(n2w 0) end.
Definition bitmap_clear:=panLang.Call (Some(None,None)) (strlit "memzero") [Var Local(strlit "bm");bitmap_size_expr].
Definition bitmap_finish:=panLang.Return (Var Local(strlit "bm")):prog 64.
Definition bitmap_run:=Seq bitmap_clear (Dec (strlit "pc") One (panLang.Const(n2w 0)) (Seq jd_loop bitmap_finish)).
Lemma compute_jumpdests_shape : function_body guestFn_compute_jumpdests=
DecCall (strlit "bm") One (strlit "scratch_alloc") [bitmap_size_expr] bitmap_run.
Proof. reflexivity. Qed.








Local Opaque hash_precompile_table normal_lookup.
End Qz2ab.

Module Qz2ac.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd7 Qz8c.
Local Opaque evaluate.
Import Qz60 Qz3c Qz3d Qz64 Qz11d.
Import Qz1b9 Qzd8 Qzba.
Import Qz1ba Qzfd.
Import Qz46 Qz4c Qz7f Qz4d Qz63 Qz2a9 Qz51 Qz52.
Definition bitmap_word_offset (pc:word 64):=8*(w2n pc/64).
Definition bitmap_bytes (len:word 64):=8*((w2n len+63)/64)+8.
Definition bitmap_address:=match jd_choice with If _ (Store a _) _=>a|_=>panLang.Const(n2w 0) end.
Lemma bitmap_address_value {F} (s:state 64 F) bm pc :
has_word s (strlit "bm") bm -> has_word s (strlit "pc") pc ->
eval s bitmap_address=Some(ValWord(bm+n2w(bitmap_word_offset pc))%w).
Proof.
intros B P;cbn [bitmap_address jd_choice jd_body jd_loop function_body guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite B,P.
change (Some(ValWord(bm+((word_lsr pc 6*n2w 8)+n2w 0))%w)=Some(ValWord(bm+n2w(bitmap_word_offset pc))%w)).
rewrite (proj1 WORD_ADD_0);rewrite <-(n2w_w2n (word_lsr pc 6)) at 1.
rewrite word_mul_n2w,w2n_lsr;unfold bitmap_word_offset;rewrite N.mul_comm;reflexivity.
Qed.
Lemma bitmap_offset_in_range pc len : w2n pc<w2n len -> bitmap_word_offset pc+8<=bitmap_bytes len.
Proof.
intros Less;unfold bitmap_bytes,bitmap_word_offset.
assert (w2n pc/64<=(w2n len+63)/64) by (apply N.Div0.div_le_mono;lia);lia.
Qed.
Import Qza5 Qz131 Qz2aa Qz2a7.
Definition bitmap_decision:=match jd_choice with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Definition bitmap_mark:=match jd_choice with If _ p _=>p|_=>panLang.Skip end.
Definition bitmap_no_mark:=match jd_choice with If _ _ p=>p|_=>panLang.Skip end.
Definition bitmap_frame {F} (s t:state 64 F) bm len :=
globals t=globals s /\ forall a,outside_allocation bm (bitmap_bytes len) a -> memory t a=memory s a.
Lemma bitmap_choice_frame {F} (s t:state 64 F) bm pc len :
code s=guest_table -> has_word s (strlit "bm") bm -> has_word s (strlit "pc") pc ->
w2n pc<w2n len -> w2n bm+bitmap_bytes len<=dimword 64 ->
evaluate(jd_choice,s)=(None,t) -> bitmap_frame s t bm len.
Proof.
intros C B P Active Room E.
change (evaluate(If bitmap_decision bitmap_mark bitmap_no_mark,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s bitmap_decision) as [[[flag]| | ]|] in E;try discriminate E.
destruct (negb _) in E.
- destruct (stored_value _ _ _ _ E) as (v & V);destruct (op_returns_word _ _ _ _ V) as (w & ->).
destruct (stored_word _ _ _ _ _ _ (bitmap_address_value s bm pc B P) V E) as (_ & Put & Other).
destruct (store_keeps_bindings _ _ _ _ E) as (_ & G);split;[exact G|].
intros a Out;apply Other;intro Eq;subst a;pose proof (bitmap_offset_in_range _ _ Active) as Offset.
unfold outside_allocation in Out;rewrite frame_slot_offset in Out by lia;lia.
- pose proof (read_only_sound no_reads (@no_reads_sound F) bitmap_no_mark eq_refl s t None C E) as Equal.
split;[exact (f_equal snd Equal)|intros a _;exact (f_equal (fun pair=>fst pair a) Equal)].
Qed.
Lemma bitmap_body_frame {F} (s t:state 64 F) bm pc len :
code s=guest_table -> has_word s (strlit "bm") bm -> has_word s (strlit "pc") pc ->
w2n pc<w2n len -> w2n bm+bitmap_bytes len<=dimword 64 ->
evaluate(jd_body,s)=(None,t) -> bitmap_frame s t bm len.
Proof.
intros C B P Active Room E.
destruct (normal_decl _ _ _ _ _ _ E) as (byte & u & Read & Inner & ->).
destruct (normal_decl _ _ _ _ _ _ Inner) as (init & v & _ & Body & ->).
destruct (seq_done _ _ _ _ Body) as (mid & Choice & Inc).
lazymatch type of Choice with evaluate(_,?st)=_=>set (entry:=st) in Choice end.
assert (Ke:has_word entry (strlit "bm") bm /\ has_word entry (strlit "pc") pc)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ke as [Be Pe];destruct (bitmap_choice_frame entry mid _ _ _ C Be Pe Active Room Choice) as [G Mem].
destruct (assignment_state _ _ _ _ Inc) as (next & Val & ->);split;[exact G|exact Mem].
Qed.
Lemma bitmap_loop_frame {F} (s t:state 64 F) bm len pc r :
code s=guest_table -> has_word s (strlit "pc") pc -> has_word s (strlit "bm") bm ->
has_word s (strlit "n") len -> w2n bm+bitmap_bytes len<=dimword 64 ->
evaluate(jd_loop,s)=(r,t) ->
(r=None -> bitmap_frame s t bm len /\ has_word t (strlit "bm") bm) /\
(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc r t;remember (clock s) as k eqn:K;revert s K.
induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s -> pc r t C P B N Room Run.
change (evaluate(While jd_test jd_body,s)=(r,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (eval s jd_test) as [[[flag]| | ]|] eqn:G;try solve [injection Run as <- <-;split;discriminate].
destruct (bool_decide(flag=n2w 0)) eqn:Z;cbn [negb] in Run.
{ injection Run as <- <-;split;[intros _;split;[split;auto|exact B]|discriminate]. }
destruct (clock s=?0) eqn:Zero;[injection Run as <- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct (evaluate(jd_body,dec_clock s)) as [[exit|] u] eqn:Step.
{ pose proof (falls_through_sound jd_body eq_refl _ _ _ Step) as Fall.
destruct exit;try contradiction;injection Run as <- <-;split;discriminate. }
assert (Active:w2n pc<w2n len) by (eapply jd_live_index;[exact P|exact N|exact G|intro Eq;apply (proj2 (bool_decide_spec _)) in Eq;congruence]).
destruct (bitmap_body_frame (dec_clock s) u bm pc len C B P Active Room Step) as (Gl & Mem).
assert (Next:has_word u (strlit "n") len /\ has_word u (strlit "bm") bm).
{ split;[pose proof (counter_effect_sound (strlit "n") jd_body 0 eq_refl (dec_clock s) len N) as V|
pose proof (counter_effect_sound (strlit "bm") jd_body 0 eq_refl (dec_clock s) bm B) as V];rewrite Step,(proj1 WORD_ADD_0) in V;exact V. }
destruct Next as [Nu Bu];destruct (jd_pc_delta (dec_clock s) u pc P Step) as (d & Width & Pu).
assert (Sm:clock u<clock s) by (pose proof (evaluate_clock _ _ _ _ Step) as H;cbn [clock dec_clock set_clock] in H;lia).
destruct (IH _ Sm u eq_refl _ r t (eq_trans (evaluate_code_invariant _ _ _ _ Step) C) Pu Bu Nu Room Run) as [Done NoRet].
split;[|exact NoRet];intros ->;destruct (Done eq_refl) as ([Gt Mt] & Bt);split;[split;[exact (eq_trans Gt Gl)|intros a Out;rewrite Mt by exact Out;apply Mem,Out]|exact Bt].
Qed.
Import Qz2ab Qz199 Qz29a Qz4a Qza8.
Import alignment.
Lemma bitmap_size_value {F} (s:state 64 F) len :
has_word s (strlit "n") len -> w2n len+63<dimword 64 ->
eval s bitmap_size_expr=Some(ValWord(n2w(bitmap_bytes len))).
Proof.
intros N Fit;cbn [bitmap_size_expr function_body guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite N.
change (Some(ValWord ((word_lsr (len+(n2w 63+n2w 0))%w 6*n2w 8)+(n2w 8+n2w 0))%w)=Some(ValWord(n2w(bitmap_bytes len)))).
rewrite !(proj1 WORD_ADD_0);rewrite <-(n2w_w2n (word_lsr (len+n2w 63)%w 6)) at 1.
rewrite word_mul_n2w,word_add_n2w,w2n_lsr,frame_slot_offset by exact Fit.
unfold bitmap_bytes;change (2^6) with 64;rewrite N.mul_comm;reflexivity.
Qed.
Lemma bitmap_bytes_fit len : w2n len+63<dimword 64 -> bitmap_bytes len+32<dimword 64.
Proof. intro H;unfold bitmap_bytes;change (dimword 64) with 18446744073709551616 in *;lia. Qed.
Lemma bitmap_clear_chunks len : chunk_end (chunk_end 0 (bitmap_bytes len) 32) (bitmap_bytes len) 8=bitmap_bytes len.
Proof.
unfold bitmap_bytes,chunk_end,chunk_count;set (k:=(w2n len+63)/64);lia.
Qed.
Theorem compute_jumpdest_footprint {F} (s t:state 64 F) len fp sp ret :
code s=guest_table -> has_word s (strlit "n") len -> w2n len+63<dimword 64 ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) -> w2n fp<=w2n sp ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
exists bm,ret=ValWord bm /\ w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
forall a,outside_allocation bm (bitmap_bytes len) a -> memory t a=memory s a.
Proof.
intros C N Fit Fp Sp Order Run;rewrite compute_jumpdests_shape in Run.
pose proof (bitmap_bytes_fit len Fit) as Small.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv & u & last & A & L & Alloc & Body & ->).
cbn [extra.OPT_MMAP] in A;rewrite (bitmap_size_value s len N Fit) in A;injection A as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w(bitmap_bytes len)) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change (globals (set_locals _ (dec_clock s))) with (globals s) in S0,F0.
rewrite Fp in F0;injection F0 as <-;rewrite Sp in S0;injection S0 as <-.
set (bm:=scratch_base (n2w(bitmap_bytes len)) sp) in *;specialize (Room Order);rewrite w2n_n2w,N.mod_small in Room by lia.
assert (Al:aligned 3 bm=true) by (unfold bm,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Keys:has_word entry (strlit "bm") bm /\ has_word entry (strlit "n") len)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Keys as [Bm Ne];destruct (call_then_return _ _ _ _ _ _ Body) as (vs & b & lc & sh & res & z & Args & L & Clear & Scan).
change (extra.OPT_MMAP (eval entry) [Var Local(strlit "bm");bitmap_size_expr]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change (eval entry (Var Local(strlit "bm"))) with (FLOOKUP(locals entry)(strlit "bm")) in Args;rewrite Bm,(bitmap_size_value entry len Ne Fit) in Args;injection Args as <-.
destruct (clear_word_call entry z (bitmap_bytes len) bm _ _ _ _ Small (bitmap_clear_chunks len) (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Clear) as (Gz & Outside).
destruct (returned_decl _ _ _ _ _ _ _ Scan) as (init & v & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set (start:=st) in Loop end.
assert (K:has_word start (strlit "pc") (n2w 0) /\ has_word start (strlit "n") len /\ has_word start (strlit "bm") bm)
by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct K as (P0 & Ns & Bs).
change (evaluate(Seq jd_loop bitmap_finish,start)=(Some(panSem.Return ret),v)) in Loop.
rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite fix_clock_evaluate in Loop.
destruct (evaluate(jd_loop,start)) as [r mid] eqn:ScanLoop.
destruct (bitmap_loop_frame start mid bm len (n2w 0) r (eq_trans (evaluate_code_invariant _ _ _ _ Clear) (eq_trans Cu C)) P0 Bs Ns ltac:(pose proof (w2n_lt sp);lia) ScanLoop) as [Frame NoRet].
destruct r as [exit|];[injection Loop as -> ->;contradiction (NoRet ret eq_refl)|].
destruct (Frame eq_refl) as ([Gmid High] & Ptr).
pose proof (returned_expression _ _ _ _ Loop) as V;change (FLOOKUP (locals mid) (strlit "bm")=Some ret) in V;rewrite Ptr in V;injection V as <-.
apply return_local_state in Loop;subst v.
exists bm;repeat split;try assumption;try reflexivity.
- change (globals mid=globals s |+ (strlit "scratch_ptr",ValWord bm));rewrite Gmid;change (globals z=globals s |+ (strlit "scratch_ptr",ValWord bm));rewrite Gz;exact Gl.
- intros a Out;change (memory mid a=memory s a);rewrite High by exact Out;change (memory z a=memory s a);rewrite Outside by exact Out;exact (f_equal (fun m=>m a) Mem).
Qed.
End Qz2ac.

Module Qz2ad.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2ac Qz2a9 Qz2ab.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import Qz17.
Theorem frame_bitmap_footprint {F} (s t:state 64 F) e msg fp sp len gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) bm,(forall a,w2n e+280<=w2n a ->memory u a=memory s a) /\gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
gas_cell u e 80=panSem.Word bm /\ has_word u (strlit "e") e /\ has_word u (strlit "msg") msg /\
w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert (Transfer:forall i,i<80 -> gas_cell u e i=gas_cell s e i).
{ intros i Small;unfold gas_cell;rewrite Other;[change (memory z (e+n2w i)%w=memory s (e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia|].
intro Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (MapU:mapped s -> mapped u) by (intro Map;apply (mapped_preserved _ _ _ _ Put);exact (mapped_preserved _ _ _ _ Call Map)).
assert(Far:forall a,w2n e+280<=w2n a ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;right;lia|intro Eq;subst a;rewrite frame_slot_offset in Above by lia;lia]. }
exists u,last,bm;repeat first [assumption|reflexivity|split];try solve [unfold has_word;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
Theorem frame_gas_after_bitmap_mapped {F} (s t:state 64 F) e msg fp sp len gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) bm,gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
gas_cell u e 80=panSem.Word bm /\ has_word u (strlit "e") e /\ has_word u (strlit "msg") msg /\
w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof. intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(frame_bitmap_footprint s t e msg fp sp len gas bank ret C De Sr Fp Sp Order Below Room Len Fit G B E)
as (u & last & bm & _ & Rest);exists u,last,bm;exact Rest. Qed.
End Qz2ad.

Module Qz2ae.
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
Import Qz3 Qz5 Qz1 Qz49 Qz63 Qz2a6 Qza5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition scratch_constructor_post {F} (s t:state 64 F) (fp sp:word 64) bytes (ret:panSem.v 64):=
exists base low,ret=ValWord base /\ w2n fp<=w2n low /\ w2n low<=w2n base /\ w2n base+bytes<=w2n sp /\
globals t=globals s |+ (scratch_key,ValWord low) /\
forall a,outside_allocation base bytes a -> memory t a=memory s a.
Lemma header_allocation {F} key bytes tail (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) frame_key=Some(ValWord fp) ->
FLOOKUP (globals s) scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> bytes<dimword 64 ->
(forall (entry last:state 64 F) base,code entry=guest_table -> locals entry=locals s |+ (key,ValWord base) ->
scratch_state entry (globals s) fp base -> w2n base+bytes<=dimword 64 ->
evaluate(tail,entry)=(Some(panSem.Return ret),last) ->
header_result entry last (globals s) fp base base bytes ret) ->
evaluate(DecCall key One (strlit "scratch_alloc") [panLang.Const(n2w bytes)] tail,s)=(Some(panSem.Return ret),t) ->
scratch_constructor_post s t fp sp bytes ret.
Proof.
intros C Fp Sp Ord Fit Finish E.
destruct (scratch_scope key (panLang.Const(n2w bytes)) tail s t fp sp ret C Fp Sp Ord eq_refl E) as (u & last & base & b & V & L & M & Cu & Gu & Low & Room & Mt & Gt & Tail).
injection V as <-;rewrite w2n_n2w,N.mod_small in Room by exact Fit.
destruct (Finish u last base Cu L (conj Gu (conj Fp Low)) ltac:(pose proof (w2n_lt sp);lia) Tail) as (-> & (low & (G & F0 & Order) & Le) & Out).
exists base,low;repeat split;try assumption;try congruence;try reflexivity.
intros a O;rewrite Mt,Out,M by exact O;reflexivity.
Qed.
Definition log_header:=match function_body guestFn_lst_new_scratch with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem scratch_list_region {F} (s t:state 64 F) fp sp cap ret :
code s=guest_table -> has_word s (strlit "cap") cap ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> evaluate(function_body guestFn_lst_new_scratch,s)=(Some(panSem.Return ret),t) ->
scratch_constructor_post s t fp sp 24 ret.
Proof.
intros C Cap Fp Sp Ord E;refine (header_allocation (strlit "l") 24 log_header s t fp sp ret C Fp Sp Ord ltac:(vm_compute;reflexivity) _ E).
intros entry last base Cu L A Room Tail.
apply (scratch_fields_sound (strlit "l") 24 log_header [strlit "cap"] eq_refl entry last _ _ _ _ _ Cu A);[| |exact Room|exact Tail].
- unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity.
- intros k [<-|[]];rewrite L,FLOOKUP_UPDATE;exists (panSem.Word cap);exact Cap.
Qed.
Definition table_header:=match function_body guestFn_htab_new_scratch with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition table_fields:=match table_header with Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition table_names:=List.map strlit ["key_len";"stride";"cap";"ncap"].
Lemma table_fields_checked:scratch_fields (strlit "t") 88 table_names table_fields=true.
Proof. reflexivity. Qed.
Theorem scratch_table_region {F} (s t:state 64 F) fp sp keylen cap ret :
code s=guest_table -> has_word s (strlit "key_len") keylen -> has_word s (strlit "cap") cap ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> evaluate(function_body guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
scratch_constructor_post s t fp sp 88 ret.
Proof.
intros C Key Cap Fp Sp Ord E;refine (header_allocation (strlit "t") 88 table_header s t fp sp ret C Fp Sp Ord ltac:(vm_compute;reflexivity) _ E).
intros entry last base Cu L A Room Tail.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
destruct (op_returns_word _ _ _ _ V) as (stride & ->).
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") cap) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord] in Guard.
assert (Fields:exists (st:state 64 F),code st=code entry /\ globals st=globals entry /\ memory st=memory entry /\
has_word st (strlit "t") base /\ scalar_bindings table_names st /\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context [if negb ?b then _ else _]=>destruct (negb b) in Guard end.
- rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+ unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn [table_names List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;
unfold before;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first [reflexivity|exact Key|exact Cap].
- rewrite (evaluate_eqn panLang.Skip) in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+ unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn [table_names List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;
unfold before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first [reflexivity|exact Key|exact Cap]. }
destruct Fields as (st & Cst & Gst & Mst & Base & Scalars & Done).
assert (Ast:scratch_state st (globals s) fp base) by (unfold scratch_state;rewrite Gst;exact A).
destruct (scratch_fields_sound _ _ _ _ table_fields_checked st z _ _ _ _ _ (eq_trans Cst Cu) Ast Base Scalars Room Done)
as (-> & Low & Outside);split;[reflexivity|split;[exact Low|intros a O;change (memory z a=memory entry a);rewrite Outside,Mst by exact O;reflexivity]].
Qed.
End Qz2ae.

Module Qz2af.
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
Import Qz3 Qz5 Qz1 Qz63 Qz49 Qz2a6 Qz2ad Qz2ae Qz17 Qz70 Qz51 Qz52 Qz31 Qz96 Qz7f Qze5 Qz4d Qz199 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition scratch_below {F} (s:state 64 F) fp (e:word 64):=
exists sp,FLOOKUP (globals s) frame_key=Some(ValWord fp) /\ FLOOKUP (globals s) scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Definition safe_below_offset {F} (limit:N) (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s -> scratch_below s fp e -> has_word s (strlit "e") e -> w2n e+280<=dimword 64 ->
w2n e<=w2n a<w2n e+limit -> evaluate(p,s)=(Some(panSem.Return ret),t) -> scratch_below t fp e /\ memory t a=memory s a.
Lemma store_safe_below {F limit} off rhs p : limit<=w2n off<280 -> @safe_below_offset F limit p ->
@safe_below_offset F limit (Seq (Store (Qz1.increment (strlit "e") off) rhs) p).
Proof.
intros Off Safe s t fp e a ret M A E Room Band Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & G).
assert (Au:scratch_below u fp e) by (unfold scratch_below;rewrite G;exact A).
assert (Eu:has_word u (strlit "e") e) by (unfold has_word;rewrite L;exact E).
destruct (Safe u t fp e a ret (mapped_preserved _ _ _ _ Put M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|rewrite Eq].
apply (store_above s u (Qz1.increment (strlit "e") off) rhs (e+off)%w (w2n e+limit) M (increment_eval _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma return_safe_below {F limit} : @safe_below_offset F limit (panLang.Return (Var Local (strlit "e"))).
Proof. intros s t fp e a ret M A E Room Band Run;apply return_local_state in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma containers_below {F} (s t:state 64 F) fp sp e sz a ret :
w2n sp<=w2n e -> w2n e<=w2n a -> scratch_constructor_post s t fp sp sz ret ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> scratch_below t fp e /\ memory t a=memory s a.
Proof.
intros Bound Hi (base & low & _ & Order & Below & Size & G & Mem) Fp;split.
- exists low;rewrite G,!FLOOKUP_UPDATE;repeat split;auto;lia.
- apply Mem;right;lia.
Qed.
Definition child_callee_safe {F} f args:=forall (s t:state 64 F) vs p ls sh fp e a ret,
mapped s -> scratch_below s fp e -> w2n e<=w2n a ->
extra.OPT_MMAP (eval s) args=Some vs -> lookup_code (code s) f vs=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),t) -> scratch_below t fp e /\ memory t a=memory s a.
Lemma bind_safe_below {F limit} k f args tail : k<>strlit "e" -> @child_callee_safe F f args -> @safe_below_offset F limit tail ->
@safe_below_offset F limit (DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp e a ret M A E Room Band Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct (Call s u vs pc ls sh fp e a v M A (proj1 Band) V L B) as (Au & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (entry:=st) in Tail end.
assert (Eu:has_word entry (strlit "e") e) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact E).
destruct (Safe entry last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Room Band Tail) as (At & Eq).
split;[exact At|exact (eq_trans Eq Mem)].
Qed.
Lemma child_list_safe {F} : @child_callee_safe F (strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (containers_below entry t fp sp e 24 a ret Below Hi
(scratch_list_region entry t fp sp (n2w 4) ret (proj1 M) eq_refl Fp Sp Order B) Fp).
Qed.
Lemma child_table_safe {F} : @child_callee_safe F (strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (containers_below entry t fp sp e 88 a ret Below Hi
(scratch_table_region entry t fp sp (n2w 20) (n2w 4) ret (proj1 M) eq_refl eq_refl Fp Sp Order B) Fp).
Qed.
Definition count_reads:=read_grant no_reads (strlit "htab_count").
Lemma count_checked:count_reads (strlit "htab_count")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma count_call_safe {F} args:@child_callee_safe F (strlit "htab_count") args.
Proof.
intros s t vs p ls sh fp e a ret M A Hi V L B;rewrite (proj1 M) in L.
pose proof (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) B) as Eq.
pose proof (f_equal snd Eq) as G;change (globals t=globals s) in G;split;[unfold scratch_below;rewrite G;exact A|exact (f_equal (fun d=>fst d a) Eq)].
Qed.
Lemma count_safe_below {F limit} k args tail : k<>strlit "e" -> @safe_below_offset F limit tail ->
@safe_below_offset F limit (Seq (Call (Some(Some(Local,k),None)) (strlit "htab_count") args) tail).
Proof.
intros Diff Safe s t fp e a ret M A E Room Band Run.
set (p:=Call (Some(Some(Local,k),None)) (strlit "htab_count") args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(p,s)) as [[ex|] u] eqn:Call.
{ injection Run as -> ->;exfalso;exact (frame_statement_exit p eq_refl _ _ _ Call). }
assert (Eq:memory_globals u=memory_globals s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [vs|] in Call;try discriminate Call;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L in Call;try discriminate Call.
destruct (clock s=?0) in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct (evaluate(b,_)) as [[res|] z] eqn:Body in Call;[destruct res|];try discriminate Call.
destruct (negb _) in Call;try discriminate Call;destruct (is_valid_value _ _ _ _) in Call;try discriminate Call;injection Call as <-.
rewrite (proj1 M) in L;exact (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) Body). }
pose proof (f_equal snd Eq) as G;change (globals u=globals s) in G.
assert (Au:scratch_below u fp e) by (unfold scratch_below;rewrite G;exact A).
pose proof (assigned_call_keeps (strlit "e") k (strlit "htab_count") args ltac:(congruence) s e E) as Keep;unfold Qz2a.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct (Safe u t fp e a ret (mapped_preserved _ _ _ _ Call M) Au Keep Room Band Run) as (At & Last).
split;[exact At|exact (eq_trans Last (f_equal (fun d=>fst d a) Eq))].
Qed.
Definition header_tail_safe {F}:=@safe_below_offset F 88.
Definition tail_store_safe {F}:=@store_safe_below F 88.
Definition child_bind_safe {F}:=@bind_safe_below F 88.
Definition assigned_count_safe {F}:=@count_safe_below F 88.
Definition tail_return_safe {F}:=@return_safe_below F 88.

Theorem frame_constructor_tail_safe {F}:@header_tail_safe F after_bitmap.
Proof.
apply (child_bind_safe (strlit "logs") (strlit "lst_new_scratch") _ _ ltac:(discriminate) (@child_list_safe F)).
do 3 (apply tail_store_safe;[split;vm_compute;congruence|]).
apply (child_bind_safe (strlit "del") (strlit "htab_new_scratch") _ _ ltac:(discriminate) (@child_table_safe F)).
do 3 (apply tail_store_safe;[split;vm_compute;congruence|]).
apply (child_bind_safe (strlit "acc_n") (strlit "htab_count") _ _ ltac:(discriminate) (@count_call_safe F _)).
apply tail_store_safe;[split;vm_compute;congruence|].
apply assigned_count_safe;[discriminate|].
do 4 (apply tail_store_safe;[split;vm_compute;congruence|]).
apply tail_return_safe.
Qed.

Definition after_message_pointer:=match after_bitmap with DecCall _ _ _ _ (Seq _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Theorem after_message_pointer_safe {F}:@safe_below_offset F 120 after_message_pointer.
Proof.
apply(bind_safe_below (strlit "del") (strlit "htab_new_scratch") _ _ ltac:(discriminate) (@child_table_safe F)).
do 3 (apply store_safe_below;[split;vm_compute;congruence|]).
apply(bind_safe_below (strlit "acc_n") (strlit "htab_count") _ _ ltac:(discriminate) (@count_call_safe F _)).
apply store_safe_below;[split;vm_compute;congruence|].
apply count_safe_below;[discriminate|].
do 4 (apply store_safe_below;[split;vm_compute;congruence|]).
apply return_safe_below.
Qed.
End Qz2af.

Module Qz2b0.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Definition child_arena {F} (s:state 64 F) (e:word 64):=exists fp sp,
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Lemma mapped_backward {F} p (s t:state 64 F) r : evaluate(p,s)=(r,t) -> mapped t -> mapped s.
Proof.
intros Run [C D];split;[rewrite <-(evaluate_code_invariant _ _ _ _ Run);exact C|
rewrite <-(proj1 (evaluate_invariants _ _ _ _ Run));exact D].
Qed.
Theorem cleared_frame_header_disjoint {F} (s t:state 64 F) e msg sm fm gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
has_word s (strlit "stack_mark") sm -> has_word s (strlit "mem_mark") fm ->
aligned 3 e -> w2n e+280<=dimword 64 -> (w2n msg+176<=w2n e \/w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty") /\gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
has_word u (strlit "msg") msg /\ has_word u (strlit "e") e /\
(forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory u a=memory s a) /\
memory t=memory last /\ globals t=globals last /\ (mapped s -> mapped u) /\ (child_arena s e -> child_arena u e) /\ evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Sm Fm Align Bounds Sep Room G B E.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & Clean).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cv.
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\
has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "stack_mark") sm /\ has_word entry (strlit "stk") stack)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct (header_setup_store 208 (local_arg "stack_mark") _ _ _ e sm ret De0 Sm0 Stores) as (x & Lx & Gx & Ox & T1).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct (header_setup_store 8 (local_arg "stk") _ _ _ e stack ret Ex Sx T1) as (y & Ly & Gy & Oy & T2).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct (header_setup_store 232 (panLang.Const(n2w 32)) _ _ _ e (n2w 32) ret Ey eq_refl T2) as (w & Lw & Gw & Ow & Tail).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).
assert (Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory w a=memory s a).
{ intros a Above;rewrite Ow,Oy,Ox;[|..];try solve [intro Eq;subst a;rewrite !frame_slot_offset in Above by lia;lia].
change (memory v a=memory s a);rewrite Mem;apply Clean;exact Above. }
assert (Cw:code w=guest_table).
{ pose proof (evaluate_code_invariant _ _ _ _ Tail) as Last.
pose proof (evaluate_code_invariant _ _ _ _ Stores) as Earlier.
rewrite Last in Earlier;exact (eq_trans Earlier (eq_trans Cv (eq_trans Cz C))). }
assert (Offset:forall i,i<=48 -> (w2n(msg+n2w i)%w<w2n e \/w2n e+280<=w2n(msg+n2w i)%w)) by (intros;rewrite frame_slot_offset by lia;lia).
assert (Mw:mapped s -> mapped w) by (intro Map;apply (mapped_backward _ _ _ _ Tail);exact (mapped_preserved _ _ _ _ E Map)).
destruct (frame_memory_to_gas_disjoint w endstate e msg fm gas bank ret Cw Ew Sw Fw Bounds Sep Room) as (u & last & Gas & Bank & Msg & Frame & Out & -> & (q & sp & Gu & Spw & Order) & MapU & End);
[unfold gas_cell;rewrite Far by (apply Offset;lia);exact G|unfold gas_cell;rewrite Far by (apply Offset;lia);exact B|exact Tail|].
assert (Map:mapped s -> mapped u) by auto.
assert (Arena:child_arena s e -> child_arena u e).
{ intros (oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change (FLOOKUP (globals z) (strlit "scratch_ptr")=Some(ValWord hi)) in Hi.
change (FLOOKUP (globals z) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize (Cap Ordered);change (w2n stack+1024<=w2n oldsp) in Cap.
assert (Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack)) by (rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(Key:FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty")).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals z);rewrite Gz;reflexivity. }
exists u,last;repeat first [assumption|reflexivity|split].
intros a Above;rewrite Out,Far by exact Above;reflexivity.
Qed.







Lemma mark_keeps_memory {F} (s t:state 64 F) name key pc ls sh ret :
FLOOKUP (code s) name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code (code s) name []=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return ret),t) ->
memory t=memory s.
Proof.
intros Fn L E;unfold lookup_code in L;rewrite Fn in L.
destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (FLOOKUP _ _) in E;try discriminate E;destruct (_<=?_) in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem frame_new_header_disjoint {F} (s t:state 64 F) msg fp sp gas bank ret :
code s=guest_table -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) child,FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty") /\ret=ValWord child /\ w2n fp<=w2n child /\ w2n child+280<=w2n sp /\
has_word u (strlit "e") child /\ has_word u (strlit "msg") msg /\
gas_cell u child 64=panSem.Word gas /\ gas_cell u child 72=panSem.Word bank /\
memory t=memory last /\ globals t=globals last /\ (mapped s -> mapped u) /\ child_arena u child /\ (forall a,(w2n a<w2n child \/w2n child+280<=w2n a) -> memory u a=memory s a) /\ evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C Msg Fp Sp Order Sep Bound G B E.
assert (SM:FLOOKUP (code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (rewrite C;vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;pose proof (mark_keeps_memory s _ _ _ _ _ _ _ SM Look M) as Mu.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ SM Sp Look M) as (Gu & Cu & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code (code ?st) _ _=_=>set (mid:=st) in Look' end.
assert (FM:FLOOKUP (code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (change (code mid) with (code u);rewrite Cu,C;vm_compute;reflexivity).
pose proof (mark_keeps_memory mid _ _ _ _ _ _ _ FM Look' M') as Mv.
assert (FpM:FLOOKUP (globals mid) (strlit "frame_mem_ptr")=Some(ValWord fp)) by (change (globals mid) with (globals u);rewrite Gu;exact Fp).
destruct (mark_binding_return _ _ _ _ _ mid _ _ _ FM FpM Look' M') as (Gv & Cv & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as (vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change (code v=code u) in Cv.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Above & Room & -> & Mz & Gz).
change (globals v=globals u) in Gv.
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu,Sp in S0;rewrite Gv,Gu,Fp in F0;injection S0 as <-;injection F0 as <-.
specialize (Room Order);set (e:=scratch_base (n2w 280) sp) in *;change (w2n e+280<=w2n sp) in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set (entry:=st) in Rest end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "stack_mark") sp /\ has_word entry (strlit "mem_mark") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De & Sr & Stack & Mark).
assert (Al:aligned 3 e=true) by (unfold e,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
change (memory z=memory v) in Mz;change (memory v=memory u) in Mv.
assert (Memory:memory entry=memory s) by (change (memory z=memory s);rewrite Mz,Mv,Mu;reflexivity).
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
destruct (cleared_frame_header_disjoint entry last'' e msg sp fp gas bank ret (eq_trans Cz (eq_trans Cv (eq_trans Cu C))) De Sr Stack Mark Al ltac:(pose proof(w2n_lt sp);lia) ltac:(change(w2n fp<=w2n e) in Above;lia) Bound)
as (a & endstate & Key & Reg & Reserve & MsgA & Ea & Far & Mlast & Glast & Map & Arena & End);
[unfold gas_cell;rewrite Memory;exact G|unfold gas_cell;rewrite Memory;exact B|exact Rest|].
assert (A0:child_arena entry e).
{ exists fp,e;change (globals entry) with (globals z);rewrite Gz,!FLOOKUP_UPDATE;change (globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
specialize (Arena A0);assert (Ma:mapped s -> mapped a) by (intro Ms;apply Map;apply (mapped_backward _ _ _ _ Rest);exact (mapped_preserved _ _ _ _ E Ms)).
assert(Empty:FLOOKUP(globals a)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty")).
{ rewrite Key;change(globals entry) with (globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;reflexivity. }
exists a,endstate,e;repeat first [assumption|reflexivity|split].
intros addr H;rewrite Far,Memory by exact H;reflexivity.
Qed.
End Qz2b0.

Module Qz2b1.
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
Import Qz3 Qz5 Qz1 Qz63 Qz49 Qz2a6 Qz2ad Qz2ae Qz17 Qz70 Qz51 Qz52 Qz31 Qz96 Qz7f Qze5 Qz4d Qz199 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz46 Qz2af Qz4c Qzdb.
Lemma scratch_after_store {F} (s t:state 64 F) p rhs fp e:
scratch_below s fp e ->evaluate(Store p rhs,s)=(None,t) ->scratch_below t fp e.
Proof. intros A E;unfold scratch_below;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact A. Qed.

Theorem frame_tail_message_pointer {F} (s t:state 64 F) fp e msg ret:
mapped s ->scratch_below s fp e ->has_word s (strlit "e") e ->has_word s (strlit "msg") msg ->
w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 112=panSem.Word msg.
Proof.
intros M Arena E Msg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Stores & ->).
destruct(@child_list_safe F s u vs pc ls sh fp e e v M Arena ltac:(lia) V L B) as (Au & _).
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert(P:has_word entry (strlit "e") e /\has_word entry (strlit "msg") msg).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(return_after_store _ _ _ _ _ _ Stores) as (a & Logs & More).
destruct(return_after_store _ _ _ _ _ _ More) as (b & Flag & More').
destruct(return_after_store _ _ _ _ _ _ More') as (c & Ptr & Tail).
pose proof(proj1(store_keeps_bindings _ _ _ _ Logs)) as L1;pose proof(proj1(store_keeps_bindings _ _ _ _ Flag)) as L2.
assert(Eb:has_word b (strlit "e") e) by (unfold has_word;rewrite L2,L1;exact(proj1 P)).
assert(Mb:has_word b (strlit "msg") msg) by (unfold has_word;rewrite L2,L1;exact(proj2 P)).
destruct(stored_word b c _ (Var Local(strlit "msg")) _ msg (increment_eval b _ _ (n2w 112) Eb) Mb Ptr) as (_ & Cell & _).
assert(Ac:scratch_below c fp e) by (exact(scratch_after_store _ _ _ _ _ _ (scratch_after_store _ _ _ _ _ _ (scratch_after_store _ _ _ _ _ _ (Au:scratch_below entry fp e) Logs) Flag) Ptr)).
assert(Mc:mapped c) by (exact(mapped_preserved _ _ _ _ Ptr (mapped_preserved _ _ _ _ Flag (mapped_preserved _ _ _ _ Logs (mapped_preserved _ _ _ _ B M:mapped entry))))).
assert(Ec:has_word c (strlit "e") e) by (unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Ptr));exact Eb).
destruct(@after_message_pointer_safe F c last fp e (e+n2w 112)%w ret Mc Ac Ec Room
ltac:(rewrite frame_slot_offset by lia;lia) Tail) as (_ & Keep).
change(memory last (e+n2w 112)%w=panSem.Word msg);rewrite Keep;exact Cell.
Qed.
End Qz2b1.

Module Qz2b2.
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
Import Qz3 Qz5 Qz1 Qz63 Qz49 Qz2a6 Qz2ad Qz2ae Qz17 Qz70 Qz51 Qz52 Qz31 Qz96 Qz7f Qze5 Qz4d Qz199 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz46 Qz2af Qz4c Qzdb.
Import Qz180 Qz196 Qzd7.
Definition empty_word {F} (s:state 64 F):=exists w,FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w).
Definition word_locals {F} keys (s:state 64 F):=forall k,List.In k keys ->exists w,has_word s k w.
Definition frame_effect {F} f args:=forall (s t:state 64 F) vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->empty_word s ->w2n e<=w2n a ->
extra.OPT_MMAP(eval s) args=Some vs ->lookup_code(code s) f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Lemma constructor_effect {F} (s t:state 64 F) fp sp e bytes a v:
w2n sp<=w2n e ->w2n e<=w2n a ->scratch_constructor_post s t fp sp bytes v ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->empty_word s ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp (w & Empty);destruct(containers_below _ _ _ _ _ _ _ _ Below Above Post Fp) as (Ar & Mem).
destruct Post as (base & low & R & _ & _ & _ & G & _).
split;[exact Ar|split;[exists w;rewrite G,FLOOKUP_UPDATE;exact Empty|split;[exact Mem|exists base;exact R]]].
Qed.
Lemma list_effect {F} : @frame_effect F (strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (constructor_effect entry t fp sp e 24 a ret Below Hi
(scratch_list_region entry t fp sp (n2w 4) ret (proj1 M) eq_refl Fp Sp Order B) Fp Empty).
Qed.
Lemma table_effect {F} : @frame_effect F (strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (constructor_effect entry t fp sp e 88 a ret Below Hi
(scratch_table_region entry t fp sp (n2w 20) (n2w 4) ret (proj1 M) eq_refl eq_refl Fp Sp Order B) Fp Empty).
Qed.

Lemma count_effect {F} args:@frame_effect F (strlit "htab_count") args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP guest_table(strlit "htab_count")=Some([(strlit "t",One)],(function_body guestFn_htab_count,One))) by (vm_compute;reflexivity).
pose proof(Lookup) as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(returned_expression _ _ _ _ Run) as R;destruct(read_one_scalar _ _ _ R) as ([w] & ->).
rewrite evaluate_eqn in Run;cbn [function_body guestFn_htab_count body evaluate_body] in Run;cbv [function_body guestFn_htab_count body] in R;rewrite R in Run.
destruct(_<=?_) in Run;[injection Run as <-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition scalar_field keys (rhs:exp 64):Prop:=match rhs with
|panLang.Const _|panLang.Load One _=>True|Var Local k=>List.In k keys|Var Global k=>k=strlit "evm_empty"|_=>False end.
Lemma scalar_field_value {F} keys (s:state 64 F) rhs v:
word_locals keys s ->empty_word s ->scalar_field keys rhs ->eval s rhs=Some v ->exists w,v=ValWord w.
Proof.
intros Keys (zero & G) Good R;destruct rhs;cbn [scalar_field] in Good;try contradiction.
- injection R as <-;eauto.
- destruct v0;[destruct(Keys _ Good) as (w & V);change(FLOOKUP(locals s) m=Some v) in R;rewrite V in R|subst;change(FLOOKUP(globals s)(strlit "evm_empty")=Some v) in R;rewrite G in R];injection R as <-;eauto.
- destruct s0;try contradiction;destruct(read_one_scalar _ _ _ R) as ([w] & ->);exists w;reflexivity.
Qed.
Definition tail_preserves_message {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->w2n e+280<=w2n a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma field_tail {F} keys off rhs p: w2n off<280 ->scalar_field keys rhs ->@tail_preserves_message F keys p ->
@tail_preserves_message F keys (Seq(Store(Qz1.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;intro Eq;subst a;unfold word_add in Sep;rewrite w2n_n2w in Sep;pose proof(N.Div0.mod_le (w2n e+w2n off) (dimword 64));lia.
Qed.

Lemma returned_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@frame_effect F f args ->@tail_preserves_message F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->w2n e+280<=w2n a ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma bind_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_preserves_message F (k::keys) p ->@tail_preserves_message F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_preserves_message F (k::keys) p ->@tail_preserves_message F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem frame_tail_outside {F}:@tail_preserves_message F [strlit "msg"] after_bitmap.
Proof.
apply(bind_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@list_effect F)).
do 3 (apply field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(bind_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@table_effect F)).
do 3 (apply field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(bind_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply field_tail;[vm_compute;reflexivity|cbn;auto|].
apply(assign_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4 (apply field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End Qz2b2.

Module Qz2b3.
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
Import Qz3 Qz5 Qz1 Qzdb Qz2af Qz2ad Qz2a6 Qz17 Qz46 Qze5 Qz2b0 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2b1.
Theorem initialized_frame_fields {F} (s t:state 64 F) e msg fp sp len gas bank ret :
mapped s -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 112=panSem.Word msg /\ ret=ValWord e /\ gas_cell t e 64=panSem.Word gas /\ gas_cell t e 72=panSem.Word bank /\ scratch_below t fp e.
Proof.
intros Map De Sr Fp Sp Ord Below Room Len Fit Reg Bank Run.
destruct (frame_gas_after_bitmap_mapped s t e msg fp sp len gas bank ret (proj1 Map) De Sr Fp Sp Ord Below Room Len Fit Reg Bank Run)
as (u & last & bm & G & B & Jd & Eu & Mu & Low & Size & Gu & MapU & Mt & Gt & Tail).
assert (Au:scratch_below u fp e).
{ exists bm;rewrite Gu,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Fp;lia. }
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound (strlit "e") after_bitmap);[reflexivity|exact Eu|exact Tail]).
assert (Post:forall i,i<88 -> scratch_below last fp e /\ gas_cell t e i=gas_cell u e i).
{ intros i Off;unfold gas_cell;rewrite Mt;apply (frame_constructor_tail_safe u last fp e _ ret (MapU Map) Au Eu Room);[rewrite frame_slot_offset by lia;lia|exact Tail]. }
destruct (Post 64 ltac:(lia)) as (Bounds & Reg').
destruct (Post 72 ltac:(lia)) as (_ & Bank').
split;[unfold gas_cell;rewrite Mt;exact(frame_tail_message_pointer u last fp e msg ret (MapU Map) Au Eu Mu Room Tail)|].
rewrite Reg',Bank';repeat split;try assumption;unfold scratch_below in *;rewrite Gt;exact Bounds.
Qed.



Theorem frame_new_disjoint_fields {F} (s t:state 64 F) msg fp sp len gas bank ret :
mapped s -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ w2n child+280<=w2n sp /\gas_cell t child 112=panSem.Word msg /\
gas_cell t child 64=panSem.Word gas /\ gas_cell t child 72=panSem.Word bank /\ child_arena t child.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len Fit G B E.
destruct (frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & _ & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert (Lu:gas_cell u msg 120=panSem.Word len).
{ unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len. }
destruct (initialized_frame_fields u last e msg lo hi len gas bank ret (MapU Map) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run) as (Pointer & Ret & Paid & Reserve & hi' & Lo & Hi & Bounds).
exists e;split;[exact R|split;[exact Gap|split;[unfold gas_cell;rewrite Mt;exact Pointer|]]].
split;[unfold gas_cell;rewrite Mt;exact Paid|split;[unfold gas_cell;rewrite Mt;exact Reserve|exists lo,hi';rewrite Gt;tauto]].
Qed.





Import Qz2b2.
Theorem frame_new_disjoint_payload {F} (s t:state 64 F) msg fp sp len gas bank ret:
mapped s ->empty_word s ->has_word s (strlit "msg") msg ->
FLOOKUP(globals s) frame_key=Some(ValWord fp) ->FLOOKUP(globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros Map Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
destruct(frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & Key & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:gas_cell u msg 120=panSem.Word len) by (unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len).
destruct(frame_bitmap_footprint u last e msg lo hi len gas bank ret (proj1(MapU Map)) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run)
as (v & endstate & bm & Far' & _ & _ & _ & Ev & Mv & Base & Size & Globals & MapV & Mt' & _ & Tail).
assert(Ar:scratch_below v lo e) by (exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:empty_word v) by (unfold empty_word;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals [strlit "msg"] v) by (intros k [<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(frame_tail_outside v endstate lo e a ret (MapV(MapU Map)) Ar EmptyV Ev K ltac:(lia) Tail),Far',Far by lia;reflexivity.
Qed.
Theorem frame_new_payload_memory {F} (s t:state 64 F) msg fp sp len gas bank ret:
mapped s ->empty_word s ->has_word s (strlit "msg") msg ->
FLOOKUP(globals s) frame_key=Some(ValWord fp) ->FLOOKUP(globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Empty S Fp Sp O Sep Room L Fit G B E;exact(frame_new_disjoint_payload _ _ _ _ _ _ _ _ _ M Empty S Fp Sp O (or_intror Sep) Room L Fit G B E).
Qed.
End Qz2b3.

Module Qz2b4.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Theorem install_continuation_footprint {F} (s t:state 64 F) rec parent previous child kind msg ret :
has_word s (strlit "rec") rec -> has_word s (strlit "parent") parent ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord previous) ->
has_word s (strlit "child") child -> has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(install_continuation,s)=(Some(panSem.Return ret),t) ->
ret=ValWord child /\ FLOOKUP (globals t) (strlit "ev")=Some(ValWord child) /\
FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ frame_link t rec parent previous kind msg /\
(forall a,(forall off,List.In off [0;8;16;40] -> a<>(rec+n2w off)%w) -> memory t a=memory s a).
Proof.
intros Rec P Prev Child K M E.
destruct (record_write_return 0 (Var Local(strlit "parent")) _ s t ret rec parent Rec P E)
as (u & L0 & G0 & W0 & O0 & E1).
assert (Ru:has_word u (strlit "rec") rec) by (unfold has_word;rewrite L0;exact Rec).
assert (PrevU:eval u (Var Global (strlit "cur_cont"))=Some(ValWord previous)) by
(change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous));rewrite G0;exact Prev).
destruct (record_write_return 8 _ _ u t ret rec previous Ru PrevU E1) as (v & L1 & G1 & W1 & O1 & E2).
assert (Rv:has_word v (strlit "rec") rec) by (unfold has_word;rewrite L1;exact Ru).
assert (Kv:eval v (Var Local(strlit "kind"))=Some(ValWord kind)) by
(unfold has_word in K;cbn [eval];rewrite L1,L0;exact K).
destruct (record_write_return 16 _ _ v t ret rec kind Rv Kv E2) as (z & L2 & G2 & W2 & O2 & E3).
assert (Rz:has_word z (strlit "rec") rec) by (unfold has_word;rewrite L2;exact Rv).
assert (Mz:eval z (Var Local(strlit "msg"))=Some(ValWord msg)) by
(cbn [eval];rewrite L2,L1,L0;exact M).
destruct (record_write_return 40 _ _ z t ret rec msg Rz Mz E3) as (a & L3 & G3 & W3 & O3 & E4).
assert (Ca:has_word a (strlit "child") child) by (unfold has_word;rewrite L3,L2,L1,L0;exact Child).
assert (Ra:has_word a (strlit "rec") rec) by (unfold has_word;rewrite L3;exact Rz).
apply (set_frame_global _ _ _ _ _ _ _ Ca) in E4;apply (set_frame_global _ _ _ (set_global (strlit "ev") (ValWord child) a) _ _ _ Ra) in E4.
rewrite evaluate_eqn in E4;cbn [evaluate_body eval set_global set_globals locals] in E4;rewrite Ca in E4.
destruct (_<=?_) in E4;[injection E4 as <- <-|discriminate E4].
split;[reflexivity|];cbn [empty_locals set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|]].
split;[|intros addr D;change (memory a addr=memory s addr);rewrite O3,O2,O1,O0 by (apply D;cbn;auto);reflexivity].
change (frame_link a rec parent previous kind msg);unfold frame_link,gas_cell in *.
rewrite <-(proj1 WORD_ADD_0 rec) at 1.
split;[rewrite O3,O2,O1 by frame_offsets;exact W0|].
split;[rewrite O3,O2 by frame_offsets;exact W1|split;[rewrite O3 by frame_offsets;exact W2|exact W3]].
Qed.

Import Qza8.
Theorem frame_open_tail_memory {F} (s t:state 64 F) child parent kind msg ret :
code s=guest_table -> child_arena s child -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child) /\
(forall a,w2n child<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (right;lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.

Import Qz2b2.
Theorem frame_open_disjoint_memory {F} (s t:state 64 F) parent kind msg fp sp len gas bank ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,(empty_word s ->forall a,w2n sp<=w2n a ->memory t a=memory s a) /\ ret=ValWord child /\ FLOOKUP (globals t) (strlit "ev")=Some(ValWord child) /\
w2n child+280<=w2n sp /\gas_cell t child 112=panSem.Word msg /\ gas_cell t child 64=panSem.Word gas /\ gas_cell t child 72=panSem.Word bank /\
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child).
Proof.
intros Map Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_disjoint_fields entry u msg fp sp len gas bank val Map eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New) as (child & -> & Gap & Ptr & Reg & Reserve & Arena).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
assert(Far:empty_word s ->forall a,w2n sp<=w2n a ->memory z a=memory s a).
{ intros Empty a Above;rewrite Keep by lia;exact(frame_new_disjoint_payload entry u msg fp sp len gas bank (ValWord child) Map Empty eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New a Above). }
exists child;split;[exact Far|];split;[exact Result|split;[exact Global|split;[exact Gap|]]].
split;[change(memory z (child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Ptr|rewrite frame_slot_offset by (pose proof(w2n_lt sp);lia);lia]|].
split;[|split;[|exact Position]];[change (memory z (child+n2w 64)%w=panSem.Word gas)|change (memory z (child+n2w 72)%w=panSem.Word bank)];rewrite !Keep;try (rewrite frame_slot_offset by (pose proof (w2n_lt sp);lia);lia);auto.
Qed.
Theorem frame_open_message_memory {F} (s t:state 64 F) parent kind msg fp sp len gas bank ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n msg -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,(empty_word s ->forall a,w2n sp<=w2n a ->memory t a=memory s a) /\ ret=ValWord child /\ FLOOKUP (globals t) (strlit "ev")=Some(ValWord child) /\
w2n child+280<=w2n sp /\gas_cell t child 112=panSem.Word msg /\ gas_cell t child 64=panSem.Word gas /\ gas_cell t child 72=panSem.Word bank /\
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child).
Proof. intros M Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank Run.
exact(frame_open_disjoint_memory _ _ _ _ _ _ _ _ _ _ _ M Ev Cont K Msg Fp Sp Order (or_intror Sep) Room Len Fit Gas Bank Run).
Qed.
End Qz2b4.

Module Qz2b5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz2a5 Qz150 Qz2b4 Qzdb Qz46 Qz3 Qz1 Qz4a Qz5f Qz2a6 Qz2b2 Qze5 Qz17.
Open Scope N_scope.

Inductive saved_gas {F} (s:state 64 F) (lower:N):word 64->N->Prop:=
| saved_root rec:lower<=w2n rec ->w2n rec+104<=dimword 64 ->
gas_cell s rec 16=panSem.Word(n2w 0) ->saved_gas s lower rec 0
| saved_parent rec parent prev kind msg pr pb ancestors:
lower<=w2n rec ->w2n rec+104<=dimword 64 ->lower<=w2n parent ->w2n parent+280<=dimword 64 ->
kind<>n2w 0 ->frame_link s rec parent prev kind msg ->
gas_cell s parent 64=panSem.Word pr ->gas_cell s parent 72=panSem.Word pb ->
saved_gas s lower prev ancestors ->saved_gas s lower rec (w2n pr+w2n pb+ancestors).
Definition live_gas {F} (s:state 64 F) total:=exists ev rec reg bank ancestors,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell s ev 64=panSem.Word reg /\gas_cell s ev 72=panSem.Word bank /\
saved_gas s 0 rec ancestors /\total=w2n reg+w2n bank+ancestors.
End Qz2b5.

Module Qz2b6.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz7e Qz1a3 Qz19b Qz7f Qz5 Qz3 Qz1 Qzdb Qz24c Qz24b Qz24a Qz24d Qz51 Qz50.
Open Scope N_scope.

Definition gas_balance {F} (s:state 64 F) ev v:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\gas_cell s ev 64=panSem.Word v.






Fixpoint straight_gas (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| panLang.Skip=>true
| Seq a b|If _ a b=>straight_gas allow a && straight_gas allow b
| Call (Some(None,None)) f _=>allow f
| _=>false end.


Local Opaque evaluate guest_table.



Fixpoint prefix_gas (mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):bool:=
if mark p then true else match p with
| Dec _ _ _ q=>prefix_gas mark allow q
| Seq a b=>straight_gas allow a && prefix_gas mark allow b
| DecCall _ _ f _ q=>allow f && prefix_gas mark allow q
| _=>false end.



Import Qz123 Qz247 Qz126 Qz3e Qz24e Qz196 Qz63 Qz4d Qz24c Qza8 Qz195.






Definition middle_calls (f:mlstring):bool:=existsb (fun x=>bool_decide (x=f))
(List.map strlit ["warm_address";"calculate_delegation_cost";"charge_gas";"ext_code_of"]).













Definition reservation_observed {F} f (next:state 64 F) out (before after fee:word 64):=
exists (site rest final:state 64 F) ev request child saved,
gas_balance next ev after /\ has_word site (strlit "gw") request /\
gas_cell rest ev 64=panSem.Word saved /\
FLOOKUP(locals rest)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\
evaluate(after_reserve(function_body f),rest)=(Some(panSem.Return out),final) /\
w2n fee+w2n saved+w2n child<=w2n before.
End Qz2b6.

Module Qz2b7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz19d ProtectedGlobal Qz2b6 Qz5 Qz3 Qz45 Qz19e Qz7e Qz19b Qz7f Qz1.
Open Scope N_scope.

Fixpoint misses_words (protected dst:word 64) (ws:list(word_lab 64)):Prop:=
match ws with []=>True|_::rest=>protected<>dst /\ misses_words protected (dst+byte.bytes_in_word)%w rest end.
Lemma misses_words_sound protected dst ws dm m m':
misses_words protected dst ws ->mem_stores dst ws dm m=Some m' ->m' protected=m protected.
Proof.
revert dst m;induction ws as [|w ws IH];intros dst m Sep E;cbn [mem_stores] in E.
- injection E as <-;reflexivity.
- destruct Sep as [Here Tail];unfold mem_store in E;destruct(classical_dec _) in E;[|discriminate].
rewrite(IH _ _ Tail E),combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Definition table_writes_separate {F} root (start:state 64 F) addr:=
(forall e value s dst v,reached root start (Store e value) s ->eval s e=Some(ValWord dst) ->
eval s value=Some v ->misses_words addr dst (flatten v)) /\
(forall e value s dst,reached root start (StoreByte e value) s ->eval s e=Some(ValWord dst) ->addr<>byte_align dst).
Definition table_leaf (p:prog 64):=match p with StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Definition table_writes (_ _:exp 64):=true.
Local Opaque evaluate guest_table.
Lemma separated_stores {F} root (start:state 64 F) addr:table_writes_separate root start addr ->
(forall p,table_leaf p=true ->preserves_cell root start addr p) /\
(forall a e,table_writes a e=true ->preserves_cell root start addr (Store a e)).
Proof.
intros [Words Bytes];split.
- intros p Check;destruct p;cbn [table_leaf] in Check;try discriminate Check;
intros s t r R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;try solve [injection E as <- <-;reflexivity].
destruct(eval s e) as [[[dst]| | ]|] eqn:A;try solve [injection E as <- <-;reflexivity].
destruct(eval s e0) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
pose proof(Bytes _ _ _ _ R A) as Sep.
unfold mem_store_byte in E;destruct(memory s _) as [old];destruct(classical_dec _) in E;injection E as <- <-;[|reflexivity].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
- intros a e _ s t r R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[dst]| | ]|] eqn:A;try solve [injection E as <- <-;reflexivity].
destruct(eval s e) as [v|] eqn:V;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _) as [m|] eqn:P;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Words _ _ _ _ _ R A V) P).
Qed.
Fixpoint table_routine (depth:nat) (f:mlstring):bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>effect_body table_leaf table_writes (table_routine d) p|None=>false end end.
Lemma table_routine_sound {F} root (start:state 64 F) addr d:
code start=guest_table ->table_writes_separate root start addr ->cell_calls root start addr (table_routine d).
Proof.
intros Code Layout;destruct(separated_stores _ _ _ Layout) as [Leaf Words].
induction d as [|d IH];intros f vs p ls rt Safe L;cbn [table_routine] in Safe;
destruct(bool_decide(f=strlit "trap_with")) eqn:Trap.
1,3: apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite trap_lookup in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate];intros s t r R Run;rewrite(trap_memory _ _ _ Run);reflexivity.
- discriminate Safe.
- destruct(FLOOKUP guest_table f) as [[args [b sh]]|] eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(checked_effect_body _ _ _ Code _ _ _ IH Leaf Words _ Safe).
Qed.
End Qz2b7.

Module Qz2b8.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz19e.
Open Scope N_scope.

Fixpoint checked_writes (p:prog 64):bool:=match p with
| Store32 _ _=>false
| ExtCall _ _ _ _ (Const n)=>bool_decide(n=n2w 0)
| ExtCall _ _ _ _ _=>false
| Seq a b|If _ a b=>checked_writes a && checked_writes b
| While _ b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b)))) _ _=>checked_writes b
| _=>true end.
Definition checked_function (item:funname*(list(varname*shape)*(prog 64*shape))):=checked_writes (fst(snd(snd item))).
Example checked_guest_writes:List.forallb checked_function (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_fun_lookup name args p rt:FLOOKUP guest_table name=Some(args,(p,rt)) ->checked_writes p=true.
Proof.
unfold guest_table at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
pose proof checked_guest_writes as H;rewrite List.forallb_forall in H;exact(H _ L).
Qed.
Local Opaque guest_table evaluate.
Lemma checked_callee {F} (s:state 64 F) f args p ls sh:code s=guest_table ->entry_call s f args p ls sh ->checked_writes p=true.
Proof.
intros C (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[xs [b rt]]|] eqn:B;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(checked_fun_lookup _ _ _ _ B).
Qed.

Lemma child_decreases {F} p (s:state 64 F) q u:child_run p s q u ->eval_lt (q,u) (p,s).
Proof.
intro H;destruct H;unfold eval_lt;cbn [fst snd psize].
all:try match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as (? & _ & _ & ?) end.
all:try match goal with E:evaluate(_,_) = (_,_) |- _=>pose proof(evaluate_clock _ _ _ _ E) end.
all:cbn [set_var set_locals locals set_clock dec_clock clock] in *;try lia.
destruct(negb _);cbn [psize];lia.
Qed.

Lemma checked_child {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->checked_writes p=true ->checked_writes q=true.
Proof.
intros Step C Q;destruct Step;try exact Q;try solve [eapply checked_callee;eassumption].
all:cbn [checked_writes] in Q;apply Bool.andb_true_iff in Q as [A B];try assumption.
destruct(negb _);assumption.
Qed.

Lemma shared_read_memory {F} op vk k a:@keeps_memory F (ShMemLoad op vk k a).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(lookup_kvar vk k s) as [[[old]| | ]|];try solve[injection E as <- <-;reflexivity].
unfold sh_mem_load in E;repeat match type of E with context [match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;destruct vk;reflexivity.
Qed.

Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:table_writes_separate root start addr.
Lemma run_memory_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
clear IH.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
lazymatch type of Reach with reached _ _ ?cmd _=>exact(proj1 (separated_stores _ _ _ Layout) cmd eq_refl _ _ _ Reach E) end|
exact(proj2 (separated_stores _ _ _ Layout) _ _ eq_refl _ _ _ Reach E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact D.
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
End Footprint.

Lemma reached_checked {F} root (start:state 64 F) p s:
code start=guest_table ->checked_writes root=true ->reached root start p s ->checked_writes p=true.
Proof.
intros C Q Path;induction Path;[exact Q|exact(checked_child _ _ _ _ H (path_code _ _ C _ _ Path) IHPath)].
Qed.

Theorem reached_memory_cell {F} root (start:state 64 F) addr p s:
code start=guest_table ->checked_writes root=true ->table_writes_separate root start addr ->
reached root start p s ->memory s addr=memory start addr.
Proof.
intros C Q L Path;induction Path;[reflexivity|].
rewrite <-IHPath;pose proof(reached_checked _ _ _ _ C Q Path) as Safe.
destruct H;try reflexivity.
- exact(run_memory_cell _ _ _ C L (p,s) (reached_child _ _ _ _ _ _ Path (seq_left_run _ _ _)) (proj1(proj1(Bool.andb_true_iff _ _) Safe)) _ _ H).
- exact(run_memory_cell _ _ _ C L (p,dec_clock s) (reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ H H0 H1)) Safe _ _ H2).
- pose proof(reached_child _ _ _ _ _ _ Path (called_run _ _ _ _ _ _ _ H)) as Call.
exact(run_memory_cell _ _ _ C L (_,_) Call (checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ Path) H) _ _ H0).
- pose proof(reached_child _ _ _ _ _ _ Path (bound_run _ _ _ _ _ _ _ _ _ H)) as Call.
exact(run_memory_cell _ _ _ C L (_,_) Call (checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ Path) H) _ _ H0).
Qed.
End Qz2b8.

Module Qz2b9.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Definition resume_fields:list (N*mlstring):=[
(24,strlit "snapshot");(96,strlit "csnap");(48,strlit "child_mark");(56,strlit "child_mem_mark");
(64,strlit "new_account_charged");(72,strlit "out_start");(80,strlit "out_size");(88,strlit "contract_address")].
Definition start_frame_call:prog 64:=Seq (Call (Some(None,None)) (strlit "frame_start") [])
(panLang.Return (panLang.Const(n2w 0))).
Fixpoint fill_resume (fields:list (N*mlstring)) :prog 64:=match fields with
| []=>start_frame_call
| (off,key)::rest=>Seq (Store (gas_addr (strlit "cur_cont") off) (Var Local key)) (fill_resume rest)
end.












Definition resume_setup:=DecCall (strlit "snapshot") One (strlit "state_snapshot") [] (fill_resume resume_fields).
Definition after_open:prog 64:=Seq panLang.Skip (Seq panLang.Skip resume_setup).
Definition resume_args:=List.map strlit ["child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Definition scalar_locals {F} (s:state 64 F) keys:=forall k,List.In k keys -> exists w,has_word s k w.




Import Qz2b2.
End Qz2b9.

Module Qz2ba.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2b4 Qz2a6.

Import Qz2b9 Qz51 Qz2b2 Qz17.
Fixpoint saved_key (fields:list(N*mlstring)) (slot:N):option mlstring:=
match fields with []=>None | (offset,key)::rest=>
match saved_key rest slot with Some k=>Some k|None=>if offset=?slot then Some key else None end end.

Definition stored_fields {F} (fields:list(N*mlstring)) (s entry:state 64 F) rec:=
forall slot,slot<104 -> match saved_key fields slot with
| Some key=>forall w,has_word s key w ->gas_cell entry rec slot=panSem.Word w
| None=>gas_cell entry rec slot=gas_cell s rec slot end.











Import Qz2a5.
End Qz2ba.

Module Qz2bb.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem.
Import Ast.
Import Qz2b8 Qz2b7 Qz7e Qz5 Qz3 Qzdb Qz150 Qz2ba Qz51.
Open Scope N_scope.

Definition refund_value (flag:word 64):N:=if bool_decide(flag=n2w 0) then 0 else 183600.

Inductive pending_refunds {F} (s:state 64 F) (root:word 64):word 64->list (word 64*word 64)->Prop:=
| refunds_root :gas_cell s root 16=panSem.Word(n2w 0) ->pending_refunds s root root []
| refunds_child rec prev kind flag tail:
kind<>n2w 0 ->gas_cell s rec 16=panSem.Word kind ->gas_cell s rec 8=panSem.Word prev ->
gas_cell s rec 64=panSem.Word flag ->pending_refunds s root prev tail ->
pending_refunds s root rec ((rec,flag)::tail).

Definition refundable_total (stack:list (word 64*word 64)):=fold_right (fun p n=>refund_value(snd p)+n) 0 stack.
End Qz2bb.

Module Qz2bc.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz152.
Definition completed (r:option(result 64)):=r=None \/ exists v,r=Some(panSem.Return v).


Lemma if_zero_enter {F} (g:exp 64) yes no (s t:state 64 F) r :
eval s g=Some(ValWord(n2w 0)) -> evaluate(If g yes no,s)=(r,t) -> evaluate(no,s)=(r,t).
Proof. intros G E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;exact E. Qed.

Definition incorporate_success_call:prog 64:=Call (Some(None,None)) (strlit "incorporate_child_on_success") [Var Local(strlit "child")].
Definition success_entry {F} (s:state 64 F) child :=
set_locals (FEMPTY |+ (strlit "child",ValWord child)) (dec_clock s).
End Qz2bc.

Module Qz2bd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import Qz19d ProtectedGlobal Qz2b6 Qz2b7 Qz5 Qz3 Qz45 Qz19e Qz7e Qz19b Qz7f Qz1.
Open Scope N_scope.



Section Preserve.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).




Hypothesis Code:code start=guest_table.
Hypothesis Layout:table_writes_separate root start addr.



Definition ordinary_atom (p:prog 64):=match p with
| panLang.Skip|Assign Local _ _|Store _ _|StoreByte _ _|Primitive _ _ _|Raise _ _|panLang.Return _|panLang.Break|panLang.Continue=>true
| Assign Global k _=>bool_decide(k<>strlit "ev")
| _=>false end.



Fixpoint observation_check (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| Seq a b|If _ a b=>observation_check allow a && observation_check allow b
| Dec _ _ _ b|While _ b=>observation_check allow b
| DecCall _ _ f _ b=>allow f && observation_check allow b
| Call (Some(Some(Global,_),_)) _ _=>false
| Call (Some(_,Some(_,(_,b)))) f _=>allow f && observation_check allow b
| Call _ f _=>allow f
| _=>ordinary_atom p end.
Local Opaque evaluate guest_table.





End Preserve.
Local Opaque evaluate guest_table.

Fixpoint helper_routine (depth:nat) (f:mlstring):bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>observation_check (helper_routine d) p|None=>false end end.







Definition access_helpers:=List.map strlit ["warm_address";"ext_code_of";"calculate_delegation_cost"].



Definition helper_write_layout {F} root (start:state 64 F):=forall f (vs:list(panSem.v 64)) p ls rt entry ev,
List.In f access_helpers ->lookup_code guest_table f vs=Some(p,(ls,rt)) ->reached root start p entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->table_writes_separate p entry (ev+n2w 64)%w.





Import Qz24a Qz24d.
End Qz2bd.

Module Qz2be.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz152.
Import Qz2bc Qz2bd Qz2b7 Qz7e.

Definition cleanup_release := match finish_dispatch with Seq _ q=>q|_=>panLang.Skip end.
Definition cleanup_copy := match finish_dispatch with Seq (If _ _ (Seq _ q)) _=>q|_=>panLang.Skip end.
Definition cleanup_result := match finish_dispatch with Seq (If _ _ (Seq (If _ _ (Seq _ q)) _)) _=>q|_=>panLang.Skip end.
End Qz2be.

Module Qz2bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7f Qz5 Qz3 Qz7e Qz19d ProtectedGlobal Qz2b7 Qza5 Qz2be Qz2a5 Qz2b8.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Definition frame_offset (e:exp 64):option (word 64):=match e with
| Op Add [Var Global k;Const n]=>if bool_decide(k=strlit "ev") then Some n else None
| _=>None end.
Definition scalar_store (e:exp 64):bool:=match e with Const _|Op _ _=>true|_=>false end.
Definition slot_write offsets a e:=
match frame_offset a with Some w=>existsb (fun i=>bool_decide(w=n2w i)) offsets && scalar_store e|None=>false end.
Fixpoint frame_writes (allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with
| Store a e=>slot_write offsets a e
| Seq a b|If _ a b=>frame_writes allow offsets a && frame_writes allow offsets b
| Dec _ _ _ b=>frame_writes allow offsets b
| Call(Some(None,None)) f _=>allow f
| Assign Global k _=>bool_decide(k<>strlit "ev")
| Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma writes_keep_pointer allow offsets p:frame_writes allow offsets p=true ->
globals_check (strlit "ev") allow p=true.
Proof.
induction p;cbn [frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try (apply IHp,Q).
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
Qed.

Lemma checked_slot_word {F} offsets a e (s:state 64 F) ev dst v:
slot_write offsets a e=true ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s a=Some(ValWord dst) ->eval s e=Some v ->
exists i w,List.In i offsets /\dst=(ev+n2w i)%w /\v=ValWord w.
Proof.
unfold slot_write;destruct(frame_offset a) as [off|] eqn:Addr;[|discriminate].
intros Q G A V;apply Bool.andb_true_iff in Q as [Offset Sc];apply existsb_exists in Offset as (i & In & Same).
apply bool_decide_spec in Same;subst off;exists i.
assert(Shape:a=gas_addr (strlit "ev") i).
{ unfold frame_offset in Addr.
repeat first [discriminate Addr|match type of Addr with context [if bool_decide ?P then _ else _] =>
destruct(bool_decide P) eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr] end|
match type of Addr with context [match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;reflexivity. }
rewrite Shape,(gas_address_eval _ _ _ _ G) in A;injection A as <-.
destruct e;cbn [scalar_store] in Sc;try discriminate Sc.
- cbn [eval] in V;injection V as <-;eauto.
- destruct(op_returns_word _ _ _ _ V) as (w & ->);eauto.
Qed.

Definition slot_calls allow offsets:=forall f (vs:list(panSem.v 64)) b ls rt,
allow f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->frame_writes allow offsets b=true.
Lemma reached_frame_slots {F} root (start:state 64 F) ev allow offsets:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->slot_calls allow offsets ->frame_writes allow offsets root=true ->
forall p s,reached root start p s ->
frame_writes allow offsets p=true /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as [P Ev]].
pose proof(path_code _ _ Code _ _ Path) as C.
destruct H;cbn [frame_writes] in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as [A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _ (writes_keep_pointer _ _ _ A) _ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as [[[dst|] [h|]]|];try discriminate P.
destruct H as (vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- destruct dst;discriminate P.
Qed.

Theorem frame_slots_separate {F} root (start:state 64 F) ev allow offsets addr:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->slot_calls allow offsets ->frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->table_writes_separate root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(reached_frame_slots _ _ _ _ _ C Ev G Calls Check _ _ R) as [Ok Es].
destruct(checked_slot_word _ _ _ _ _ _ _ Ok Es A V) as (i & w & H & -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(reached_frame_slots _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.

Definition release_names:=List.map strlit ["scratch_release";"frame_mem_release";"pc_add"].
Definition member_name (names:list mlstring) (key:mlstring):=existsb (fun x=>bool_decide(x=key)) names.
Definition slot_routine allow offsets key:=match FLOOKUP guest_table key with
|Some(_,(body,_))=>frame_writes allow offsets body |None=>false end.
Example release_checked:
forallb (slot_routine (member_name release_names) [0]) release_names=true /\
forallb (preserves_key (strlit "ev") 4) release_names=true /\
frame_writes (member_name release_names) [0] cleanup_release=true.
Proof. vm_compute;auto. Qed.
Lemma member_name_in names f:member_name names f=true ->List.In f names.
Proof. intro Q;apply existsb_exists in Q as (x & H & Eq);apply bool_decide_spec in Eq;subst;exact H. Qed.
Lemma slot_calls_checked names offsets:
forallb (slot_routine (member_name names) offsets) names=true ->
slot_calls (member_name names) offsets.
Proof.
intros Q f vs b ls rt H L;apply member_name_in in H;apply forallb_forall with (x:=f) in Q;[|exact H].
unfold slot_routine in Q;destruct(FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact Q|discriminate L].
Qed.
Lemma slot_globals_checked {F} names depth:
forallb (preserves_key (strlit "ev") depth) names=true ->@global_env(strlit "ev") F (member_name names).
Proof.
intros Q f H;apply member_name_in in H;apply forallb_forall with (x:=f) in Q;[|exact H].
exact(preserves_key_sound _ _ _ Q).
Qed.



Import Qz125 Qz90 Qz1 Qz2bb Qzdb Qzc Qz10.
Definition jump_slots:list N:=[0;64;184].
Definition jump_helpers:=List.map strlit ["charge_gas";"pc_add"].
Example jump_slot_certificate:
forallb (slot_routine (member_name jump_helpers) jump_slots) jump_helpers=true /\
forallb (preserves_key (strlit "ev") 4) jump_helpers=true /\
frame_writes (member_name jump_helpers) jump_slots (function_body guestFn_op_jumpdest)=true /\
forallb (preserves_key (strlit "cur_cont") 4) jump_helpers=true /\
globals_check (strlit "cur_cont") (member_name jump_helpers) (function_body guestFn_op_jumpdest)=true.
Proof. vm_compute;auto. Qed.

Theorem jump_dispatch_footprint {F} (s t:state 64 F) ev before rv k:
code s=guest_table ->has_word s (strlit "op") (n2w 91) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s (gas_load(strlit "ev")64)=Some(ValWord before) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work statement_steps dispatcher s=Some k ->
exists after,gas_cell t ev 64=panSem.Word after /\w2n after+1=w2n before /\k<=217 /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\
(forall addr,(forall i,List.In i jump_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
Proof.
intros C Op Ev Balance Run Work.
destruct(dispatched_jumpdest_debit _ _ _ _ _ _ C Op Ev Balance Run Work) as (after & New & Used & Cap).
destruct(dispatch_route_sound _ _ _ jumpdest_route s Op) as (_ & Path & _).
rewrite Path in Run;destruct(nullary_leaf_returns _ _ _ _ _ C jumpdest_lookup Run) as (out & z & Body & Mem & Gl).
set(en:=set_locals FEMPTY (dec_clock s)) in Body.
destruct jump_slot_certificate as (Calls & G & Check & Keys & Cont).
pose proof(@slot_globals_checked F _ _ G) as Env.
assert(Gc:@global_env (strlit "cur_cont") F (member_name jump_helpers)).
{ intros f H;apply member_name_in in H;apply forallb_forall with (x:=f) in Keys;[|exact H].
exact(preserves_key_sound _ _ _ Keys). }
exists after;split;[exact New|split;[exact Used|split;[lia|]]];rewrite Gl;split.
- rewrite(globals_check_sound _ _ Env _ (writes_keep_pointer _ _ _ Check) en z _ C Body);exact Ev.
- split;[exact(globals_check_sound _ _ Gc _ Cont en z _ C Body)|intros addr Sep;rewrite Mem].
assert(L:=frame_slots_separate (function_body guestFn_op_jumpdest) en ev _ _ addr C Ev Env (slot_calls_checked _ _ Calls) Check Sep).
exact(run_memory_cell (function_body guestFn_op_jumpdest) en addr C L (_,_) (reached_root _ _) eq_refl _ _ Body).
Qed.
End Qz2bf.
