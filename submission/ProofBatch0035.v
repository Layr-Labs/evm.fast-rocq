From Candidate Require Import ProofBatch0002 ProofBatch0003 ProofBatch0000 ProofBatch0004 ProofBatch0023 ProofBatch0025 ProofBatch0008 ProofBatch0027 ProofBatch0022 ProofBatch0021 ProofBatch0016 ProofBatch0011 ProofBatch0006 ProofBatch0028 ProofBatch0026 ProofBatch0001 ProofBatch0014 ProofBatch0024 ProofBatch0029 ProofBatch0007 ProofBatch0031 ProofBatch0034 ProofBatch0032 ProofBatch0030 ProofBatch0010 ProofBatch0012 ProofBatch0013 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz460.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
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
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Local Opaque guestAst guest_table evaluate.
Import Qz3e6 Qz3e7 Qz3e5 Qze1.
Definition child_capture_site(p:prog 64):=match p with DecCall k sh f args _=>is_mark k sh f args sk(strlit "scratch_mark")|_=>false end.




Section Observers.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observe arena_family)(functions guestAst)=true.


End Observers.


Import Qz3de Qzd4.
End Qz460.

Module Qz461.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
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
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Local Opaque guestAst guest_table evaluate.
Import Qz3e6 Qz3e7 Qz3e5 Qze1.
Import Qz460 Qz325 Qz323 Qz316 Qz314 Qz324 Qz40 Qzd4.
Definition launched_pair {F} (start limit:state 64 F) scratch frame:=
exists p launch args,reached Qz1e.entry_call start p launch /\calls_here p(strlit "start_child")args /\
clock limit<=clock launch /\has_word launch sk scratch /\has_word launch fk frame.
Lemma launch_capture {F} (start limit:state 64 F) scratch frame:
panSem.code start=guest_table ->launched_pair start limit scratch frame ->
exists old,capture_point start old /\clock limit<clock old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord scratch) /\
FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord frame).
Proof.
intros C (p & launch & args & Path & Here & Time & Sm & Fr);destruct(reached_start_phase start _ _ C Path) as (mode & Q & Ob).
assert(Legal:admissible mode(strlit "start_child")args=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as [-> ->];cbn [Qz3e6.checked] in Q.
- destruct o as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto. }
destruct(launch_arguments _ _ Legal) as (-> & _).
destruct Ob as (old & sp & fp & Cap & T & S & P & W & V);unfold has_word in Sm,Fr,W,V.
rewrite Sm in W;injection W as <-;rewrite Fr in V;injection V as <-;exists old;split;[exact Cap|split;[lia|auto]].
Qed.
End Qz461.

Module Qz462.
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
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Lemma decl_return_globals {F} key sh e q (s t:state 64 F) v :
evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof. intro E;destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & X & B & ->);exists x,u;auto. Qed.
Theorem finish_message_parent {F} (s t:state 64 F) child rec parent previous kind msg ret :
code s=guest_table ->FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child (Parent & Prev & Kind & Msg) NotCreate E.
destruct (decl_return_globals _ _ _ _ _ _ _ E) as (r & z & R & Body & M0);change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_return_globals _ _ _ _ _ _ _ Body) as (c & z' & C & Body' & M1);change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_globals _ _ _ _ _ _ _ E) as (val & z & V & T & Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct (decl_return_globals _ _ _ _ _ _ _ Body') as (refund & rz & ReadRefund & RefundBody & RM).
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_globals _ _ _ _ _ _ _ Body') as (val & z & _ & T & Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body';cbn [evaluate_body] in Body'.
assert (Skip:eval entry (Cmp Equal (Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite K;cbn [ValWord word_cmp];unfold bool_decide;destruct (decide _);congruence || reflexivity. }
rewrite Skip in Body';change (negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body';cbn iota in Body';rewrite (evaluate_eqn panLang.Skip) in Body'.
apply (set_frame_global _ _ _ entry _ _ _ P) in Body'.
set (pstate:=set_global (strlit "ev") (ValWord parent) entry) in *.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body';cbn [evaluate_body] in Body'.

lazymatch type of Body' with context [eval ?a ?e]=>destruct (eval a e) as [v|] eqn:Read in Body' end;[|discriminate Body'].
pose proof (record_value pstate rec 8 previous v Re Prev Read) as ->.
destruct (is_valid_value _ _ _ _) in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(finish_dispatch_globals st last _ Code Body') as (Gev & Gcur);
assert(G:globals t=globals last) by congruence;rewrite G,Gev,Gcur end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz462.

Module Qz463.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz17b Qz17a Qz16f.
Definition launched_record {F} (start s:state 64 F) rec:=
exists scratch frame,gas_cell s rec 48=panSem.Word scratch /\gas_cell s rec 56=panSem.Word frame /\launched_pair start s scratch frame.
Lemma move_launched_record {F} (start s t:state 64 F) rec:
launched_record start s rec ->clock t<=clock s ->
gas_cell t rec 48=gas_cell s rec 48 ->gas_cell t rec 56=gas_cell s rec 56 ->launched_record start t rec.
Proof.
intros (scratch & frame & A & B & p & launch & args & Site & Here & Time & Words) Before S M.
exists scratch,frame;split;[congruence|split;[congruence|exists p,launch,args;split;[exact Site|split;[exact Here|split;[lia|exact Words]]]]].
Qed.
End Qz463.

Module Qz464.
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
Definition kind_test:exp 64:=Cmp Equal (gas_load(strlit "cur_cont")16)(panLang.Const(n2w 0)).
Definition kind_testb (e:exp 64):=match e with
|Cmp Equal (panLang.Load One(Op Add [Var Global k;panLang.Const i]))(panLang.Const z)=>bool_decide(k=strlit "cur_cont" /\i=n2w 16 /\z=n2w 0)
|_=>false end.
Lemma kind_testb_sound e:kind_testb e=true ->e=kind_test.
Proof. unfold kind_testb;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H as (-> & -> & ->);reflexivity. Qed.
Definition is_finish f:=bool_decide(f=strlit "finish_child").
Definition guard_call mode f:=negb(is_finish f)||mode.
Fixpoint guard_check mode(p:prog 64):=match p with
|Dec k sh e q=>(negb(rec_decl k sh e)||mode) &&guard_check mode q
|Seq a b=>guard_check false a &&guard_check false b
|If e a b=>guard_check false a &&guard_check(kind_testb e)b
|While _ q=>guard_check false q
|DecCall _ _ f _ q=>guard_call mode f &&guard_check false q
|panLang.Call h f _=>guard_call mode f && match h with Some(_,Some(_,(_,q)))=>guard_check false q|_=>true end
|_=>true end.
Definition checked_kind_fn(d:funname*(list(varname*shape)*(prog 64*shape))):=guard_check(is_finish(fst d))(fst(snd(snd d))).
Example kind_guard_program:forallb checked_kind_fn(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma kind_table_member rows f ps b rt:
FLOOKUP(FUPDATE_LIST FEMPTY rows) f=Some(ps,(b,rt)) ->
forallb checked_kind_fn rows=true ->guard_check(is_finish f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _)) Check _ Found).
Qed.
Local Opaque guestAst.
Local Transparent guest_table.
Lemma kind_callee_checked {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz81.entry_call s f args b ls sh ->guard_check(is_finish f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(kind_table_member (functions guestAst) f ps q rt D kind_guard_program).
Qed.
Local Opaque guest_table.
End Qz464.

Module Qz465.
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
Import Qz464.
Definition child_mode {F} m (s:state 64 F):=m=true ->eval s kind_test=Some(ValWord(n2w 0)).
Lemma child_call_mode {F} mode f ls(s:state 64 F):guard_call mode f=true ->child_mode mode s ->child_mode(is_finish f)(set_locals ls(dec_clock s)).
Proof. unfold guard_call,child_mode;destruct(is_finish f),mode;cbn;congruence ||auto. Qed.
Lemma reached_child_mode {F} (start:state 64 F) p s:code start=guest_table ->reached Qz1e.entry_call start p s ->
exists mode,guard_check mode p=true /\child_mode mode s.
Proof.
intros C Site;induction Site.
- exists false;split;[reflexivity|discriminate].
- destruct IHSite as (m & Q & Ob);pose proof(path_code _ _ C _ _ Site) as Cs;destruct H;cbn [guard_check] in Q.
+ exists m;apply andb_true_iff in Q;split;[tauto|exact Ob].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ apply andb_true_iff in Q as (A & B);destruct(negb(bool_decide(w=n2w 0))) eqn:Z.
* exists false;split;[exact A|discriminate].
* exists(kind_testb g);split;[exact B|intro Yes;apply kind_testb_sound in Yes;subst g;apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;assumption].
+ exists(is_finish f);split;[exact(kind_callee_checked _ _ _ _ _ _ Cs H)|apply(child_call_mode m);[apply andb_true_iff in Q;tauto|exact Ob]].
+ exists(is_finish f);split;[exact(kind_callee_checked _ _ _ _ _ _ Cs H)|apply(child_call_mode m);[apply andb_true_iff in Q;tauto|exact Ob]].
+ exists false;split;[exact Q|discriminate].
+ exists false;split;[reflexivity || exact Q|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
Qed.
Theorem reached_finish_kind_test {F}(start s:state 64 F):code start=guest_table ->reached Qz1e.entry_call start finish_body s ->
eval s kind_test=Some(ValWord(n2w 0)).
Proof.
intros C R;destruct(reached_child_mode _ _ _ C R) as ([|] & Q & Obs);[exact(Obs eq_refl)|discriminate Q].
Qed.
Theorem reached_finish_kind {F}(start s:state 64 F) rec:code start=guest_table ->reached Qz1e.entry_call start finish_body s ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
exists kind,gas_cell s rec 16=panSem.Word kind /\kind<>n2w 0.
Proof.
intros C At Cur;pose proof(reached_finish_kind_test _ _ C At) as G.
unfold kind_test in G;cbn [eval] in G.
destruct(eval s (gas_load(strlit "cur_cont")16)) as [[[kind]| | ]|] eqn:L;try discriminate G.
exists kind;split;[exact(read_cell_word _ _ _ _ (gas_address_eval s _ rec 16 Cur) L)|intros ->;discriminate G].
Qed.
End Qz465.

Module Qz466.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Inductive launch_chain {F} (start s:state 64 F) (root:word 64):word 64->list(word 64)->Prop:=
|launch_root:gas_cell s root 16=panSem.Word(n2w 0) ->launch_chain start s root root []
|launch_child rec prev kind tail:gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->launched_record start s rec ->launch_chain start s root prev tail ->launch_chain start s root rec (rec::tail).




Definition launch_cells root (stack:list(word 64))(P:word 64->Prop):=P(root+n2w 16)%w /\forall rec,List.In rec stack ->
forall off,List.In off [8;16;48;56] ->P(rec+n2w off)%w.
Lemma transport_launch_chain {F}(start s t:state 64 F) root rec stack:
launch_chain start s root rec stack ->clock t<=clock s ->
launch_cells root stack (fun a=>memory t a=memory s a) ->launch_chain start t root rec stack.
Proof.
intros Chain Time;induction Chain;intros (Root & Cells).
- constructor;unfold gas_cell in *;congruence.
- assert(Keep:forall i,List.In i [8;16;48;56] ->gas_cell t rec i=gas_cell s rec i) by(exact(Cells rec (or_introl eq_refl))).
eapply(launch_child _ _ _ rec prev kind);[rewrite Keep by(cbn;auto);assumption|rewrite Keep by(cbn;auto);assumption|assumption| |].
+ apply(move_launched_record _ s _ _ H2 Time);apply Keep;cbn;auto.
+ apply IHChain;split;[exact Root|intros r In;exact(Cells r (or_intror In))].
Qed.
End Qz466.

Module Qz467.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz4d Qzf0 Qzde.
Fixpoint no_body_return (p:prog 64):bool:=match p with
|Seq a b|If _ a b=>no_body_return a &&no_body_return b
|Dec _ _ _ b=>no_body_return b
|panLang.Call(Some(None,Some(_,(_,h)))) _ _=>no_body_return h
|_=>falls_through p end.
Lemma no_body_return_sound {F} p:no_body_return p=true ->forall(s t:state 64 F) v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [no_body_return];try solve[intros H st fin rv R;exact(falls_through_sound _ H _ _ _ R)].
- intros H st fin rv R;destruct(returned_decl _ _ _ _ _ _ _ R) as (x & u & _ & B & _);exact(IH p H _ _ _ B).
- intros H st fin rv R;apply Bool.andb_true_iff in H as (A & B);rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(p1,st)) as [[o|] u] eqn:L;[injection R as -> _;exact(IH p1 A _ _ _ L)|exact(IH p2 B _ _ _ R)].
- intros H st fin rv R;apply Bool.andb_true_iff in H as (A & B);rewrite evaluate_eqn in R;cbn [evaluate_body] in R.
destruct(eval st e) as [[[w]| | ]|];try discriminate R;destruct(negb _);[exact(IH p1 A _ _ _ R)|exact(IH p2 B _ _ _ R)].
- destruct o as [[[dst|][[tag [key h]]|]]|];try solve[intros H st fin rv R;exact(falls_through_sound _ H _ _ _ R)].
intros H st fin rv R;rewrite evaluate_eqn in R;cbn [evaluate_body] in R.
destruct(extra.OPT_MMAP _ _) in R;[|discriminate R];destruct(lookup_code _ _ _) as [[pc [ls rt]]|] in R;[|discriminate R].
destruct(clock st=?0) in R;[discriminate R|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_)) as [[o|] z] in R;[destruct o|];try discriminate R;try solve[destruct(negb _) in R;discriminate R].
destruct(bool_decide _) in R;[|discriminate R];destruct(FLOOKUP _ _) in R;[|discriminate R];destruct(_ && _)%bool in R;[|discriminate R];exact(IH h H _ _ _ R).
Qed.
Definition creation_finish_prefix:=match drop_declarations 11 (function_body guestFn_finish_child) with Seq q _=>q|_=>panLang.Skip end.
Example creation_prefix_returns: no_body_return creation_finish_prefix=true.
Proof. vm_compute;reflexivity. Qed.
End Qz467.

Module Qz468.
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
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dd Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Theorem finish_saved_parent {F} (s t:state 64 F) child rec parent previous kind msg ret :
code s=guest_table ->FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> (forall en:state 64 F,memory en=memory s ->has_word en(strlit "rec")rec ->has_word en(strlit "kind")kind ->
table_writes_separate creation_finish_prefix en (rec+n2w 8)%w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child (Parent & Prev & Kind & Msg) ParentSlot E.
destruct (decl_return_globals _ _ _ _ _ _ _ E) as (r & z & R & Body & M0);change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_return_globals _ _ _ _ _ _ _ Body) as (c & z' & C & Body' & M1);change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_globals _ _ _ _ _ _ _ E) as (val & z & V & T & Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct (decl_return_globals _ _ _ _ _ _ _ Body') as (refund & rz & ReadRefund & RefundBody & RM).
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_globals _ _ _ _ _ _ _ Body') as (val & z & _ & T & Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with creation_finish_prefix in Body';
destruct(seq_return_after creation_finish_prefix rest entry _ _ (no_body_return_sound _ creation_prefix_returns) Body') as (mid & Pre & After) end.
clear Body';rename After into Body'.
assert(Rm:has_word mid(strlit "rec") rec) by(unfold has_word;rewrite(frame_slot_sound (strlit "rec") creation_finish_prefix eq_refl _ _ _ Pre I);exact Re).
assert(Pm:has_word mid(strlit "parent") parent) by(unfold has_word;rewrite(frame_slot_sound (strlit "parent") creation_finish_prefix eq_refl _ _ _ Pre I);exact P).
assert(Mid:gas_cell mid rec 8=panSem.Word previous).
{ unfold gas_cell;rewrite(run_memory_cell creation_finish_prefix entry (rec+n2w 8)%w Code (ParentSlot entry eq_refl Re K) (creation_finish_prefix,entry) (reached_root _ _) eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre) as Cm;change(code mid=code s) in Cm.
apply(set_frame_global _ _ _ mid _ _ _ Pm) in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid) in *.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body';cbn [evaluate_body] in Body'.

lazymatch type of Body' with context [eval ?a ?e]=>destruct (eval a e) as [v|] eqn:Read in Body' end;[|discriminate Body'].
pose proof (record_value pstate rec 8 previous v Rm Mid Read) as ->.
destruct (is_valid_value _ _ _ _) in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(finish_dispatch_globals st last _ (eq_trans Cm Code) Body') as (Gev & Gcur);
assert(G:globals t=globals last) by congruence;rewrite G,Gev,Gcur end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz468.

Module Qz469.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Definition live_launch_chain {F}(start s:state 64 F):=exists root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\launch_chain start s root rec stack.
End Qz469.

Module Qz46a.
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
Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Definition finish_callers:=map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"main";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"].
Definition cannot_call_finish f:=negb(existsb(fun k=>bool_decide(f=k))finish_callers).
Example finish_callers_closed:forallb(excluded_entry finish_header cannot_call_finish)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example step_excludes_finish:excludes_site finish_header cannot_call_finish frame_step_select=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_step_no_finish {F}(s t:state 64 F):code s=guest_table ->~reached frame_step_select s finish_body t.
Proof. intros C R;discriminate(excluded_reach finish_header cannot_call_finish finish_callers_closed frame_step_select s finish_body t C step_excludes_finish R). Qed.
End Qz46a.

Module Qz46b.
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
Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Import Qz10 Qz1b2 Qz46a Qz54 Qz1a9 Qzc Qz2ea Qz55.
Definition finish_condition:=match frame_finish_select with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Definition finish_when_done:=match frame_finish_select with If _ p _=>p|_=>panLang.Skip end.
Lemma disabled_finish {F}(s u:state 64 F):has_word s(strlit "done")(n2w 0) ->~reached frame_finish_select s finish_body u.
Proof.
intros D R;change(reached(If finish_condition finish_when_done panLang.Skip)s finish_body u) in R.
destruct(reach_first _ _ _ _ R) as [(Bad & _)|(q & t & Edge & More)];[discriminate Bad|];inversion Edge;subst.
assert(Off:eval t finish_condition=Some(ValWord(n2w 0))) by(cbn [finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite D;reflexivity).
match goal with H:eval t finish_condition=Some(ValWord ?w) |- _=>rewrite Off in H;injection H as <- end.
change(reached panLang.Skip t finish_body u) in More;destruct(reach_first _ _ _ _ More) as [(Bad & _)|(a & v & Step & _)];[discriminate Bad|inversion Step].
Qed.
Lemma selection_before_finish {F}(s mid u:state 64 F):code s=guest_table ->evaluate(frame_step_select,before_selection s)=(None,mid) ->
reached frame_finish_select mid finish_body u ->state_frame mid=state_frame s.
Proof.
intros C Select At;destruct(source_work_total statement_steps frame_step_select (before_selection s)) as (j & J).
destruct(frame_step_selection _ _ _ Select J) as [(_ & Same & _)|(pc & z & n & _ & Call & N & -> & _)].
- exact Same.
- exfalso;eapply disabled_finish;[|exact At].
assert(D:has_word z(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection s)pc) z n C Call N);unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold leave_local,has_word;cbn [set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End Qz46b.

Module Qz46c.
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
Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Import Qz10 Qz1b2 Qz46a Qz54 Qz1a9 Qzc Qz2ea Qz55.
Import Qz46b.
Import Qz1bc Qz464.
Definition excludes_finish:=excludes_site finish_header cannot_call_finish.
Lemma excluded_finish_reach {F} p (s t:state 64 F):code s=guest_table ->excludes_finish p=true ->~reached p s finish_body t.
Proof. intros C Q R;discriminate(excluded_reach _ _ finish_callers_closed p s finish_body t C Q R). Qed.
Definition finish_after_header:=match finish_body with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example finish_suffix_excludes:excludes_finish finish_after_header=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_no_reentry {F}(s t:state 64 F):code s=guest_table ->reached finish_body s finish_body t ->t=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R) as [(_ & ->)|(q & u & E & Tail)];[reflexivity|].
change(child_run(Dec(strlit "rec")One(Var Global(strlit "cur_cont"))finish_after_header)s q u) in E;inversion E;subst;exfalso;lazymatch type of Tail with reached _ ?st _ _=>exact(excluded_finish_reach finish_after_header st t C finish_suffix_excludes Tail) end.
Qed.
Definition child_catch:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]:prog 64.
Definition child_invoke:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err2",child_catch))))(strlit "finish_child")[].
Definition child_arm:=Dec(strlit "err2")One(panLang.Const(n2w 0))child_invoke.
Definition choose_child:=If kind_test root_finish child_arm.
Example choose_child_shape:finish_when_done=Seq panLang.Skip(Seq(panLang.Call(Some(None,None))(strlit "frame_epilogue")[])choose_child).
Proof. reflexivity. Qed.
Lemma invoke_child_data {F}(s t:state 64 F):code s=guest_table ->reached child_invoke s finish_body t ->memory_globals t=memory_globals s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R) as [(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold child_invoke in Edge;inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as (vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C finish_decl L) as -> end.
lazymatch type of Tail with reached finish_body ?entry _ _=>pose proof(finish_no_reentry entry t C Tail) as -> end;reflexivity.
- exfalso;lazymatch type of Tail with reached _ ?st _ _=>refine(excluded_finish_reach child_catch st t _ eq_refl Tail) end.
lazymatch goal with H:evaluate(_,_)=(Some(Exception _ _),?st) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H) C) end.
Qed.
Lemma choose_child_data {F}(s t:state 64 F):code s=guest_table ->reached choose_child s finish_body t ->memory_globals t=memory_globals s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R) as [(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|];unfold choose_child in Edge;inversion Edge;subst.
match goal with H:eval _ kind_test=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0))) in Tail end.
- exfalso;exact(excluded_finish_reach root_finish _ _ C eq_refl Tail).
- destruct(reach_first _ _ _ _ Tail) as [(Bad & _)|(q & v & E & More)];[discriminate Bad|];unfold child_arm in E;inversion E;subst.
lazymatch type of More with reached child_invoke ?st _ _=>exact(invoke_child_data st t C More) end.
Qed.
End Qz46c.

Module Qz46d.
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
Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Import Qz10 Qz1b2 Qz46a Qz54 Qz1a9 Qzc Qz2ea Qz55.
Import Qz46b.
Import Qz17a Qz16f Qz46c Qz466 Qz31b Qz3e4 Qz17c Qz1bc Qz8f.
Definition epilogue_call:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].




Lemma cleanup_reaches_epilogue {F}(s u:state 64 F):code s=guest_table ->reached frame_finish_select s finish_body u ->
exists t,evaluate(epilogue_call,s)=(None,t) /\reached choose_child t finish_body u.
Proof.
intros C R;change(reached(If finish_condition finish_when_done panLang.Skip)s finish_body u) in R.
destruct(reach_first _ _ _ _ R) as [(Bad & _)|(q & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with H:eval _ finish_condition=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0))) in Tail end.
2:exfalso;exact(excluded_finish_reach panLang.Skip _ _ C eq_refl Tail).
rewrite choose_child_shape in Tail.
destruct(reach_first _ _ _ _ Tail) as [(Bad & _)|(q & mid & E & More)];[discriminate Bad|];inversion E;subst.
- exfalso;exact(excluded_finish_reach panLang.Skip _ _ C eq_refl More).
- match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
destruct(reach_first _ _ _ _ More) as [(Bad & _)|(b & v & E2 & Rest)];[discriminate Bad|];inversion E2;subst.
+ exfalso;exact(excluded_finish_reach epilogue_call _ _ C eq_refl Rest).
+ eexists;split;eassumption.
Qed.
End Qz46d.

Module Qz46e.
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
Import Qz323 Qz35 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.
Import Qz318.
Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Import Qz10 Qz1b2 Qz46a Qz54 Qz1a9 Qzc Qz2ea Qz55.
Import Qz46b.
Import Qz17a Qz16f Qz46c Qz466 Qz31b Qz3e4 Qz17c Qz1bc Qz8f.
Import Qz464 Qz1c Qz64 Qz150 Qz46d Qz40 Qz2e4.
Lemma root_finish_clears_go {F}(s t:state 64 F):evaluate(root_finish,s)=(None,t) ->has_word t(strlit "go")(n2w 0).
Proof.
intros E;destruct(seq_done _ _ _ _ E) as(x & _ & More);destruct(seq_done _ _ _ _ More) as(y & _ & Assign).
destruct(assignment_state _ _ _ _ Assign) as(v & [= <-] & ->);apply bind_same.
Qed.
Lemma continuing_choose_child {F}(s t:state 64 F):evaluate(choose_child,s)=(None,t) ->
~has_word t(strlit "go")(n2w 0) ->
exists u,evaluate(child_invoke,set_var(strlit "err2")(ValWord(n2w 0))s)=(None,u) /\t=leave_local s u(strlit "err2").
Proof.
intros E Again;unfold choose_child in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s kind_test) as [[[w]| | ]|] in E;try discriminate E;destruct(negb _) in E;[exfalso;apply Again;exact(root_finish_clears_go _ _ E)|].
destruct(normal_decl _ _ _ _ _ _ E) as(x & u & [= <-] & Call & End);exists u;auto.
Qed.
Theorem continuing_cleanup {F}(s t:state 64 F):has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
~has_word t(strlit "go")(n2w 0) ->
exists mid u,evaluate(epilogue_call,s)=(None,mid) /\evaluate(child_invoke,set_var(strlit "err2")(ValWord(n2w 0))mid)=(None,u) /\t=leave_local mid u(strlit "err2").
Proof.
intros Done E Again;change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(On:eval s finish_condition=Some(ValWord(n2w 1))) by(cbn [finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E;rewrite choose_child_shape in E.
destruct(seq_done _ _ _ _ E) as(z & Skip & Work);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Work) as(mid & Epi & B);destruct(continuing_choose_child _ _ B Again) as(u & Call & Eq);exists mid,u;auto.
Qed.
End Qz46e.

Module Qz46f.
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
Import Qz1af Qz54 Qz64.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Definition leave_dispatch {F}(s u:state 64 F) pc:=leave_local s
(leave_local (before_selection s)(leave_local (set_var(strlit "pc")pc(before_selection s))u(strlit "err"))(strlit "pc"))(strlit "done").
Theorem normal_iteration_output {F}(s t:state 64 F):code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->
((exists mid fin,evaluate(frame_step_select,before_selection s)=(None,mid) /\has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\
evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,eval s (gas_load(strlit "ev")0)=Some pc /\evaluate(frame_dispatch_call,frame_call_state(before_selection s)pc)=(None,u) /\
t=leave_dispatch s u pc)).
Proof.
intros C E;destruct(source_work_total statement_steps frame_iteration s) as (k & W).
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin;auto 8.
- right;destruct (frame_fetch_byte _ _ Call) as (byte & Byte).
assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context [match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct (finish_skipped last fin h Dl Finish H) as (-> & ->).
exists pc,u;split;[exact Pc|split;[exact Call|reflexivity]].
Qed.
End Qz46f.

Module Qz470.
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
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz46f Qz81 Qze3 Qz64 Qz150.
Lemma step_branch_path {F} root (start s t:state 64 F) g q:
reached root start(If g mark_frame_done q)s ->evaluate(If g mark_frame_done q,s)=(None,t) ->
t=set_var(strlit "done")(ValWord(n2w 1))s \/reached root start q s /\evaluate(q,s)=(None,t).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s g) as [[[w]| | ]|] eqn:G;try discriminate Run.
pose proof(branch_run (F:=F) g mark_frame_done q s w G) as B;destruct(negb _) in B,Run.
- destruct(assignment_state _ _ _ _ Run) as (x & [= <-] & ->);left;reflexivity.
- right;split;[eapply reached_child;eassumption|exact Run].
Qed.
Lemma step_decl_path {F} root (start s t:state 64 F) k sh e q:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(None,t) ->
exists x u,eval s e=Some x /\reached root start q(set_var k x s) /\evaluate(q,set_var k x s)=(None,u) /\t=leave_local s u k.
Proof.
intros At E;pose proof E as R;destruct(normal_decl _ _ _ _ _ _ E) as (x & u & X & Body & ->).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite X in R;destruct(bool_decide _) eqn:Sh in R;[apply bool_decide_spec in Sh|discriminate R].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem selector_launch_path {F} root (start s t:state 64 F):
reached root start frame_step_select s ->evaluate(frame_step_select,s)=(None,t) ->
(has_word t(strlit "done")(n2w 1) /\state_frame t=state_frame s) \/
exists pc u,eval s(gas_load(strlit "ev")0)=Some pc /\reached root start frame_dispatch_call(frame_call_state s pc) /\
evaluate(frame_dispatch_call,frame_call_state s pc)=(None,u) /\t=leave_local s (leave_local (set_var(strlit "pc")pc s)u(strlit "err"))(strlit "pc").
Proof.
intros At Run;destruct(step_branch_path _ _ _ _ _ _ At Run) as [->|(A & T)];[left;split;[apply bind_same|reflexivity]|].
destruct(step_branch_path _ _ _ _ _ _ A T) as [->|(B & V)];[left;split;[apply bind_same|reflexivity]|].
destruct(step_decl_path _ _ _ _ _ _ _ _ B V) as(pc & z & Pc & D & Q & ->).
destruct(step_branch_path _ _ _ _ _ _ D Q) as [->|(H & Next)].
{ left;split;[|reflexivity];unfold has_word,leave_local;cbn [set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(step_decl_path _ _ _ _ _ _ _ _ H Next) as(x & u & [= <-] & Reach & Call & ->).
right;exists pc,u;auto.
Qed.
End Qz470.

Module Qz471.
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
Import Qz323 Qz35 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.
Import Qz318.
Import Qz1af Qz326 Qz1b3 Qz1b0 Qz1bd Qz1b4 Qz469 Qz44a Qze3.
Import Qz10 Qz1b2 Qz46a Qz54 Qz1a9 Qzc Qz2ea Qz55.
Import Qz46b.
Import Qz17a Qz16f Qz46c Qz466 Qz31b Qz3e4 Qz17c Qz1bc Qz8f.
Import Qz464 Qz1c Qz64 Qz150 Qz46d Qz40 Qz2e4.
Import Qz46e Qz470.
Lemma normal_branch_reach {F} root (start s t:state 64 F) g p q:reached root start(If g p q)s ->evaluate(If g p q,s)=(None,t) ->
(reached root start p s /\evaluate(p,s)=(None,t)) \/(reached root start q s /\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| | ]|] eqn:G;try discriminate E.
pose proof(branch_run g p q s w G) as Step;destruct(negb _) in Step,E;[left|right];split;try exact E;eapply reached_child;eassumption.
Qed.
Theorem reached_continuing_cleanup {F} root (start s t:state 64 F):reached root start frame_finish_select s ->
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->~has_word t(strlit "go")(n2w 0) ->
exists mid u,let call:=set_var(strlit "err2")(ValWord(n2w 0))mid in evaluate(epilogue_call,s)=(None,mid) /\
reached root start child_invoke call /\evaluate(child_invoke,call)=(None,u) /\t=leave_local mid u(strlit "err2").
Proof.
intros At Done E Again.
assert(On:eval s finish_condition=Some(ValWord(n2w 1))) by(cbn [finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
pose proof(branch_run finish_condition finish_when_done panLang.Skip s _ On) as Arm.
change(child_run frame_finish_select s finish_when_done s) in Arm.
assert(W:reached root start finish_when_done s) by(eapply reached_child;eassumption).
change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite On in E;change(evaluate(finish_when_done,s)=(None,t)) in E.
rewrite choose_child_shape in W,E;destruct(seq_done _ _ _ _ E) as (z & Skip & Work);pose proof Skip as S;rewrite evaluate_eqn in S;injection S as <-.
assert(N:reached root start(Seq epilogue_call choose_child)s) by(eapply reached_child;[exact W|eapply seq_right_run;exact Skip]).
destruct(seq_done _ _ _ _ Work) as(mid & Epi & Do).
assert(K:reached root start choose_child mid) by(eapply reached_child;[exact N|eapply seq_right_run;exact Epi]).
destruct(normal_branch_reach _ _ _ _ _ _ _ K Do) as [(_ & R)|(Visit & Body)];[exfalso;apply Again;exact(root_finish_clears_go _ _ R)|].
destruct(step_decl_path _ _ _ _ _ _ _ _ Visit Body) as(x & u & [= <-] & Hit & Invoke & End).
exists mid,u;auto.
Qed.
End Qz471.

Module Qz472.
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
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz46f Qz81 Qze3 Qz64 Qz150.
Import Qz470.
Theorem iteration_launch_results {F} root (start s t:state 64 F):
code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
(exists mid fin,reached root start frame_finish_select mid /\evaluate(frame_step_select,before_selection s)=(None,mid) /\
has_word mid(strlit "done")(n2w 1) /\state_frame mid=state_frame s /\evaluate(frame_finish_select,mid)=(None,fin) /\t=leave_local s fin(strlit "done")) \/
(exists pc u,let call:=frame_call_state(before_selection s)pc in reached root start frame_dispatch_call call /\
evaluate(frame_dispatch_call,call)=(None,u) /\t=leave_dispatch s u pc).
Proof.
intros C At E;destruct(step_decl_path _ _ _ _ _ _ _ _ At E) as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B) as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s)) by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left) as [(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(source_work_total statement_steps frame_dispatch_call(frame_call_state(before_selection s)pc)) as(n & N).
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection s)pc) u n C Call N);
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st) in * end.
assert(Dl:has_word last(strlit "done")(n2w 0)).
{ unfold last,leave_local,has_word;cbn [set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(source_work_total statement_steps frame_finish_select last) as(j & J);destruct(finish_skipped _ _ _ Dl Right J) as (-> & _).
exists pc,u;auto.
Qed.
End Qz472.

Module Qz473.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9 Qz55 Qz54 Qz40.

Definition finish_or_error(r:option(result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
End Qz473.

Module Qz474.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9 Qz55 Qz54 Qz40.

Import Qz473.
Import Qz1b3 Qz2c Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Definition activation_opcode (op:N):=existsb (N.eqb op)[240;241;242;244;245;250].
Definition throws_directly(p:prog 64):=match p with Raise _ _=>true|_=>false end.
Definition launch_route_ok n:=let op:=N.of_nat n in match dispatch_route(n2w op)dispatcher with
|Some(_,Some p)=>activation_opcode op || (keeps_key(strlit "cur_cont")leaves_active p &&checked_writes p)
|_=>false end.
Example reflected_launch_routes:forallb launch_route_ok opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma dispatch_launch_leaf {F}(s:state 64 F) op:op<256 ->has_word s(strlit "op")(n2w op) ->
exists n p,dispatch_route(n2w op)dispatcher=Some(n,Some p) /\evaluate(dispatcher,s)=evaluate(p,s) /\
(activation_opcode op=true \/keeps_key(strlit "cur_cont")leaves_active p=true /\checked_writes p=true).
Proof.
intros Bound Local;assert(In:List.In(N.to_nat op)opcode_bytes) by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _)) reflected_launch_routes _ In) as Q;unfold launch_route_ok in Q;rewrite N2Nat.id in Q.
destruct(dispatch_route(n2w op)dispatcher) as [[n [p|]]|] eqn:Route;try discriminate Q.
destruct(dispatch_route_sound _ _ _ Route s Local) as (_ & Eq & _).
exists n,p;split;[reflexivity|split;[exact Eq|]];apply orb_true_iff in Q;destruct Q as [A|B];[left;exact A|right;apply andb_true_iff;exact B].
Qed.


Definition ordinary_launch_footprint {F}(start s:state 64 F) p:=forall root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
launch_chain start s root rec stack ->launch_cells root stack(table_writes_separate p s).
End Qz474.

Module Qz475.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.


Example dispatch_declaration:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz475.

Module Qz476.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz2c Qz81 Qz1.
Open Scope N_scope.
Theorem reached_dispatch_route {F} op p n leaf root (start s:state 64 F):
dispatch_route op p=Some(n,Some leaf) ->has_word s(strlit "op")op ->
reached root start p s ->reached root start leaf s.
Proof.
revert n;induction p;intros n R Word At;cbn [dispatch_route] in R;try discriminate R.
- destruct(call_return p1 p2);[injection R as _ <-;exact At|].
destruct(dispatch_route op p1) as [[k [q|]]|] eqn:A;try discriminate R.
+ injection R as _ <-;eapply IHp1;[reflexivity|exact Word|eapply reached_child;[exact At|constructor]].
+ destruct(dispatch_route op p2) as [[j [q|]]|] eqn:B;try discriminate R.
injection R as _ <-;eapply IHp2;[reflexivity|exact Word|].
eapply reached_child;[exact At|apply seq_right_run;exact(proj1(dispatch_route_sound _ _ _ A s Word))].
- destruct(dispatch_guard op e) as [b|] eqn:G;[|discriminate R].
pose proof(dispatch_guard_sound _ _ _ _ Word G) as V.
pose proof(branch_run e p1 p2 s _ V) as Branch.
destruct b;cbn in Branch;match type of R with context [dispatch_route op ?body] =>
destruct(dispatch_route op body) as [[j [q|]]|] eqn:A;try discriminate R;
injection R as _ <-;first [eapply IHp1;[reflexivity|exact Word|]|eapply IHp2;[reflexivity|exact Word|]];
eapply reached_child;[exact At|exact Branch] end.
- injection R as _ <-;exact At.
- injection R as _ <-;exact At.
Qed.
End Qz476.

Module Qz477.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Definition launch_flow r:=match r with None=>True|_=>finish_or_error r end.
End Qz477.

Module Qz478.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Definition invocation_launch {F}(start:state 64 F) site f args:=forall s p ls rt r t,
reached Qz1e.entry_call start site s ->live_launch_chain start s ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
finish_or_error r ->live_launch_chain start t.


Definition local_destination(dst:option(varkind*varname)):=match dst with Some(Global,_)=>false|_=>true end.
End Qz478.

Module Qz479.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz81 Qz55 Qz473 Qz477 Qz478.
Open Scope N_scope.
Local Opaque evaluate.
Section preservation.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable invariant:state 64 F->Prop.
Hypothesis same:forall s t,memory_globals t=memory_globals s ->invariant s ->invariant t.
Definition preserves_phrase (p:prog 64):=forall s r t,reached root start p s ->
invariant s ->evaluate(p,s)=(r,t) ->launch_flow r ->invariant t.
Lemma preserves_seq a b:preserves_phrase a ->preserves_phrase b ->preserves_phrase (Seq a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Left:reached root start a s) by(eapply reached_child;[exact At|constructor]).
destruct(evaluate(a,s)) as [[x|] u] eqn:L in E.
- injection E as <- <-;exact(A _ _ _ Left Live L Flow).
- exact(B _ _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ L)) (A _ _ _ Left Live L I) E Flow).
Qed.
Lemma preserves_if e a b:preserves_phrase a ->preserves_phrase b ->preserves_phrase (If e a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| | ]|] eqn:V in E;try solve[injection E as <- <-;contradiction].
pose proof(branch_run e a b s w V) as Path;destruct(negb _) in E,Path;
first[exact(A _ _ _ (reached_child _ _ _ _ _ _ At Path) Live E Flow)|exact(B _ _ _ (reached_child _ _ _ _ _ _ At Path) Live E Flow)].
Qed.
Lemma preserves_decl x sh e p:preserves_phrase p ->preserves_phrase (Dec x sh e p).
Proof.
intros P s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:V in E;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Shape in E;[apply bool_decide_spec in Shape|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st) in E end;destruct(evaluate(p,en)) as [o u] eqn:Run in E;injection E as <- <-.
assert(Child:reached root start p en) by(eapply reached_child;[exact At|eapply dec_run;eassumption]).
pose proof(P _ _ _ Child (same s en eq_refl Live) Run Flow) as L.
match goal with |-invariant ?z=>exact(same u z eq_refl L) end.
Qed.
Definition preserves_invocation site f args:=forall s p ls rt r t,
reached root start site s ->invariant s ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
finish_or_error r ->invariant t.
Lemma preserves_bound_call x sh f args p:
preserves_invocation (DecCall x sh f args p) f args ->preserves_phrase p ->preserves_phrase (DecCall x sh f args p).
Proof.
intros Fn Tail s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction];apply andb_true_iff in Sh as (S & T);apply bool_decide_spec in S,T.
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st) in E end;destruct(evaluate(p,en)) as [o z] eqn:P in E;injection E as <- <-.
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before.
assert(AtP:reached root start p en) by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(Tail _ _ _ AtP (same u en eq_refl Before) P Flow) as Last.
match goal with |-invariant ?res=>exact(same z res eq_refl Last) end.
- injection E as <- <-;match goal with |-invariant ?z=>exact(same u z eq_refl (Fn _ _ _ _ _ _ At Live Enter B Flow)) end.
Qed.
Lemma preserves_plain_call dst f args:local_destination dst=true ->
preserves_invocation (panLang.Call(Some(dst,None))f args)f args ->preserves_phrase (panLang.Call(Some(dst,None))f args).
Proof.
intros Local Fn s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before.
destruct dst as [[[|] key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;
match goal with |-invariant ?z=>exact(same u z eq_refl Before) end.
- injection E as <- <-;match goal with |-invariant ?z=>exact(same u z eq_refl (Fn _ _ _ _ _ _ At Live Enter B Flow)) end.
Qed.

End preservation.
End Qz479.

Module Qz47a.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz18e.
Theorem charge_placed_chain {F} (s t:state 64 F) ev rec tail amount ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n amount=chain_weight s ((ev,rec)::tail).
Proof.
intros M (Ev & Cur & Ch) Place Amt Run;destruct(placed_basic _ _ _ Place) as (Room & Sep).
destruct(charge_gas_frame s t ev ret Ev Run) as (G & Writes).
assert(Outside:forall a,outside_live_frame ev a ->memory t a=memory s a).
{ intros a H;apply Writes;apply(separated_live_slot ev a _ H Room);lia. }
assert(Eff:inside_frame_effect s t ev) by(split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|exact Outside]]).
destruct(active_chain_effect s t ev rec tail Ch Sep Eff) as (Next & Same).
destruct(gas_cell s ev 64) as [before] eqn:R.
assert(Dom:memaddrs s(ev+n2w 64)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(charge_gas_debit s t ev before amount ret Ev Amt (frame_slot_read _ ev 64 before Ev Dom R) Run) as (after & New & Debit).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact Next]]|].
change(frame_weight t (ev,rec)+chain_weight t tail+w2n amount=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Same;unfold frame_weight,runnable_bit,cell_nat;cbn [fst snd];unfold gas_cell in *.
rewrite(Outside _ (proj1 Sep 32 ltac:(cbv [record_offsets List.In];tauto))),New,R.
assert(Keep:forall i,i<280 ->i<>64 ->i<>184 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i Bound N64 N184;apply Writes;intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite(Keep 104 ltac:(lia) ltac:(lia) ltac:(lia)),(Keep 192 ltac:(lia) ltac:(lia) ltac:(lia));lia.
Qed.
Import Qz55 Qz56.
Lemma store_no_exception {F} a e (s t:state 64 F) tag err:
evaluate(Store a e,s)<>(Some(Exception tag err),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x
| |-context[if ?b then _ else _]=>destruct b end;discriminate.
Qed.
Lemma charge_exception_unchanged {F} (s t:state 64 F) tag err:
code s=guest_table -> evaluate(function_body guestFn_charge_gas,s)=(Some(Exception tag err),t) ->
memory_globals t=memory_globals s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [function_body guestFn_charge_gas body evaluate_body] in E.
destruct(eval s _) as [v|] eqn:V in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st) in E;destruct(evaluate(p,entry)) as [o u] eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry)) as [[res|] v1] eqn:Guard in Run;
[injection Run as -> <-;exact(read_only_sound _ no_reads_sound guard eq_refl entry v1 _ C Guard)|] end.
exfalso;do 2 (rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>let v2:=fresh "next" in destruct(evaluate(Store a e,st)) as [[res|] v2] eqn:Put in Run;
[injection Run as -> <-;exact(store_no_exception a e st _ _ _ Put)|clear Put] end).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
Qed.
End Qz47a.

Module Qz47b.
Import asm.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz4a.
Import Qz18e.
Import Qz47a Qz50 Qz51 Qz55 Qzde Qzd1 Qz2c2.
Lemma mapped_scalar_store {F} a e (s:state 64 F) p w:
eval s a=Some(ValWord p) ->eval s e=Some(ValWord w) ->memaddrs s p ->exists t,evaluate(Store a e,s)=(None,t).
Proof.
intros Addr V D;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Addr,V;cbn [ValWord flatten mem_stores];unfold mem_store.
destruct(classical_dec _) as [In|Out];[eexists;reflexivity|contradiction].
Qed.
Theorem placed_charge_outcome {F} (s t:state 64 F) ev amount r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(r,t) ->(exists v,r=Some(panSem.Return v)) \/ (exists tag err,r=Some(Exception tag err)) \/ memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Amt E;assert(D:forall i,List.In i [64;184] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access _ _ _ M Frame);destruct I as [<-|[<-|[]]];vm_compute;congruence. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (D _ (or_introl eq_refl)) R) as Read.
rewrite evaluate_eqn in E;cbn [function_body guestFn_charge_gas body evaluate_body] in E;change(eval s (gas_load(strlit "ev")64)=Some(ValWord reg)) in Read;unfold gas_load,gas_addr in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord reg))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in E;rewrite(evaluate_eqn(Seq x y)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
assert(Bal:has_word entry(strlit "gl") reg) by reflexivity.
assert(Cost:has_word entry(strlit "amount") amount) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amt).
rewrite Bal,Cost in E;cbn [ValWord] in E.
destruct(word_cmp Lower reg amount).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite(evaluate_eqn(Raise _ _)) in E;cbn [evaluate_body eval] in E.
destruct(FLOOKUP _ _) in E;[destruct(_ && _)%bool in E|];injection E as <- <-;eauto.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Diff:eval entry(Op Sub [Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(reg-amount)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
destruct(mapped_scalar_store _ _ entry _ _ (gas_address_eval entry _ ev 64 Ev) Diff (D _ (or_introl eq_refl))) as (u & Put).
unfold gas_addr in Put;rewrite Put in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(store_keeps_bindings _ _ _ _ Put) as (Loc & Glob).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Glob;exact Ev).
assert(Au:has_word u(strlit "amount")amount) by(unfold has_word;rewrite Loc;exact Cost).
assert(Du:memaddrs u(ev+n2w 184)%w) by(rewrite(proj1(evaluate_invariants _ _ _ _ Put));apply D;cbn;auto).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 64 Ev) Diff Put) as (_ & _ & Other).
assert(Pu:gas_cell u ev 184=panSem.Word spent) by(unfold gas_cell;rewrite Other by frame_offsets;exact P).
pose proof(sum_of_loads u _ _ _ _ (frame_slot_read u ev 184 spent Eu Du Pu) (Au:eval u(Var Local(strlit "amount"))=Some(ValWord amount))) as Sum.
destruct(mapped_scalar_store _ _ u _ _ (gas_address_eval u _ ev 184 Eu) Sum Du) as (v & Add).
unfold Qzd3.frame_slot,gas_load,gas_addr in Add;rewrite Add in E;cbn iota in E;rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;lazymatch type of E with context[if ?b then _ else _]=>assert(B:b=true) by reflexivity;rewrite B in E end;injection E as <- _;eauto.
Qed.
Import Qz3df.
Theorem every_placed_charge {F} (s t:state 64 F) ev rec tail amount r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(r,t) ->
current_chain t ev rec tail /\
chain_weight t ((ev,rec)::tail)+(match r with Some(panSem.Return _)=>w2n amount|_=>0 end)=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Amt Run.
destruct(placed_charge_outcome s t ev amount r M (proj1 Place) (proj1 Ch) Amt Run) as [(v & ->)|[(tag & err & ->)|Same]].
- exact(charge_placed_chain s t ev rec tail amount v M Ch Place Amt Run).
- pose proof(charge_exception_unchanged _ _ _ _ (proj1 M) Run) as Same.
destruct(same_memory_chain _ _ _ _ _ Same Ch) as (Ct & Eq);split;[exact Ct|lia].
- destruct r as [res|];[destruct res|];try solve[destruct(same_memory_chain _ _ _ _ _ Same Ch) as (Ct & Eq);split;[exact Ct|lia]].
exact(charge_placed_chain s t ev rec tail amount _ M Ch Place Amt Run).
Qed.
End Qz47b.

Module Qz47c.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Definition stable_phrase(p:prog 64):=keeps_key(strlit "cur_cont")leaves_active p &&checked_writes p.
Definition stable_site {F}(start:state 64 F)(p:prog 64):=forall s,reached Qz1e.entry_call start p s ->live_launch_chain start s ->
throws_directly p=false ->ordinary_launch_footprint start s p.


Definition stable_call_site {F}(start:state 64 F) site f args:=forall s p ls rt,reached Qz1e.entry_call start site s ->
live_launch_chain start s ->Qz81.entry_call s f args p ls rt ->throws_directly p=false ->ordinary_launch_footprint start(set_locals ls(dec_clock s))p.
End Qz47c.

Module Qz47d.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Inductive launch_plan:=Unsupported | Both (left right:launch_plan) | ProtectPhrase (p:prog 64)
| ProtectCallee (site:prog 64)(f:mlstring)(args:list(exp 64)) | EnterCallee (site:prog 64)(f:mlstring)(args:list(exp 64)).
Definition plan_invocation site f args:=if leaves_active f then ProtectCallee site f args else EnterCallee site f args.
Fixpoint analyze_launch(p:prog 64):launch_plan:=
if stable_phrase p then ProtectPhrase p else match p with
| Seq a b|If _ a b=>Both(analyze_launch a)(analyze_launch b)
| Dec _ _ _ b=>analyze_launch b
| DecCall _ _ f args b=>Both(plan_invocation p f args)(analyze_launch b)
| panLang.Call(Some(dst,None))f args=>if local_destination dst then plan_invocation p f args else Unsupported
| _=>Unsupported end.
Fixpoint launch_requirements {F}(start:state 64 F)(plan:launch_plan):Prop:=match plan with
| Unsupported=>False|Both l r=>launch_requirements start l /\launch_requirements start r
| ProtectPhrase p=>stable_site start p|ProtectCallee site f args=>stable_call_site start site f args
| EnterCallee site f args=>calls_here site f args ->invocation_launch start site f args end.




Fixpoint permitted_launch (allows:mlstring->bool)(plan:launch_plan):bool:=match plan with
| Unsupported=>false|Both l r=>permitted_launch allows l &&permitted_launch allows r
| ProtectPhrase _|ProtectCallee _ _ _=>true|EnterCallee _ f _=>allows f end.
End Qz47d.

Module Qz47e.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Fixpoint spatial_launch_sites {F}(start:state 64 F)(p:launch_plan):Prop:=match p with
|Both l r=>spatial_launch_sites start l /\spatial_launch_sites start r
|ProtectPhrase q=>stable_site start q|ProtectCallee site f args=>stable_call_site start site f args
| _=>True end.
End Qz47e.

Module Qz47f.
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
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.
Definition activation_name op:=match op:N with
|240=>strlit "op_create"|241=>strlit "op_call"|242=>strlit "op_callcode"
|244=>strlit "op_delegatecall"|245=>strlit "op_create2"|_=>strlit "op_staticcall" end.
Definition handler_leaf (f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
End Qz47f.
