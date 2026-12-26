From Candidate Require Import ProofBatch0018 ProofBatch0014 ProofBatch0000 ProofBatch0005 ProofBatch0007 ProofBatch0034 ProofBatch0015 ProofBatch0019 ProofBatch0001 ProofBatch0024 ProofBatch0004 ProofBatch0028 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0016 ProofBatch0003 ProofBatch0026 ProofBatch0006 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0011 ProofBatch0022 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0027 ProofBatch0012 ProofBatch0020 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module Qz460.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz248 Qz1d0 Qzf Qzd Qz1e Qzaf Qzed Qz1dd.
Import Qz459 Qz1f1 Qz1db Qz265.
Lemma path_last {F} a b:state_init_mark(Seq a b)=false ->@arena_path F a ->excluded b=true ->@arena_path F (Seq a b).
Proof.
intros Off Left Right s M A;apply safe_children;[exact Off|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply excluded_safe;[exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step))|exact Right].
Qed.
Lemma initializer_itself {F}:@arena_path F (function_body guestFn_state_init).
Proof.
intros s M A u R;destruct(reach_first _ _ _ _ R) as [(_ & ->)|(p & t & Step & Tail)];[exact A|].
assert(C:code t=guest_table) by (rewrite(reached_code _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step));exact(proj1 M)).
refine (excluded_safe p t C _ u Tail).
inversion Step;subst;vm_compute;reflexivity.
Qed.
Local Opaque guest_table evaluate function_body.
Lemma route_call {F} kind f args ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->@arena_path F body ->
(match kind with Some(_,Some(_,(_,h)))=>excluded h|_=>true end)=true ->
@arena_path F (panLang.Call kind f args).
Proof.
intros Decl Body Handler s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
apply Body;assumption.
- eapply excluded_safe;[rewrite(reached_code _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step));exact(proj1 M)|exact Handler].
Qed.
Local Transparent function_body.
Theorem attempt_initializer_path {F}:@arena_path F (function_body guestFn_run_attempt).
Proof.
unfold function_body;cbn [guestFn_run_attempt body].
repeat first [apply arena_path_decl
|eapply arena_path_bind;[reflexivity|first [apply headers_preserve_arenas|apply gas_limit_preserves_arenas|apply database_preserves_arenas]|]
|eapply path_last;[reflexivity| |vm_compute;reflexivity]
|eapply arena_path_seq;[reflexivity|apply arena_path_skip;vm_compute;reflexivity| |intros st fin M A E;eapply (arena_check_sound arena_primitives primitive_arena_env _ _ st fin None M A E Logic.I);reflexivity]
|eapply route_call;[exact(proj1 attempt_decls)|exact(@initializer_itself F)|reflexivity]].
Unshelve. all:reflexivity.
Qed.
End Qz460.

Module Qz461.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz248 Qz1d0 Qzf Qzd Qz1e Qzaf Qzed Qz1dd.
Import Qz460 Qz459 Qz1a.
Example attempt_unary:unary_decl "run_attempt" guestFn_run_attempt.
Proof. vm_compute;reflexivity. Qed.
Ltac wrapper_path fn decl path:=
unfold function_body;cbn [fn body];repeat apply arena_path_decl;
eapply path_last;[reflexivity| |reflexivity];
eapply route_call;[exact decl|exact path|reflexivity].
Theorem validation_initializer_path {F}:@arena_path F (function_body guestFn_verify_stateless_new_payload).
Proof.
destruct wrapper_declarations as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
assert(P1:@arena_path F (function_body guestFn_attempt_l1)) by (wrapper_path guestFn_attempt_l1 attempt_unary (@attempt_initializer_path F)).
assert(P2:@arena_path F (function_body guestFn_attempt_l2)) by (wrapper_path guestFn_attempt_l2 D1 P1).
assert(P3:@arena_path F (function_body guestFn_attempt_l3)) by (wrapper_path guestFn_attempt_l3 D2 P2).
assert(P4:@arena_path F (function_body guestFn_attempt_l4)) by (wrapper_path guestFn_attempt_l4 D3 P3).
assert(P5:@arena_path F (function_body guestFn_attempt_l5)) by (wrapper_path guestFn_attempt_l5 D4 P4).
assert(P6:@arena_path F (function_body guestFn_attempt_l6)) by (wrapper_path guestFn_attempt_l6 D5 P5).
assert(P7:@arena_path F (function_body guestFn_attempt_l7)) by (wrapper_path guestFn_attempt_l7 D6 P6).
wrapper_path guestFn_verify_stateless_new_payload D7 P7.
Qed.
End Qz461.

Module Qz462.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz248 Qz1d0 Qzf Qzd Qz1e Qzaf Qzed Qz1dd.
Import Qz459 Qz1f1 Qz1db Qz265.
Import Parameters SourceSemantics.
Import Qz45f Qz460 Qz461 Qz1a Qze Qz14 Qz45c Qz45b Qz15.
Local Opaque guest_table evaluate function_body.
Lemma route_bind_last {F} k sh f args p ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->@arena_path F body ->excluded p=true ->
@arena_path F (DecCall k sh f args p).
Proof.
intros Decl Body Tail s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
apply Body;assumption.
- exact(excluded_safe _ _ (path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step)) Tail).
Qed.
Definition after_mem_init:=match main_body with Seq _ b=>b|_=>Skip end.
Lemma main_after_memory_path {F}:@arena_path F after_mem_init.
Proof.
destruct wrapper_declarations as (_ & _ & _ & _ & _ & _ & _ & D).
unfold after_mem_init,main_body;cbn [guestFn_main body].
repeat first [apply arena_path_decl
|eapply route_bind_last;[exact D|exact(@validation_initializer_path F)|reflexivity]
|eapply arena_path_bind;[reflexivity|apply alloc_arena_call|]
|eapply arena_path_seq;[reflexivity|apply arena_path_skip;vm_compute;reflexivity| |first [apply decoded_arenas|intros st fin M A E;refine(arena_check_sound checkpoint_env checkpoint_env_sound _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Qed.
Lemma main_initialized_path {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->initializer_safe main_body s.
Proof.
intros M Base;change main_body with (Seq first_initializer after_mem_init);apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- apply excluded_safe;[exact(proj1 M)|reflexivity].
- apply main_after_memory_path;[eapply mapped_preserved;eassumption|eapply first_initializer_arenas;eassumption].
Qed.
Theorem source_initializer_path {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
initializer_safe Qz15.entry_call s.
Proof.
intros M Base;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
exact(main_initialized_path (set_locals ls(dec_clock s)) M Base).
Qed.

Import panProps.
Import Qz26.
Local Transparent guest_table.
Local Opaque guestAst.
Lemma installed_initializer_arenas input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
forall st,reached Qz15.entry_call (set_clock k s0)(function_body guestFn_state_init) st ->
guest_arenas st.
Proof.
intros D;apply(source_initializer_path (set_clock k s0)).
- split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)].
- exact(Qz45f.declaration_base _ _ _ D).
Qed.
End Qz462.

Module Qz463.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Definition heap_observer (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::heap_writers).
Example observer_table:forallb(excluded_entry heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f heap_writers ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate guest_table.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Let Valid p (s:state 64 F):=writes_other_heap p=true /\(lower<=clock s ->heap_in_range s).
Let Closed p:=excludes_site heap_observer writer_family p=true.
Lemma earlier_post p s q u:reached root start p s ->writes_other_heap p=true ->child_run p s q u ->
heap_post lower q u.
Proof.
intros Site Pure Edge;destruct(heap_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(heap_run_post root start lower Code Base Releases (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(reached_writer_post root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma ordinary_child p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->heap_in_range u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(earlier_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(earlier_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(earlier_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(earlier_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem reached_heap_observer:heap_in_range start ->writes_other_heap root=true ->
forall p s,reached root start p s ->heap_observer p=true ->lower<=clock s ->heap_in_range s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(ordinary_child _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body heap_observer writer_family observer_table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step heap_observer writer_family observer_table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach heap_observer writer_family observer_table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Reach.
End Qz463.

Module Qz464.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.


Definition init_only f:=bool_decide(f=strlit "mem_init").


Example post_init_marks:check_marks [] after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.
End Qz464.

Module Qz465.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Theorem checked_heap_observer {F} root (start:state 64 F):code start=guest_table ->base_addr start=n2w sourceBase ->
heap_in_range start ->writes_other_heap root=true ->check_marks [] root=true ->
forall p s,reached root start p s ->heap_observer p=true ->heap_in_range s.
Proof.
intros C B Init Pure Checked;assert(Releases:releases_in_range_from root start 0).
{ apply(all_release_values_valid root start C Checked);intros lower Sites k sh tail s Visit Low.
exact(reached_heap_observer root start lower C B Sites Init Pure _ s Visit eq_refl Low). }
intros p s Path Mark;exact(reached_heap_observer root start 0 C B Releases Init Pure p s Path Mark (N.le_0_l _)).
Qed.
Import SourceSemantics.
Import Qz464.
Example init_excludes_heap_observer:forallb(excluded_entry heap_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example post_init_heap_frame:writes_other_heap after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_observer_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
heap_observer p=true ->reached Qz15.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach heap_observer init_only init_excludes_heap_observer first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
apply(checked_heap_observer after_mem_init a (eq_trans (evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base) (ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))) post_init_heap_frame post_init_marks p u More Mark) end.
Qed.
Local Transparent guest_table.
Local Opaque guestAst.


Theorem source_release_marks {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
releases_in_range_from Qz15.entry_call s 0.
Proof.
intros M Base;apply(release_follows_capture Qz15.entry_call s 0 (proj1 M) eq_refl).
intros k sh tail st Visit Earlier;exact(source_observer_heap s st (DecCall k sh(strlit "heap_mark")[] tail) M Base eq_refl Visit).
Qed.
End Qz465.

Module Qz466.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Qz30a Qz30b.
Section GlobalTransfer.
Context {F:Type}.
Variable keys:list mlstring.
Variable valid:fmap mlstring(panSem.v 64)->Prop.
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Definition global_post lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->valid(globals s) ->valid(globals t).
Definition global_child_posts lower p (s:state 64 F):=forall q u,child_run p s q u ->global_post lower q u.
Definition local_global_check p:=forall k,List.In k keys ->keeps_key k(fun _=>true)p=true.
Lemma valid_destination kind key v (s:state 64 F):(forall k,List.In k keys ->destination_ok k(Some(kind,key))=true) ->
valid(globals s) ->valid(globals(set_kvar kind key v s)).
Proof.
intros Safe;apply(agrees (globals s));intros k In;destruct kind;[reflexivity|].
specialize(Safe _ In);apply bool_decide_spec in Safe;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate.
Theorem global_call_post lower kind f args (s:state 64 F):
local_global_check(Call kind f args) ->global_child_posts lower (Call kind f args)s ->
global_post lower (Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (called_run kind _ _ _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
destruct kind as [[[[k key]|] h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|contradiction].
apply valid_destination;[|exact(Child I ltac:(destruct k;exact Lower) Range)].
intros x In;specialize(Q x In);change((true && (destination_ok x(Some(k,key)) && match h with Some(_,(_,b0))=>keeps_key x(fun _=>true)b0|None=>true end))%bool=true) in Q.
apply andb_true_iff in Q as [_ Q];apply andb_true_iff in Q;tauto.
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem global_binding_post lower key shape f args q (s:state 64 F):
global_child_posts lower (DecCall key shape f args q)s ->global_post lower (DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (bound_run key shape _ _ q _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as [res z] eqn:Tail;injection E as <- <-.
refine(Children _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T) _ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail) as Bound;change(clock z<=clock u) in Bound.
change(lower<=clock z) in Lower;lia.
Qed.
Lemma elementary_global_post lower p (s:state 64 F):code s=guest_table ->
(forall k,List.In k keys ->keeps_key k(fun _=>false)p=true) ->global_post lower p s.
Proof.
intros C Safe r t E _ _;apply agrees;intros k In;exact(run_keeps_key _ _ (no_callees_checked k) (p,s) C (Safe k In) _ _ E).
Qed.
Theorem global_step_post lower p (s:state 64 F):
code s=guest_table ->local_global_check p ->global_child_posts lower p s ->global_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_global_post;[exact C|intros k H;exact(Q k H)]|apply global_call_post;assumption|apply global_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End GlobalTransfer.
End Qz466.

Module Qz467.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import Parameters.
Import Qz259 Qz2e9 Qzaf Qz30e Qz257 Qzf.
Open Scope N_scope.
Local Opaque guest_table evaluate arena_functions guest_arenas release_mark_ok.
Definition resumes_caller {a} (r:option(panSem.result a)):=match r with
|Some(panSem.Return _)|Some(Exception _ _)=>True|_=>False end.
Theorem primitive_resume_arenas {F} f vs pc ls sh (s t:state 64 F) r:
List.In f arena_functions ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->code s=guest_table ->
base_addr s=n2w sourceBase ->guest_arenas s ->release_mark_ok f (set_locals ls s) ->
evaluate(pc,set_locals ls s)=(r,t) ->resumes_caller r ->guest_arenas t.
Proof.
intros In L C Base Arenas Marks Run Res;destruct r as [[| | | |val|tag x|ev]|];cbn [resumes_caller] in Res;try exact(False_rect _ Res).
- exact(@primitive_return_arenas F f vs pc ls sh s t val In L C Base Arenas Marks Run).
- unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(writer_exception_arenas (set_locals ls s)t f ps b rt tag x In D C Arenas Run).
Qed.
Definition locally_preserves_arenas p:=forall k,List.In k arena_fields ->keeps_key k (fun _=>true) p=true.


Lemma every_writer_listed:forallb (fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))arena_functions)(arena_writers k))arena_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reflected_membership (names keys:list mlstring) (writers:mlstring->list mlstring):
forallb (fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g)) names)(writers k))keys=true ->
forall k f,List.In k keys ->List.In f(writers k) ->List.In f names.
Proof.
intros T k f K W;apply forallb_forall with(x:=k) in T;[|exact K].
apply forallb_forall with(x:=f) in T;[|exact W].
apply existsb_exists in T as (g & In & Eq);apply bool_decide_spec in Eq;subst g;exact In.
Qed.
Lemma listed_writer k f:List.In k arena_fields ->List.In f(arena_writers k) ->List.In f arena_functions.
Proof. exact(reflected_membership arena_functions arena_fields arena_writers every_writer_listed k f). Qed.
Local Opaque arena_writers arena_fields.
Theorem guest_callee_arena_cases f ps p rt:
FLOOKUP guest_table f=Some(ps,(p,rt)) -> List.In f arena_functions \/ locally_preserves_arenas p.
Proof.
intros L;destruct(classic(List.In f arena_functions)) as [In|Outside];[left;exact In|right].
intros k K;destruct(direct_writer_or_keeps k f ps p rt L) as [W|OK];[exfalso;exact(Outside(listed_writer k f K W))|exact OK].
Qed.
End Qz467.

Module Qz468.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30e.
Import Qz466 Qz30f Qz30d Qz467 Qzaf Qz1ee Qz2e9 Qz259.
Definition arena_globals (g:fmap mlstring(panSem.v 64)):=exists hp fp sp,
(FLOOKUP g(strlit "heap_ptr")=Some(ValWord hp) /\ FLOOKUP g(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP g(strlit "scratch_ptr")=Some(ValWord sp)) /\ordered_arenas hp fp sp.
Lemma same_arena_globals g h:(forall k,List.In k arena_fields ->FLOOKUP h k=FLOOKUP g k) ->arena_globals g ->arena_globals h.
Proof.
intros Eq (hp & fp & sp & (H & F & S) & Order);exists hp,fp,sp;split;[|exact Order].
rewrite !Eq by (cbn [arena_fields List.map List.In];auto);auto.
Qed.
Definition directly_safe:=local_global_check arena_fields.
Definition enters_arena_writer {F} p (s:state 64 F) q u:=exists f args ls sh,
List.In f arena_functions /\calls_here p f args /\Qz1d0.entry_call s f args q ls sh /\u=set_locals ls(dec_clock s).
Definition all_writer_exits f:=match FLOOKUP guest_table f with Some(_, (p,_))=>writer_exit_check false p|None=>false end.
Example checked_writer_exits:forallb all_writer_exits arena_functions=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma arena_call_class {F} p (s:state 64 F) q f args ls sh:
calls_here p f args ->Qz1d0.entry_call s f args q ls sh ->code s=guest_table ->
directly_safe q \/enters_arena_writer p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(Qz467.guest_callee_arena_cases _ _ _ _ D) as [W|Safe];[right;exists f,args,ls,sh;auto|left;exact Safe].
Qed.
Lemma arena_child_class {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->directly_safe p ->
directly_safe q \/enters_arena_writer p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q].
all:try solve[left;intros k In;specialize(Q k In);cbn [keeps_key] in Q;apply andb_true_iff in Q;tauto|
left;intros k In;specialize(Q k In);cbn [keeps_key] in Q;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply arena_call_class;[split;reflexivity|exact H|exact C].
- eapply arena_call_class;[split;reflexivity|exact H|exact C].
- left;intros k In;specialize(Q k In);cbn [keeps_key] in Q;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Definition release_sites {F} root (start:state 64 F):=forall p s f args b ls sh,
reached root start p s ->calls_here p f args ->Qz1d0.entry_call s f args b ls sh ->
guest_arenas s ->release_mark_ok f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:release_sites root start.




End Post.
End Qz468.

Module Qz469.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz463 Qz468 Qz466 Qz259 Qzaf.
Definition arena_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::arena_functions).


Lemma arena_writer_allowed f:List.In f arena_functions ->arena_family f=true.
Proof. intro In;unfold arena_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate guest_table.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:release_sites root start.
Let Valid p (s:state 64 F):=directly_safe p /\guest_arenas s.
Let Closed p:=excludes_site heap_observer arena_family p=true.






End Reach.
End Qz469.

Module Qz46a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.






Import Qz464.
Lemma post_init_arena_frame:directly_safe after_mem_init.
Proof.
intros key In;cbn [arena_fields List.map List.In] in In;destruct In as [<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End Qz46a.

Module Qz46b.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30e.
Import Qz466 Qz30f Qz30d Qz467 Qzaf Qz1ee Qz2e9 Qz259.
Import Qz468 Qz463 Qz469.
Import Qz248.
Local Opaque guest_table guestAst evaluate.
Definition releases_from {F} root (start:state 64 F) lower:=forall p s f args b ls sh,
reached root start p s ->calls_here p f args ->Qz1d0.entry_call s f args b ls sh ->
lower<=clock s ->guest_arenas s ->release_mark_ok f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:releases_from root start lower.




End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower<=clock s ->guest_arenas s).
Let Closed p:=excludes_site heap_observer arena_family p=true.






End Reach.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz313 Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz257.
Import Qz37c.
Definition mark_key:=strlit "mark".
Definition scratch_checkpoint f (args:list(exp 64)) k:=
bool_decide(f=strlit "scratch_mark") && bool_decide(k=mark_key) && match args with []=>true|_=>false end.
Definition passes_local f:=bool_decide(f=strlit "_decode_witness_node_mpt").
Definition reads_local_mark (args:list(exp 64)):=match args with [Var Local k]=>bool_decide(k=mark_key)|_=>false end.
Definition checks_live_mark live f args:=(negb(bool_decide(f=strlit "scratch_release") &&reads_local_mark args) ||live) &&
(negb(passes_local f) ||(live && match args with [_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)).
Definition keeps_live p:=frame_slot mark_key p &&keeps_key frame_ptr_key leaves_frame_ptr p.
Definition distinct_mark k:=negb(bool_decide(k=mark_key)).
Definition after_live live k f args:=scratch_checkpoint f args k || (live && distinct_mark k &&leaves_frame_ptr f).
Fixpoint check_live live (p:prog 64):bool:=match p with
|Seq a b=>check_live live a && check_live(live &&keeps_live a)b
|If _ a b=>check_live live a &&check_live live b
|While _ b=>check_live(live &&keeps_live b)b
|Dec k _ _ b=>check_live(live &&distinct_mark k)b
|DecCall k _ f args b=>checks_live_mark live f args &&check_live(after_live live k f args)b
|panLang.Call(Some(_,Some(_, (k,b)))) f args=>checks_live_mark live f args &&check_live(live &&distinct_mark k && leaves_frame_ptr f)b
|panLang.Call _ f args=>checks_live_mark live f args
|_=>true end.
Definition live_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=check_live(passes_local(fst d))(fst(snd(snd d))).
Example guest_live_mark_checked:forallb live_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz313 Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz257.
Import Qz37c.
Import Qz46c.
Section Capture.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition local_snapshot (s:state 64 F):=exists st sh q v,
reached root start(DecCall mark_key sh(strlit "scratch_mark")[] q)st /\clock s<clock st /\
FLOOKUP(globals s)frame_ptr_key=FLOOKUP(globals st)frame_ptr_key /\
FLOOKUP(globals st)(strlit "scratch_ptr")=Some v /\FLOOKUP(locals s)mark_key=Some v.
Definition live_snapshot live s:=live=true ->local_snapshot s.
Lemma move_snapshot (s t:state 64 F):clock t<=clock s ->
FLOOKUP(globals t)frame_ptr_key=FLOOKUP(globals s)frame_ptr_key ->
FLOOKUP(locals t)mark_key=FLOOKUP(locals s)mark_key ->local_snapshot s ->local_snapshot t.
Proof.
intros C G L (st & sh & q & v & Site & Early & Frame & Scratch & V).
exists st,sh,q,v;rewrite G,L;split;[exact Site|split;[lia|auto]].
Qed.
Lemma inherit_local (s t:state 64 F) k v:distinct_mark k=true ->clock t<=clock s ->
FLOOKUP(globals t)frame_ptr_key=FLOOKUP(globals s)frame_ptr_key ->local_snapshot s ->
local_snapshot(set_var k v(set_locals(locals s)t)).
Proof.
intros Dif C G;apply(move_snapshot s);[exact C|exact G|].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|N];[|reflexivity].
unfold distinct_mark in Dif;subst;rewrite(proj2(bool_decide_spec _) eq_refl) in Dif;discriminate.
Qed.
Lemma live_after_run p (s t:state 64 F) live r:code s=guest_table ->live_snapshot live s ->
evaluate(p,s)=(r,t) ->resumes r ->live_snapshot(live &&keeps_live p)t.
Proof.
intros C Life Run Ok H;apply andb_true_iff in H as [Live Both];apply andb_true_iff in Both as [Local Frame].
exact(move_snapshot s t (evaluate_clock _ _ _ _ Run)(unchanged_frame_pointer _ _ _ _ C Frame Run)
(frame_slot_sound mark_key _ Local _ _ _ Run Ok)(Life Live)).
Qed.
Local Opaque guest_table evaluate.
Lemma resumed_pointer (s u:state 64 F) f args b ls rt res:code s=guest_table ->
Qz1d0.entry_call s f args b ls rt ->leaves_frame_ptr f=true ->
evaluate(b,set_locals ls(dec_clock s))=(res,u) ->
FLOOKUP(globals u)frame_ptr_key=FLOOKUP(globals s)frame_ptr_key.
Proof.
intros C Enter Pure Run;pose proof(allowed_callee _ _ closed_frame_ptr _ _ _ _ _ _ C Enter Pure) as B.
exact(unchanged_frame_pointer b (set_locals ls(dec_clock s))u res C B Run).
Qed.
Lemma return_snapshot k sh f args q (s u:state 64 F) b ls rt val live:
code s=guest_table ->reached root start(DecCall k sh f args q)s ->live_snapshot live s ->
Qz1d0.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
live_snapshot(after_live live k f args)(set_var k val(set_locals(locals s)u)).
Proof.
intros C Site Life Enter Run Q;pose proof(evaluate_clock _ _ _ _ Run) as Spent;change(clock u<=clock s-1) in Spent.
unfold after_live in Q;apply orb_true_iff in Q as [Capture|Pass].
- unfold scratch_checkpoint in Capture;apply andb_true_iff in Capture as [Pair A];apply andb_true_iff in Pair as [Fn Key].
apply bool_decide_spec in Fn,Key;subst f k;destruct args;[|discriminate A].
pose proof(mark_global_read ScratchMark _ [] _ _ _ s u val eq_refl eq_refl C Enter Run) as Mark.
pose proof Enter as (vs & A0 & L0 & Tick).
exists s,sh,q,val;split;[exact Site|split;[change(clock u<clock s);lia|split]].
+ exact(resumed_pointer s u (strlit "scratch_mark") [] b ls rt _ C Enter eq_refl Run).
+ split;[exact Mark|cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- apply andb_true_iff in Pass as [Both Pure];apply andb_true_iff in Both as [On Dif].
exact(inherit_local s u k val Dif ltac:(lia)(resumed_pointer s u f args b ls rt _ C Enter Pure Run)(Life On)).
Qed.
End Capture.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz313 Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz257.
Import Qz37c.
Import Qz46c.
Import Qz46d.
Local Opaque guestAst.
Lemma live_callee_check {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz1d0.entry_call s f args b ls sh ->check_live(passes_local f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof guest_live_mark_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Section Path.
Context {F:Type} (root:prog 64) (start:state 64 F).
Let Life:=live_snapshot root start.
Lemma callee_snapshot (s:state 64 F) f args b ls sh live:code s=guest_table ->
Qz1d0.entry_call s f args b ls sh ->checks_live_mark live f args=true ->Life live s ->
Life(passes_local f)(set_locals ls(dec_clock s)).
Proof.
intros C Enter Check Old Fwd;unfold checks_live_mark in Check;rewrite Fwd in Check;apply andb_true_iff in Check as [_ Q].
change((live && match args with [_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)%bool=true) in Q.
apply andb_true_iff in Q as [On Q];destruct args as [|x [|y [|z [|e [|a xs]]]]];try discriminate Q.
destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;rewrite Q in Enter.
unfold passes_local in Fwd;apply bool_decide_spec in Fwd;subst f.
destruct(select_fourth_mark s x y z (Var Local mark_key)b ls sh Enter C) as (v & Eval & M).
apply(move_snapshot root start s);[cbn [clock set_locals dec_clock set_clock];lia|reflexivity| |exact(Old On)].
change(FLOOKUP ls mark_key=FLOOKUP(locals s)mark_key);change(FLOOKUP(locals s)mark_key=Some v) in Eval;rewrite Eval;exact M.
all:try (destruct e; try destruct v; discriminate Q).
Qed.
Variable Checked:check_live false root=true.
Variable Code:code start=guest_table.
Theorem installed_snapshot p s:reached root start p s ->exists live,check_live live p=true /\ Life live s.
Proof.
intro Site;induction Site.
- exists false;split;[exact Checked|discriminate].
- destruct IHSite as (live & Q & Lives);pose proof(path_code _ _ Code _ _ Site) as C.
destruct H;cbn [check_live] in Q.
+ exists(live &&distinct_mark x);split;[exact Q|intro Hk;apply andb_true_iff in Hk as [On Dif];exact(inherit_local root start s s x val Dif (N.le_refl _) eq_refl (Lives On))].
+ exists live;apply andb_true_iff in Q;tauto.
+ exists(live &&keeps_live p);apply andb_true_iff in Q;split;[tauto|exact(live_after_run root start p s u live None C Lives H I)].
+ exists live;apply andb_true_iff in Q;destruct(negb _);tauto.
+ exists(passes_local f);split;[exact(live_callee_check s _ _ _ _ _ C H)|].
eapply(callee_snapshot s f args body ls rt live C H);[|exact Lives].
destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
+ exists(passes_local f);split;[exact(live_callee_check s _ _ _ _ _ C H)|apply andb_true_iff in Q as [QC _];exact(callee_snapshot s f args body ls rt live C H QC Lives)].
+ exists(live &&keeps_live p);split;[exact Q|intro On].
apply andb_true_iff in On as [On _];apply(move_snapshot root start s);[cbn [clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+ exists(live &&keeps_live p);split.
* cbn [check_live];rewrite <-Bool.andb_assoc,Bool.andb_diag;exact Q.
* apply(live_after_run root start p (dec_clock s) u live r C);[intro On|exact H2|destruct H3 as [->| ->];exact I].
apply(move_snapshot root start s);[cbn [clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+ exists(live &&distinct_mark key &&leaves_frame_ptr f);apply andb_true_iff in Q;split;[tauto|].
intro Pass;apply andb_true_iff in Pass as [Pair Pure];apply andb_true_iff in Pair as [On Dif].
pose proof(evaluate_clock _ _ _ _ H0) as Time;change(clock u<=clock s-1) in Time.
exact(inherit_local root start s u key exn Dif ltac:(lia)(resumed_pointer s u f args body ls rt _ C H Pure H0)(Lives On)).
+ exists(after_live live key f args);apply andb_true_iff in Q;split;[tauto|eapply(return_snapshot root start);eassumption].
Qed.
End Path.
End Qz46e.

Module Qz46f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz313 Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz257.
Import Qz37c.
Import Qz46c.
Import Qz46d.
Import Qz336 Qz46e Qz30f Qz468 Qzaf Qz25e.
Local Opaque guest_table guestAst evaluate.
Lemma release_uses_live p live:check_live live p=true ->
calls_here p(strlit "scratch_release")[Var Local mark_key] ->live=true.
Proof.
destruct p;cbn [calls_here];try contradiction;intros Q [-> ->];cbn [check_live] in Q.
- assert(K:checks_live_mark live(strlit "scratch_release")[Var Local mark_key]=true).
{ destruct o as [[dst [[tag [key h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto. }
change((live && true)%bool=true) in K;apply andb_true_iff in K;tauto.
- apply andb_true_iff in Q as [K _];change((live && true)%bool=true) in K;apply andb_true_iff in K;tauto.
Qed.
Lemma released_checkpoint {F} root (start s:state 64 F) p b ls sh w:code start=guest_table ->check_live false root=true ->
reached root start p s ->calls_here p(strlit "scratch_release")[Var Local mark_key] ->
Qz1d0.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->
exists st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[] tail)st /\clock s<clock st /\
FLOOKUP(globals s)frame_ptr_key=FLOOKUP(globals st)frame_ptr_key /\FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord w).
Proof.
intros C Root Site Call (vs & Args & Lookup & Clock) M.
destruct(installed_snapshot root start Root C p s Site) as (live & Q & Life).
destruct(Life(release_uses_live _ _ Q Call)) as (st & sh0 & tail & v & Capture & Early & Frame & Sp & V).
cbn [OPT_MMAP eval] in Args;rewrite V in Args;injection Args as <-.
rewrite(path_code _ _ C _ _ Site) in Lookup.
destruct(Qz2e9.unary_entry_value _ _ _ _ _ _ _ _ (release_lookup ScratchMark) Lookup) as (m & Pair & Local & _).
change(FLOOKUP ls(strlit "m")=Some(ValWord w)) in M;rewrite M in Local;injection Local as <-.
injection Pair as ->;exists st,sh0,tail;auto.
Qed.
Theorem lexical_release_order {F} root (start s:state 64 F) p b ls sh w hp fp sp:
code start=guest_table ->check_live false root=true ->reached root start p s ->
calls_here p(strlit "scratch_release")[Var Local mark_key] ->
Qz1d0.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->arena_pointers s hp fp sp ->
(forall st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[] tail)st ->
clock s<clock st ->guest_arenas st) ->safe_scratch_mark fp w.
Proof.
intros C Check Path Here Enter M (_ & Fp & _) Prior.
destruct(released_checkpoint root start s p b ls sh w C Check Path Here Enter M) as (st & shape & tail & Site & Early & Frame & Scratch).
destruct(Prior _ _ _ Site Early) as (h & f & top & (_ & F0 & S) & _ & _ & _ & Ord & End0 & _ & _ & Align).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr")) in Frame.
rewrite Fp,F0 in Frame;injection Frame as ->;rewrite Scratch in S;injection S as <-;exact(conj Ord(conj End0 Align)).
Qed.
End Qz46f.

Module Qz470.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Local Opaque guestAst guest_table evaluate.
Import Qz37f Qz380 Qz37e Qz1dd.
Definition child_capture_site(p:prog 64):=match p with DecCall k sh f args _=>is_mark k sh f args sk(strlit "scratch_mark")|_=>false end.




Section Observers.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observe arena_family)(functions guestAst)=true.


End Observers.


Import Qz377 Qz12c.
End Qz470.

Module Qz471.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Local Opaque guestAst guest_table evaluate.
Import Qz37f Qz380 Qz37e Qz1dd.
Import Qz470 Qz33d Qz33b Qz339 Qz337 Qz33c Qz8a Qz12c.
Definition launched_pair {F} (start limit:state 64 F) scratch frame:=
exists p launch args,reached Qz15.entry_call start p launch /\calls_here p(strlit "start_child")args /\
clock limit<=clock launch /\has_word launch sk scratch /\has_word launch fk frame.
Lemma launch_capture {F} (start limit:state 64 F) scratch frame:
panSem.code start=guest_table ->launched_pair start limit scratch frame ->
exists old,capture_point start old /\clock limit<clock old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord scratch) /\
FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord frame).
Proof.
intros C (p & launch & args & Path & Here & Time & Sm & Fr);destruct(reached_start_phase start _ _ C Path) as (mode & Q & Ob).
assert(Legal:admissible mode(strlit "start_child")args=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as [-> ->];cbn [Qz37f.checked] in Q.
- destruct o as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto. }
destruct(launch_arguments _ _ Legal) as (-> & _).
destruct Ob as (old & sp & fp & Cap & T & S & P & W & V);unfold has_word in Sm,Fr,W,V.
rewrite Sm in W;injection W as <-;rewrite Fr in V;injection V as <-;exists old;split;[exact Cap|split;[lia|auto]].
Qed.
End Qz471.

Module Qz472.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz472 Qz18f Qz18e Qz256 Qz255 Qz1de.
Definition launched_record {F} (start s:state 64 F) rec:=
exists scratch frame,gas_cell s rec 48=panSem.Word scratch /\gas_cell s rec 56=panSem.Word frame /\launched_pair start s scratch frame.
Lemma move_launched_record {F} (start s t:state 64 F) rec:
launched_record start s rec ->clock t<=clock s ->
gas_cell t rec 48=gas_cell s rec 48 ->gas_cell t rec 56=gas_cell s rec 56 ->launched_record start t rec.
Proof.
intros (scratch & frame & A & B & p & launch & args & Site & Here & Time & Words) Before S M.
exists scratch,frame;split;[congruence|split;[congruence|exists p,launch,args;split;[exact Site|split;[exact Here|split;[lia|exact Words]]]]].
Qed.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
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
Qz1d0.entry_call s f args b ls sh ->guard_check(is_finish f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(kind_table_member (functions guestAst) f ps q rt D kind_guard_program).
Qed.
Local Opaque guest_table.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz474.
Definition child_mode {F} m (s:state 64 F):=m=true ->eval s kind_test=Some(ValWord(n2w 0)).
Lemma child_call_mode {F} mode f ls(s:state 64 F):guard_call mode f=true ->child_mode mode s ->child_mode(is_finish f)(set_locals ls(dec_clock s)).
Proof. unfold guard_call,child_mode;destruct(is_finish f),mode;cbn;congruence ||auto. Qed.
Lemma reached_child_mode {F} (start:state 64 F) p s:code start=guest_table ->reached Qz15.entry_call start p s ->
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
Theorem reached_finish_kind_test {F}(start s:state 64 F):code start=guest_table ->reached Qz15.entry_call start finish_body s ->
eval s kind_test=Some(ValWord(n2w 0)).
Proof.
intros C R;destruct(reached_child_mode _ _ _ C R) as ([|] & Q & Obs);[exact(Obs eq_refl)|discriminate Q].
Qed.
Theorem reached_finish_kind {F}(start s:state 64 F) rec:code start=guest_table ->reached Qz15.entry_call start finish_body s ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
exists kind,gas_cell s rec 16=panSem.Word kind /\kind<>n2w 0.
Proof.
intros C At Cur;pose proof(reached_finish_kind_test _ _ C At) as G.
unfold kind_test in G;cbn [eval] in G.
destruct(eval s (gas_load(strlit "cur_cont")16)) as [[[kind]| | ]|] eqn:L;try discriminate G.
exists kind;split;[exact(read_cell_word _ _ _ _ (gas_address_eval s _ rec 16 Cur) L)|intros ->;discriminate G].
Qed.
End Qz475.

Module Qz476.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz472 Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473 Qz475.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz472 Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz99 Qz171 Qz136.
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
End Qz477.

Module Qz478.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
Import Qz472 Qz477 Qz314 Qz313 Qz256 Qz255 Qz1de Qz1d0 Qzc7.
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
End Qz478.

Module Qz479.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz206 Qz37a.
Definition live_launch_chain {F}(start s:state 64 F):=exists root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\launch_chain start s root rec stack.
End Qz479.

Module Qz47a.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz202 Qz33e Qz206 Qz203 Qz275 Qz207 Qz479 Qz459 Qz1e3.
Definition finish_callers:=map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"main";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"].
Definition cannot_call_finish f:=negb(existsb(fun k=>bool_decide(f=k))finish_callers).
Example finish_callers_closed:forallb(excluded_entry finish_header cannot_call_finish)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example step_excludes_finish:excludes_site finish_header cannot_call_finish frame_step_select=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_step_no_finish {F}(s t:state 64 F):code s=guest_table ->~reached frame_step_select s finish_body t.
Proof. intros C R;discriminate(excluded_reach finish_header cannot_call_finish finish_callers_closed frame_step_select s finish_body t C step_excludes_finish R). Qed.
End Qz47a.

Module Qz47b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz202 Qz33e Qz206 Qz203 Qz275 Qz207 Qz479 Qz459 Qz1e3.
Import Qzeb Qz205 Qz47a Qza0 Qz200 Qz6f Qz2e4 Qza1.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz202 Qz33e Qz206 Qz203 Qz275 Qz207 Qz479 Qz459 Qz1e3.
Import Qzeb Qz205 Qz47a Qza0 Qz200 Qz6f Qz2e4 Qza1.
Import Qz47b.
Import Qz280 Qz474.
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
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as (vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C finish_decl L) as -> end.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz202 Qz33e Qz206 Qz203 Qz275 Qz207 Qz479 Qz459 Qz1e3.
Import Qzeb Qz205 Qz47a Qza0 Qz200 Qz6f Qz2e4 Qza1.
Import Qz47b.
Import Qz255 Qz1de Qz47c Qz476 Qz30c Qz37d Qz257 Qz280 Qzc7.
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
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz202 Qz33e Qz206 Qz203 Qz275 Qz207 Qz479 Qz459 Qz1e3.
Import Qzeb Qz205 Qz47a Qza0 Qz200 Qz6f Qz2e4 Qza1.
Import Qz47b.
Import Qz255 Qz1de Qz47c Qz476 Qz30c Qz37d Qz257 Qz280 Qzc7.
Import Qz474 Qz22 Qzb1 Qz197 Qz47d Qz8a Qz2de.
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
End Qz47e.

Module Qz47f.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz1ff Qzfa Qz1ae Qz1c4 Qzec.

Import Qz200 Qz201 Qz171.
Import Qz202 Qza0 Qzb1.
Import Qz203 Qz205 Qz22.
Import Qz206 Qz479.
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
End Qz47f.
