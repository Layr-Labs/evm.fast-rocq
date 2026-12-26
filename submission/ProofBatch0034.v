From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0021 ProofBatch0012 ProofBatch0018 ProofBatch0023 ProofBatch0024 ProofBatch0033 ProofBatch0002 ProofBatch0013 ProofBatch0004 ProofBatch0026 ProofBatch0001 ProofBatch0008 ProofBatch0028 ProofBatch0014 ProofBatch0006 ProofBatch0007 ProofBatch0029 ProofBatch0027 ProofBatch0005 ProofBatch0009 ProofBatch0020 ProofBatch0025 ProofBatch0030 ProofBatch0031 ProofBatch0032 ProofBatch0010 ProofBatch0022 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.string Require string.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module Qz440.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31e.
Import Qz43e Qz31f Qz31d Qz43f Qz5f Qz1ad Qz2f9 Qz2f6.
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
List.In f arena_functions /\calls_here p f args /\Qz7e.entry_call s f args q ls sh /\u=set_locals ls(dec_clock s).
Definition all_writer_exits f:=match FLOOKUP guest_table f with Some(_, (p,_))=>writer_exit_check false p|None=>false end.
Example checked_writer_exits:forallb all_writer_exits arena_functions=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma arena_call_class {F} p (s:state 64 F) q f args ls sh:
calls_here p f args ->Qz7e.entry_call s f args q ls sh ->code s=guest_table ->
directly_safe q \/enters_arena_writer p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(Qz43f.guest_callee_arena_cases _ _ _ _ D) as [W|Safe];[right;exists f,args,ls,sh;auto|left;exact Safe].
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
reached root start p s ->calls_here p f args ->Qz7e.entry_call s f args b ls sh ->
guest_arenas s ->release_mark_ok f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:release_sites root start.




End Post.
End Qz440.

Module Qz441.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz43b Qz440 Qz43e Qz2f6 Qz5f.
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
End Qz441.

Module Qz442.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.






Import Qz43c.
Lemma post_init_arena_frame:directly_safe after_mem_init.
Proof.
intros key In;cbn [arena_fields List.map List.In] in In;destruct In as [<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End Qz442.

Module Qz443.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31e.
Import Qz43e Qz31f Qz31d Qz43f Qz5f Qz1ad Qz2f9 Qz2f6.
Import Qz440 Qz43b Qz441.
Import Qz2f4.
Local Opaque guest_table guestAst evaluate.
Definition releases_from {F} root (start:state 64 F) lower:=forall p s f args b ls sh,
reached root start p s ->calls_here p f args ->Qz7e.entry_call s f args b ls sh ->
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
End Qz443.

Module Qz444.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz2f5.
Import Qz351.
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
End Qz444.

Module Qz445.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz2f5.
Import Qz351.
Import Qz444.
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
Qz7e.entry_call s f args b ls rt ->leaves_frame_ptr f=true ->
evaluate(b,set_locals ls(dec_clock s))=(res,u) ->
FLOOKUP(globals u)frame_ptr_key=FLOOKUP(globals s)frame_ptr_key.
Proof.
intros C Enter Pure Run;pose proof(allowed_callee _ _ closed_frame_ptr _ _ _ _ _ _ C Enter Pure) as B.
exact(unchanged_frame_pointer b (set_locals ls(dec_clock s))u res C B Run).
Qed.
Lemma return_snapshot k sh f args q (s u:state 64 F) b ls rt val live:
code s=guest_table ->reached root start(DecCall k sh f args q)s ->live_snapshot live s ->
Qz7e.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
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
End Qz445.

Module Qz446.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz2f5.
Import Qz351.
Import Qz444.
Import Qz445.
Local Opaque guestAst.
Lemma live_callee_check {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz7e.entry_call s f args b ls sh ->check_live(passes_local f)b=true.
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
Qz7e.entry_call s f args b ls sh ->checks_live_mark live f args=true ->Life live s ->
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
End Qz446.

Module Qz447.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz2f5.
Import Qz351.
Import Qz444.
Import Qz445.
Import Qz346 Qz446 Qz31f Qz440 Qz5f Qz2f7.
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
Qz7e.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->
exists st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[] tail)st /\clock s<clock st /\
FLOOKUP(globals s)frame_ptr_key=FLOOKUP(globals st)frame_ptr_key /\FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord w).
Proof.
intros C Root Site Call (vs & Args & Lookup & Clock) M.
destruct(installed_snapshot root start Root C p s Site) as (live & Q & Life).
destruct(Life(release_uses_live _ _ Q Call)) as (st & sh0 & tail & v & Capture & Early & Frame & Sp & V).
cbn [OPT_MMAP eval] in Args;rewrite V in Args;injection Args as <-.
rewrite(path_code _ _ C _ _ Site) in Lookup.
destruct(Qz2f9.unary_entry_value _ _ _ _ _ _ _ _ (release_lookup ScratchMark) Lookup) as (m & Pair & Local & _).
change(FLOOKUP ls(strlit "m")=Some(ValWord w)) in M;rewrite M in Local;injection Local as <-.
injection Pair as ->;exists st,sh0,tail;auto.
Qed.
Theorem lexical_release_order {F} root (start s:state 64 F) p b ls sh w hp fp sp:
code start=guest_table ->check_live false root=true ->reached root start p s ->
calls_here p(strlit "scratch_release")[Var Local mark_key] ->
Qz7e.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->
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
End Qz447.

Module Qz448.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Local Opaque guestAst guest_table evaluate.
Import Qz354 Qz355 Qz353 Qz19d.
Definition child_capture_site(p:prog 64):=match p with DecCall k sh f args _=>is_mark k sh f args sk(strlit "scratch_mark")|_=>false end.




Section Observers.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observe arena_family)(functions guestAst)=true.


End Observers.


Import Qz2f0 Qzdb.
End Qz448.

Module Qz449.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Local Opaque guestAst guest_table evaluate.
Import Qz354 Qz355 Qz353 Qz19d.
Import Qz448 Qz34d Qz34b Qz349 Qz347 Qz34c Qz3c Qzdb.
Definition launched_pair {F} (start limit:state 64 F) scratch frame:=
exists p launch args,reached Qz1d.entry_call start p launch /\calls_here p(strlit "start_child")args /\
clock limit<=clock launch /\has_word launch sk scratch /\has_word launch fk frame.
Lemma launch_capture {F} (start limit:state 64 F) scratch frame:
panSem.code start=guest_table ->launched_pair start limit scratch frame ->
exists old,capture_point start old /\clock limit<clock old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord scratch) /\
FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord frame).
Proof.
intros C (p & launch & args & Path & Here & Time & Sm & Fr);destruct(reached_start_phase start _ _ C Path) as (mode & Q & Ob).
assert(Legal:admissible mode(strlit "start_child")args=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as [-> ->];cbn [Qz354.checked] in Q.
- destruct o as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto. }
destruct(launch_arguments _ _ Legal) as (-> & _).
destruct Ob as (old & sp & fp & Cap & T & S & P & W & V);unfold has_word in Sm,Fr,W,V.
rewrite Sm in W;injection W as <-;rewrite Fr in V;injection V as <-;exists old;split;[exact Cap|split;[lia|auto]].
Qed.
End Qz449.

Module Qz44a.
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
Import Qz151 Qz352.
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
End Qz44a.

Module Qz44b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Definition launched_record {F} (start s:state 64 F) rec:=
exists scratch frame,gas_cell s rec 48=panSem.Word scratch /\gas_cell s rec 56=panSem.Word frame /\launched_pair start s scratch frame.
Lemma move_launched_record {F} (start s t:state 64 F) rec:
launched_record start s rec ->clock t<=clock s ->
gas_cell t rec 48=gas_cell s rec 48 ->gas_cell t rec 56=gas_cell s rec 56 ->launched_record start t rec.
Proof.
intros (scratch & frame & A & B & p & launch & args & Site & Here & Time & Words) Before S M.
exists scratch,frame;split;[congruence|split;[congruence|exists p,launch,args;split;[exact Site|split;[exact Here|split;[lia|exact Words]]]]].
Qed.
End Qz44b.

Module Qz44c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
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
Qz7e.entry_call s f args b ls sh ->guard_check(is_finish f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(kind_table_member (functions guestAst) f ps q rt D kind_guard_program).
Qed.
Local Opaque guest_table.
End Qz44c.

Module Qz44d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz44c.
Definition child_mode {F} m (s:state 64 F):=m=true ->eval s kind_test=Some(ValWord(n2w 0)).
Lemma child_call_mode {F} mode f ls(s:state 64 F):guard_call mode f=true ->child_mode mode s ->child_mode(is_finish f)(set_locals ls(dec_clock s)).
Proof. unfold guard_call,child_mode;destruct(is_finish f),mode;cbn;congruence ||auto. Qed.
Lemma reached_child_mode {F} (start:state 64 F) p s:code start=guest_table ->reached Qz1d.entry_call start p s ->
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
Theorem reached_finish_kind_test {F}(start s:state 64 F):code start=guest_table ->reached Qz1d.entry_call start finish_body s ->
eval s kind_test=Some(ValWord(n2w 0)).
Proof.
intros C R;destruct(reached_child_mode _ _ _ C R) as ([|] & Q & Obs);[exact(Obs eq_refl)|discriminate Q].
Qed.
Theorem reached_finish_kind {F}(start s:state 64 F) rec:code start=guest_table ->reached Qz1d.entry_call start finish_body s ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
exists kind,gas_cell s rec 16=panSem.Word kind /\kind<>n2w 0.
Proof.
intros C At Cur;pose proof(reached_finish_kind_test _ _ C At) as G.
unfold kind_test in G;cbn [eval] in G.
destruct(eval s (gas_load(strlit "cur_cont")16)) as [[[kind]| | ]|] eqn:L;try discriminate G.
exists kind;split;[exact(read_cell_word _ _ _ _ (gas_address_eval s _ rec 16 Cur) L)|intros ->;discriminate G].
Qed.
End Qz44d.

Module Qz44e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b Qz44d.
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
End Qz44e.

Module Qz44f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz49 Qz131 Qze5.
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
End Qz44f.

Module Qz450.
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
Import Qz151 Qz352.
Import Qz44a Qz44f Qz324 Qz323 Qz2b8 Qz2b7 Qz19e Qz7e Qz8c.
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
End Qz450.

Module Qz451.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz1c5 Qz2f3.
Definition live_launch_chain {F}(start s:state 64 F):=exists root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\launch_chain start s root rec stack.
End Qz451.

Module Qz452.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz1c1 Qz34e Qz1c5 Qz1c2 Qz251 Qz1c6 Qz451 Qz431 Qz1a3.
Definition finish_callers:=map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"main";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"].
Definition cannot_call_finish f:=negb(existsb(fun k=>bool_decide(f=k))finish_callers).
Example finish_callers_closed:forallb(excluded_entry finish_header cannot_call_finish)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example step_excludes_finish:excludes_site finish_header cannot_call_finish frame_step_select=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_step_no_finish {F}(s t:state 64 F):code s=guest_table ->~reached frame_step_select s finish_body t.
Proof. intros C R;discriminate(excluded_reach finish_header cannot_call_finish finish_callers_closed frame_step_select s finish_body t C step_excludes_finish R). Qed.
End Qz452.

Module Qz453.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz1c1 Qz34e Qz1c5 Qz1c2 Qz251 Qz1c6 Qz451 Qz431 Qz1a3.
Import Qz10 Qz1c4 Qz452 Qz50 Qz1bf Qzc Qz2c9 Qz51.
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
End Qz453.

Module Qz454.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz1c1 Qz34e Qz1c5 Qz1c2 Qz251 Qz1c6 Qz451 Qz431 Qz1a3.
Import Qz10 Qz1c4 Qz452 Qz50 Qz1bf Qzc Qz2c9 Qz51.
Import Qz453.
Import Qz25f Qz44c.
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
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as (vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C finish_decl L) as -> end.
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
End Qz454.

Module Qz455.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz1c1 Qz34e Qz1c5 Qz1c2 Qz251 Qz1c6 Qz451 Qz431 Qz1a3.
Import Qz10 Qz1c4 Qz452 Qz50 Qz1bf Qzc Qz2c9 Qz51.
Import Qz453.
Import Qz2b7 Qz19e Qz454 Qz44e Qz31c Qz352 Qz2f5 Qz25f Qz8c.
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
End Qz455.

Module Qz456.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz1c1 Qz34e Qz1c5 Qz1c2 Qz251 Qz1c6 Qz451 Qz431 Qz1a3.
Import Qz10 Qz1c4 Qz452 Qz50 Qz1bf Qzc Qz2c9 Qz51.
Import Qz453.
Import Qz2b7 Qz19e Qz454 Qz44e Qz31c Qz352 Qz2f5 Qz25f Qz8c.
Import Qz44c Qz1b Qz60 Qz159 Qz455 Qz3c Qz2c3.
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
End Qz456.

Module Qz457.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz1c1 Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz451.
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
End Qz457.

Module Qz458.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz1c1 Qz50.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz451.
Import Qz457 Qz7e Qz1a3 Qz60 Qz159.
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
End Qz458.

Module Qz459.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz1c1 Qz34e Qz1c5 Qz1c2 Qz251 Qz1c6 Qz451 Qz431 Qz1a3.
Import Qz10 Qz1c4 Qz452 Qz50 Qz1bf Qzc Qz2c9 Qz51.
Import Qz453.
Import Qz2b7 Qz19e Qz454 Qz44e Qz31c Qz352 Qz2f5 Qz25f Qz8c.
Import Qz44c Qz1b Qz60 Qz159 Qz455 Qz3c Qz2c3.
Import Qz456 Qz458.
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
End Qz459.

Module Qz45a.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz1c1 Qz50.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz451.
Import Qz457 Qz7e Qz1a3 Qz60 Qz159.
Import Qz458.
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
End Qz45a.

Module Qz45b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf Qz51 Qz50 Qz3c.

Definition finish_or_error(r:option(result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
End Qz45b.

Module Qz45c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz1c5 Qz90 Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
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
End Qz45c.

Module Qz45d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.


Example dispatch_declaration:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz45d.

Module Qz45e.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz90 Qz7e Qz1.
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
End Qz45e.

Module Qz45f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Definition launch_flow r:=match r with None=>True|_=>finish_or_error r end.
End Qz45f.
