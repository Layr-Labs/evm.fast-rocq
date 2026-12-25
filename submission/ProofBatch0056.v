From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0011 ProofBatch0007 ProofBatch0055 ProofBatch0002 ProofBatch0006 ProofBatch0022 ProofBatch0024 ProofBatch0003 ProofBatch0005 ProofBatch0001 ProofBatch0009 ProofBatch0014 ProofBatch0021 ProofBatch0023 ProofBatch0034 ProofBatch0053 ProofBatch0039 ProofBatch0027 ProofBatch0031 ProofBatch0025 ProofBatch0029 ProofBatch0036 ProofBatch0044 ProofBatch0040 ProofBatch0051 ProofBatch0010 ProofBatch0035 ProofBatch0012 ProofBatch0030 ProofBatch0013 ProofBatch0050 ProofBatch0054 ProofBatch0038 ProofBatch0052 ProofBatch0045 ProofBatch0048 ProofBatch0049 ProofBatch0028 ProofBatch0043 ProofBatch0042 ProofBatch0041 ProofBatch0037 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.

Module Qze80.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77 Qze78 Qze7a Qze7b Qze79 Qze7c Qze7d Qz2c2 Qze7e Qz31e Qze7f.
Open Scope N_scope.
(* Frame-neutral program fragments: any guest fragment that keeps ev and cur_cont
   (ClosedGlobalFrame.keeps_key under the neutral allow set) keeps the stack placement through
   its run, given the residual store obligation of the enclosing run. *)
Definition frame_neutral(p:prog 64):bool:=keeps_key(strlit "ev")neutral p && keeps_key(strlit "cur_cont")neutral p.
End Qze80.

Module Qze81.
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
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz18.
Import Qz63 Qz4f.
Import Parameters.
Import Qz2e1.
Local Opaque evaluate guest_table.
(* frame_mem_alloc moves frame_mem_ptr to a value at or below scratch_ptr and leaves every
   other global alone. *)
Theorem frame_alloc_cursor {F}(s t:state 64 F) fp sp val:code s=guest_table ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->
exists q,w2n q<=w2n sp /\globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Sp E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv) in P;rewrite Fp in P;injection P as <-.
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct(cmp_lower_false _ _ _ Test) as (avail & n & Diff & Narg & Enough).
destruct(subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim)) in High;rewrite Sp in High;injection High as <-.
cbn [eval set_var set_locals locals] in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(heap_next fp n)) by(unfold heap_next;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & Done).
destruct(cmp_lower_false _ _ _ Test2) as (z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z)) in High2;rewrite Sp in High2;injection High2 as <-.
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(arena_pointer_finish _ _ _ fp (heap_next fp n) _) in Done;
try solve[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as (_ & _ & G);exists(heap_next fp n);split;[exact Cap|].
cbn [globals set_locals];exact G.
Qed.
End Qze81.

Module Qze82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz1 Qz4e Qz8f Qz2ef Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The scratch pointer stays at or below a cap (the current continuation record) through any
   fragment whose code makes only lexical scratch releases: every release restores a mark read
   earlier in the same run, while the bound already held. This generalizes the depth-preparation
   argument (DepthWriterOrder/DepthObservedOrder) to any root, with the weaker invariant sp <= cap.
   frame_mem_alloc and frame_mem_release leave scratch_ptr alone. *)
Definition sp_unsafe(p:prog 64):bool:=match p with
|Call _ f args|DecCall _ _ f args _ =>nonlocal_release f args ||bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_release")
|_=>false end.
Example neutral_sp_safe:forallb(excluded_entry sp_unsafe neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition cap_observer(p:prog 64):bool:=match p with
|DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "scratch_mark") |_=>false end.
Example cap_observer_excluded:forallb(excluded_entry cap_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Cap.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=guest_table.
Hypothesis RootExcl:excludes_site sp_unsafe neutral root=true.
Hypothesis RootLive:check_live false root=true.
Hypothesis RootSafe:directly_safe root.
Lemma cap_release_arg(s:state 64 F) p args:reached root en p s ->calls_here p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros At Here;pose proof(excluded_reach sp_unsafe neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn [sp_unsafe] in Good;
apply Bool.orb_false_iff in Good as(G & _);unfold nonlocal_release in G;
rewrite(proj2(bool_decide_spec(strlit "scratch_release"=strlit "scratch_release"))eq_refl)in G;cbn in G;
apply Bool.negb_false_iff in G;
destruct args as[|x [|y tail]];try discriminate G;destruct x;try discriminate G;
match goal with k:varkind|-_=>destruct k end;try discriminate G;
unfold reads_local_mark in G;destruct(bool_decide _)eqn:Eq in G;try discriminate G;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
Lemma cap_no_frame_release(s:state 64 F) p args:reached root en p s ->calls_here p(strlit "frame_mem_release")args ->False.
Proof.
intros At Here;pose proof(excluded_reach sp_unsafe neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn [sp_unsafe] in Good;
apply Bool.orb_false_iff in Good as(_ & G);rewrite(proj2(bool_decide_spec(strlit "frame_mem_release"=strlit "mem_init" \/ strlit "frame_mem_release"=strlit "frame_mem_release"))(or_intror eq_refl))in G;discriminate G.
Qed.
Lemma cap_no_init(s:state 64 F) p args:reached root en p s ->calls_here p(strlit "mem_init")args ->False.
Proof.
intros At Here;pose proof(excluded_reach sp_unsafe neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn [sp_unsafe] in Good;
apply Bool.orb_false_iff in Good as(_ & G);rewrite(proj2(bool_decide_spec(strlit "mem_init"=strlit "mem_init" \/ strlit "mem_init"=strlit "frame_mem_release"))(or_introl eq_refl))in G;discriminate G.
Qed.
Variable cap lower:N.
Definition before_cap_marks:=forall st shape tail,
reached root en(DecCall mark_key shape(strlit "scratch_mark")[] tail)st ->lower<clock st ->scratch_order cap(globals st).
Hypothesis Prior:before_cap_marks.
Lemma cap_writer_order p s q u:reached root en p s ->enters_arena_writer p s q u ->global_post(scratch_order cap)lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & Enter & ->) r t Run Ok Low Ord.
pose proof(path_code _ _ Code _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold all_writer_exits in Ex;rewrite D in Ex;pose proof(writer_exit_sound _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(scratch_order_agrees cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold exception_fields in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k arena_fields)by(right;exact K).
exact(before_exception_sound 8 k _ (All k A) (set_locals ls(dec_clock s)) t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(cap_no_init s p args Site Here).
- apply(scratch_order_agrees cap(globals s));try exact Ord;
intros k [<-|[<-|[]]];refine (routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look (set_locals ls(dec_clock s)) t _ Cs Run);vm_compute;reflexivity.
- apply(scratch_order_agrees cap(globals s));try exact Ord;
intros k [<-|[<-|[]]];refine (routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look (set_locals ls(dec_clock s)) t _ Cs Run);vm_compute;reflexivity.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look)as(n & _ & N & ->).
destruct(scratch_sized_return n (set_locals ls(dec_clock s)) t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
destruct Ord as(fp & sp & Fg & Sg & O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as <-;rewrite Fg in Fp;injection Fp as <-;specialize(Room(proj1 O)).
exists fp,(scratch_base n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ Qz8f.release_lookup Look)as(w & -> & W & ->).
pose proof(cap_release_arg s p args Site Here)as ->.
destruct(released_checkpoint root en s p _ ls sh w Code RootLive Site Here Enter W)
as(st & shape & tail & Mark & Earlier & Frame & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp & sp & Fg & Sg & O);rewrite Sg in Saved;injection Saved as <-.
destruct(release_result _ _ _ s t sp v Look Run)as(G & _).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)frame_ptr_key=Some(ValWord fp));rewrite Frame;exact Fg|auto].
- assert(Dl:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dl Look)as(n & _ & Arg & ->).
destruct Ord as(fp & sp & Fg & Sg & O).
destruct(frame_alloc_cursor(set_locals ls(dec_clock s))t fp sp v Cs Fg Sg Run)as(q & Qle & G).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn;split;[reflexivity|split;[exact Sg|lia]].
- exfalso;exact(cap_no_frame_release s p args Site Here).
Qed.

Lemma cap_post x:reached root en(fst x)(snd x) ->directly_safe(fst x) ->global_post(scratch_order cap)lower(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(global_step_post arena_fields(scratch_order cap) _ lower p s (path_code _ _ Code _ _ Site) Safe _).
- intros g h Eq;apply scratch_order_agrees;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Safe)as[Child|Writer].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Child).
+ exact(cap_writer_order _ _ _ _ Site Writer).
Qed.
Lemma cap_child_post p s q u:reached root en p s ->directly_safe p ->child_run p s q u ->global_post(scratch_order cap)lower q u.
Proof.
intros Site Safe Edge;destruct(arena_child_class p s q u Edge(path_code _ _ Code _ _ Site)Safe)as[Child|W].
- exact(cap_post(q,u)(reached_child _ _ _ _ _ _ Site Edge) Child).
- exact(cap_writer_order _ _ _ _ Site W).
Qed.
Lemma cap_child_order p s q u:reached root en p s ->directly_safe p ->
scratch_order cap(globals s) ->child_run p s q u ->lower<=clock u ->scratch_order cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(cap_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(cap_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as[->| ->];exact I) Low Range).
- exact(cap_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(cap_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem cap_timed_observer_for (observe:prog 64->bool):
forallb(excluded_entry observe arena_family)(functions guestAst)=true ->scratch_order cap(globals en) ->forall p s,reached root en p s ->
observe p=true ->lower<=clock s ->scratch_order cap(globals s).
Proof.
intros Closed Init p s Path Mark Low.
assert(Track:(directly_safe p /\(lower<=clock s ->scratch_order cap(globals s))) \/excludes_site observe arena_family p=true).
{ clear Mark Low;induction Path.
- left;split;[exact RootSafe|auto].
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Quiet].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|intro L;apply(cap_child_order _ _ _ _ Path Safe (Range ltac:(pose proof(child_clock_bound _ _ _ _ H);lia)) H L)].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body observe arena_family Closed _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step observe arena_family Closed _ _ _ _ C H Quiet). }
destruct Track as[(_ & V)|X];[exact(V Low)|].
pose proof(excluded_reach _ _ Closed p s p s(path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
Theorem cap_timed_observer:scratch_order cap(globals en) ->forall p s,reached root en p s ->
cap_observer p=true ->lower<=clock s ->scratch_order cap(globals s).
Proof. exact(cap_timed_observer_for cap_observer cap_observer_excluded). Qed.
End Cap.
Theorem cap_reached_order {F} root(en s:state 64 F) cap p:code en=guest_table ->
excludes_site sp_unsafe neutral root=true ->check_live false root=true ->directly_safe root ->
scratch_order cap(globals en) ->reached root en p s ->cap_observer p=true ->scratch_order cap(globals s).
Proof.
intros C Ex Lv Sf Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(cap_timed_observer root en C Ex Lv Sf cap(clock s) _ Init p s At Seen (N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st) _ st _ Visit eq_refl eq_refl).
pose proof(path_clock_bound _ _ _ _ Visit);lia.
Qed.
Theorem cap_reached_observer_order {F} root(en s:state 64 F) cap p (observe:prog 64->bool):
forallb(excluded_entry observe arena_family)(functions guestAst)=true ->code en=guest_table ->
excludes_site sp_unsafe neutral root=true ->check_live false root=true ->directly_safe root ->
scratch_order cap(globals en) ->reached root en p s ->observe p=true ->scratch_order cap(globals s).
Proof.
intros Closed C Ex Lv Sf Init Path Mark.
refine(cap_timed_observer_for root en C Ex Lv Sf cap(clock s) _ observe Closed Init p s Path Mark (N.le_refl _)).
intros st sh tail Visit Earlier.
exact(cap_reached_order root en st cap _ C Ex Lv Sf Init Visit eq_refl).
Qed.
(* Run-level form: a run of such a root that resumes keeps fp <= sp <= cap. *)
Theorem cap_run {F} root(en t:state 64 F) cap r:code en=guest_table ->
excludes_site sp_unsafe neutral root=true ->check_live false root=true ->directly_safe root ->
scratch_order cap(globals en) ->evaluate(root,en)=(r,t) ->heap_resumes r ->scratch_order cap(globals t).
Proof.
intros C Ex Lv Sf Init Run Ok.
refine(cap_post root en C Ex Lv cap 0 _(root,en)(reached_root _ _)Sf r t Run Ok(N.le_0_l _)Init).
intros st sh tail Visit _;exact(cap_reached_order root en st cap _ C Ex Lv Sf Init Visit
ltac:(cbn [cap_observer];apply bool_decide_spec;reflexivity)).
Qed.
End Qze82.

Module Qze83.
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
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz18 Qz4a Qzd4 Qz304 Qzde Qzf2 Qz2c2 Qze76 Qz17a Qze77.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The frame stack with saved arena marks. Besides the links, every nested record keeps at +48
   and +56 the scratch and frame-memory marks taken in the parent before the child was opened:
   m56 <= m48 <= prev (the parent's record) and scratchStart <= m56. finish_child restores
   both pointers to these marks, which re-establishes fp <= sp <= cur_cont for the parent. The
   protected cells grow by [rec+48, rec+64) of every record. *)
Inductive marked_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| marked_base ev:w2n base+104<=w2n ev ->frame_record ev ->gas_cell s base 16=panSem.Word(n2w 0) ->marked_chain s base base ev
| marked_link rec ev parent prev kind m48 m56:w2n rec+104<=w2n ev ->frame_record ev ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->gas_cell s rec 48=panSem.Word m48 ->gas_cell s rec 56=panSem.Word m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n prev ->scratchStart<=w2n m56 ->
w2n ev+280<=w2n prev ->marked_chain s base prev parent ->marked_chain s base rec ev.
Definition marked_placement {F}(s:state 64 F) base oev ocont rec ev:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
marked_chain s base rec ev /\gas_cell s base 0=panSem.Word oev /\gas_cell s base 8=panSem.Word ocont.
Definition marked_cells(rec ev a:word 64):=stack_cells rec ev a \/(w2n rec+48<=w2n a<w2n rec+64).
Lemma marked_framed {F}(s:state 64 F) base rec ev:marked_chain s base rec ev ->framed_chain s base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH].
- exact(framed_base s base ev B R K).
- exact(framed_link s base rec ev parent prev kind B R P V K Nz Gap IH).
Qed.
Lemma marked_stack {F}(s:state 64 F) base oev ocont rec ev:marked_placement s base oev ocont rec ev ->stack_placement s base oev ocont rec ev.
Proof. intros(Ev & Cc & Ch & O0 & O8);exact(conj Ev(conj Cc(conj(marked_framed s base rec ev Ch)(conj O0 O8)))). Qed.
Lemma marked_keep {F}(s t:state 64 F) base rec ev:marked_chain s base rec ev ->
(forall a,marked_cells rec ev a ->memory t a=memory s a) ->marked_chain t base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH];intros Keep.
- apply(marked_base t base ev B R);unfold gas_cell in *;rewrite Keep;[exact K|].
left;left;rewrite(cell_offset base ev 16 R B ltac:(lia));lia.
- assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->gas_cell t rec k=gas_cell s rec k).
{ intros k Kk;unfold gas_cell;apply Keep;unfold marked_cells,stack_cells;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(marked_link t base rec ev parent prev kind m48 m56 B R);try(rewrite Cell by lia;assumption);try assumption.
apply IH;intros a[[In|Far]|In];apply Keep;left;right;destruct(framed_top s base prev parent(marked_framed s base prev parent Tail))as(Bp & _);lia.
Qed.
Lemma marked_placement_keep {F}(s t:state 64 F) base oev ocont rec ev:marked_placement s base oev ocont rec ev ->
(forall a,marked_cells rec ev a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->marked_placement t base oev ocont rec ev.
Proof.
intros(Ev & Cc & Chain & O0 & O8)Keep Et Ct.
pose proof(marked_framed s base rec ev Chain)as Fc.
destruct(framed_top s base rec ev Fc)as(B & R).
assert(Base:forall k,k<=16 ->gas_cell t base k=gas_cell s base k).
{ intros k Kk;unfold gas_cell;apply Keep;left;destruct(framed_base_above s base rec ev Fc)as[<-|Far].
- left;rewrite(cell_offset rec ev k R B ltac:(lia));lia.
- right;rewrite(base_offset s base rec ev k Fc ltac:(lia));lia. }
split;[rewrite Et;exact Ev|split;[rewrite Ct;exact Cc|split;[exact(marked_keep s t base rec ev Chain Keep)|]]].
rewrite !Base by lia;exact(conj O0 O8).
Qed.
Lemma placement_same_marked {F}(s t:state 64 F) base oev ocont rec ev:memory t=memory s ->globals t=globals s ->
marked_placement s base oev ocont rec ev ->marked_placement t base oev ocont rec ev.
Proof.
intros M G P;apply(marked_placement_keep s t base oev ocont rec ev P);[intros a _;rewrite M;reflexivity|rewrite G;reflexivity|rewrite G;reflexivity].
Qed.
(* Marked cells lie outside [rec+24, rec+48) and [rec+64, ev+280): below the frame or above it. *)
Lemma marked_cells_outside(rec ev a:word 64):w2n rec+104<=w2n ev ->marked_cells rec ev a ->w2n a<w2n ev \/w2n ev+280<=w2n a.
Proof. intros B[[In|Far]|In];lia. Qed.
End Qze83.

Module Qze84.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qz318 Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77 Qze78 Qze7a Qze79 Qze7d Qze7e Qze7f Qze80 Qze83 Qz1 Qz304.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Frame-neutral fragments keep the marked placement. The residual obligation now covers the
   marked cells and excludes the two saved-mark stores Store(cur_cont+48|56), which occur only in
   start_child and establish the marks. *)
Definition mark_store(p:prog 64):bool:=match p with
| panLang.Store(Op asm.Add[Var Global c;panLang.Const k])_=>bool_decide(c=strlit "cur_cont") && (bool_decide(k=n2w 48) || bool_decide(k=n2w 56))
| _=>false end.
Example neutral_no_mark_store:forallb(excluded_entry mark_store neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition residual_marked {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,marked_cells rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,marked_cells rec ev a ->a<>byte_align dst).
Lemma marked_full_site_misses {F}(u:state 64 F) dst_e val_e(rec ev dst:word 64) v(a:word 64):
good_locals size_good u ->empty_shaped u ->full_site dst_e val_e=true ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a dst(flatten v).
Proof.
unfold full_site;destruct(ev_offset dst_e)as[k|]eqn:O;[|discriminate];destruct(full_bound val_e)as[n|]eqn:Nb;[|discriminate].
intros W Em G Ev R B D V Where;apply N.leb_le in G.
rewrite(ev_offset_eval u dst_e k ev dst O Ev D).
pose proof(full_bound_length u val_e n v W Em Nb V)as Len.
apply(frame_words_miss ev a(w2n k)_ R);[lia|exact Where].
Qed.
Theorem marked_prog_placement {F} root(start s t:state 64 F) p r base oev ocont rec ev:
code start=guest_table ->checked_writes root=true ->reached root start p s ->
frame_neutral p=true ->decls_good size_good p=true ->excludes_site mark_store neutral p=true ->
good_locals size_good s ->empty_shaped s ->
marked_placement s base oev ocont rec ev ->residual_marked root start ->
evaluate(p,s)=(r,t) ->marked_placement t base oev ocont rec ev /\(forall a,marked_cells rec ev a ->memory t a=memory s a).
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res & Resb)Run.
destruct neutral_frame_globals as(Gev & Gcc);apply Bool.andb_true_iff in Fn as(Kev & Kcc).
pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Placed as(Ev & Cc & Chain & _);destruct(framed_top s base rec ev(marked_framed s base rec ev Chain))as(B & R).
assert(Glob:forall q u,reached p s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)).
{ intros q u Path;split;[rewrite(proj2(reached_keeps_key(strlit "ev")neutral Gev p s q u Cs Kev Path));exact Ev|
rewrite(proj2(reached_keeps_key(strlit "cur_cont")neutral Gcc p s q u Cs Kcc Path));exact Cc]. }
assert(Keep:forall a,marked_cells rec ev a ->memory t a=memory s a).
{ intros a Cell;refine(clocked_run_cell p s a 0 Cs _(p,s)(reached_root _ _)(reached_checked _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
+ intros e value u dst v Path _ D V;destruct(Glob _ _ Path)as(Eu & Cu).
destruct(full_site e value)eqn:G.
* destruct Em as(w & Gw & Sw).
assert(Es:empty_shaped u).
{ destruct(reached_global_shape p s _ u _ _ Path Gw)as(x & Gx & Sx);exists x;split;[exact Gx|congruence]. }
exact(marked_full_site_misses u e value rec ev dst v a(proj1(reached_good_locals size_good guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(marked_cells_outside rec ev a B Cell)).
* pose proof(excluded_reach mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v rec ev(reached_trans _ _ _ _ _ _ At Path)G NoMark Eu Cu R B D V a Cell).
+ intros e value u dst Path _ D;destruct(Glob _ _ Path)as(Eu & Cu).
exact(Resb e value u dst rec ev(reached_trans _ _ _ _ _ _ At Path)Eu Cu R B D a Cell). }
split;[|exact Keep].
apply(marked_placement_keep s t base oev ocont rec ev Placed Keep).
- exact(run_keeps_key(strlit "ev")neutral Gev(p,s)Cs Kev _ _ Run).
- exact(run_keeps_key(strlit "cur_cont")neutral Gcc(p,s)Cs Kcc _ _ Run).
Qed.
(* finish_child pop on the marked stack: the parent becomes current, and the popped record's
   saved marks are bounded by the parent's record. *)
Theorem marked_finish_pop {F}(u u1 u2:state 64 F) base oev ocont rec ev parent k:
marked_placement u base oev ocont rec ev ->has_word u(strlit "rec")rec ->has_word u(strlit "parent")parent ->
gas_cell u rec 0=panSem.Word parent ->gas_cell u rec 16=panSem.Word k ->k<>n2w 0 ->
evaluate(finish_pop_ev,u)=(None,u1) ->evaluate(finish_pop_cont,u1)=(None,u2) ->
exists prev m48 m56,marked_placement u2 base oev ocont prev parent /\w2n ev+280<=w2n prev /\
gas_cell u rec 48=panSem.Word m48 /\gas_cell u rec 56=panSem.Word m56 /\w2n m56<=w2n m48 /\w2n m48<=w2n prev /\scratchStart<=w2n m56 /\
memory u2=memory u.
Proof.
intros(Ev & Cc & Chain & O0 & O8)R P Saved K Nz E1 E2.
destruct Chain as[ev' B Rd K0|rec0 ev0 parent' prev kind' m48 m56 B Rd P0 V K' Nz' M48 M56 L1 L2 L3 Gap Tail].
{ rewrite K0 in K;injection K as <-;contradiction. }
rewrite Saved in P0;injection P0 as <-.
destruct(global_assign_effect _ _ _ _ E1)as(v1 & V1 & ->);cbn [eval] in V1;unfold has_word in P;rewrite P in V1;injection V1 as <-.
destruct(global_assign_effect _ _ _ _ E2)as(v2 & V2 & ->).
assert(Ru:has_word(set_global(strlit "ev")(ValWord parent)u)(strlit "rec")rec0)by exact R.
destruct(load_scalar_word _ _ _ _ (increment_eval _ _ _ (n2w 8) Ru) V2)as(w & -> & Mw).
change(gas_cell u rec0 8=panSem.Word w)in Mw;rewrite V in Mw;injection Mw as <-.
exists prev,m48,m56;split;[|repeat split;assumption||reflexivity].
refine(conj _(conj _(conj(marked_keep u(set_global(strlit "cur_cont")(ValWord prev)(set_global(strlit "ev")(ValWord parent)u))base prev parent Tail(fun _ _=>eq_refl))(conj O0 O8))));
cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qze84.

Module Qze85.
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
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2c4 Qz2b6.

Import Qz2c5 Qz55 Qz2c2 Qz18.
Import Qz81 Qz2c6.
Lemma returning_call_ticks {F} fn args p (s t:state 64 F) out:
evaluate(Seq(panLang.Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->clock s<>0.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body].
destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate].
intros E Z;rewrite Z in E;discriminate E.
Qed.
End Qze85.

Module Qze86.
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
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2c4 Qz2b6.

Import Qz2c5 Qz55 Qz2c2.
Import Qz2c6 Qz18.
Import Qz81 Qze85.
Definition resume_record_cells (rec:word 64)(a:word 64):=exists off,off<104 /\a=(rec+n2w off)%w.
(* A reach relation closed under the steps a fragment's proof takes: steps from non-call nodes,
   DecCall continuations, and entries into callees allowed by ok. reached root start is closed
   for any ok; a family-avoiding reach is closed when ok excludes the family. *)
Definition reach_closed {F}(R:prog 64->state 64 F->Prop)(ok:funname->bool):=forall p s q u,R p s ->child_run p s q u ->
(forall k sh f a tl,p=DecCall k sh f a tl ->q=tl \/ok f=true) ->(forall k f a,p=panLang.Call k f a ->ok f=true) ->R q u.
Lemma reached_closed {F} root(start:state 64 F) ok:reach_closed(reached root start)ok.
Proof. intros p s q u R E _ _;exact(reached_child _ _ _ _ _ _ R E). Qed.
Definition fs_ok(f:funname):bool:=bool_decide(f=strlit "frame_start").
Theorem fill_resume_record_frame_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok) fields (s t:state 64 F) rec ret :
R(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In (off,key) fields ->off<104 /\ exists w,has_word s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,
R(function_body guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
stored_fields fields s entry rec /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\ evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
revert s;induction fields as [|[off key] rest IH];intros s Path M Rec Keys E;pose proof(proj1 M) as C.
- destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & L & Call & End).
assert(Fn:FLOOKUP guest_table (strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by (vm_compute;reflexivity).
assert(Tick:clock s<>0) by exact(returning_call_ticks _ _ _ _ _ _ E).
pose proof L as Lookup; unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[refine(Cl _ _ _ _(Cl _ _ _ _ Path(seq_left_run _ _ _)ltac:(intros;discriminate)ltac:(intros;discriminate))(called_run _ _ _ _ _ _ One _)ltac:(intros;discriminate)ltac:(intros k f a Eq;injection Eq as _ <- _;apply bool_decide_spec;reflexivity));exists [];auto|];split;[exact M|];split;[reflexivity|split;[intros slot H;reflexivity|split;[intros;reflexivity|auto]]].
- destruct(Keys off key (or_introl eq_refl)) as (Bound & w & W).
destruct(return_after_store _ _ _ _ _ _ E) as (u & Put & Tail).
destruct(stored_word s u _ (Var Local key) _ w (gas_address_eval _ _ _ _ Rec) W Put) as (_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
destruct(IH u (Cl _ _ _ _ Path (seq_right_run _ _ _ _ Put) ltac:(intros;discriminate) ltac:(intros;discriminate)) (mapped_preserved _ _ _ _ Put M) ltac:(rewrite Gu;exact Rec))
as (entry & last & out & At & Code & Cur & Fields & Upper & Start & End).
+ intros i k H;destruct(Keys i k (or_intror H)) as (Rb & x & X);split;[exact Rb|exists x;unfold has_word;rewrite Lu;exact X].
+ exact Tail.
+ exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split].
{intros slot S;specialize(Fields slot S);cbn [saved_key];destruct(saved_key rest slot) as [k|] eqn:Which.
* intros v V;apply Fields;unfold has_word;rewrite Lu;exact V.
* destruct(N.eqb_spec off slot) as [->|Diff].
-- intros v V;rewrite Fields;unfold has_word in V,W;rewrite V in W;injection W as <-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert (D:104<dimword 64) by (vm_compute;reflexivity);apply (proj1(offset_equal rec slot off ltac:(lia) ltac:(lia))) in Eq;congruence. }
split;[|auto].
intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
Qed.
Theorem fill_resume_record_frame {F} root (start:state 64 F) fields (s t:state 64 F) rec ret :
reached root start(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In (off,key) fields ->off<104 /\ exists w,has_word s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,
reached root start(function_body guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
stored_fields fields s entry rec /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\ evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof. exact(fill_resume_record_frame_R(reached root start)(reached_closed root start fs_ok)fields s t rec ret). Qed.
Theorem resume_record_frame {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall off,has_word s(strlit "out_start")off ->gas_cell entry rec 72=panSem.Word off) /\
(forall size,has_word s(strlit "out_size")size ->gas_cell entry rec 80=panSem.Word size) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume resume_fields)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity. }
destruct(fill_resume_record_frame root start resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|exact(conj Upper(conj Body End))]];intros x X.
- apply(Fields 72 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- apply(Fields 80 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qze86.

Module Qze87.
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
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2c4 Qz2b6.

Import Qz2c5 Qz55 Qz2c2.
Import Qz2c6 Qz18.
Import Qz81 Qze85.
Import Qze86.
(* resume_record_frame with the saved marks at +48/+56 and the untouched link cells. *)
Theorem resume_record_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok)(s t:state 64 F) rec ret:
R after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,R(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "child_mem_mark")m ->gas_cell entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume resume_fields)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|exact(conj Upper(conj Body End))]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 56 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem resume_record_marks {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "child_mem_mark")m ->gas_cell entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof. exact(resume_record_marks_R(reached root start)(reached_closed root start fs_ok)s t rec ret). Qed.
End Qze87.

Module Qze88.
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
Import Qz3a0 Qz2b5 Qzf3 Qz2c5 Qz18 Qz4e8 Qz610 Qzf2 Qz2ec Qz17c Qz3e4 Qz55.
Import Qz81 Qze1 Qz17a Qze74 Qz88c Qze75.
Import Qze3 Qz17b Qzde Qze76 Qze77 Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qze82 Qz60f Qz6b4 Qz2c2 Qz458 Qz456 Qz319 Qz2df Qz45c Qz318.
Import alignment.
Import Parameters.
(* start_child as a frame-stack transition: from a placed frame (rec0, ev0) with the scratch
   pointer at or below rec0, a returning start_child pushes a new record rec and child frame and
   ends placed at (rec, child) with the scratch pointer at or below rec. The neutral prelude and
   resume code keep the placement under the run's residual store obligation; frame_open is the
   push. The message conditions of frame_open are taken at the open site. *)


Example start_child_fragments:
frame_neutral child_prelude=true /\decls_good size_good child_prelude=true /\excludes_site sp_unsafe neutral child_prelude=true /\
check_live false child_prelude=true /\
frame_neutral after_open=true /\decls_good size_good after_open=true /\excludes_site sp_unsafe neutral after_open=true /\
check_live false after_open=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prelude_direct:directly_safe child_prelude.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma after_open_direct:directly_safe after_open.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.


Definition empty_allow(f:funname):bool:=neutral f && negb(bool_decide(f=strlit "evm_init")).
Example empty_closed:List.forallb(Qz17c.entry_ok(strlit "evm_empty")empty_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_empty:keeps_key(strlit "evm_empty")empty_allow child_prelude=true.
Proof. vm_compute;reflexivity. Qed.
End Qze88.

Module Qze89.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qze1 Qz17b.
Open Scope N_scope.
Import Qz5 Qz81 Qze1 Qz17b.
Open Scope N_scope.
Import Qzc14 Qze78 Qze79.
Open Scope N_scope.
(* Fragments that never end in an EvmErr exception: no Raise EvmErr, and every callee is in a
   set of functions whose bodies satisfy the same check. *)
Definition evm_tag:mlstring:=strlit "EvmErr".
Fixpoint evm_free(allow:funname->bool)(p:prog 64):bool:=match p with
| Raise e _=>negb(bool_decide(e=evm_tag))
| Dec _ _ _ b|While _ b=>evm_free allow b
| DecCall _ _ f _ b=>allow f && evm_free allow b
| Seq a b|If _ a b=>evm_free allow a && evm_free allow b
| Call c f _=>allow f && match c with Some(_,Some(_,(_,b)))=>evm_free allow b | _=>true end
| _=>true end.
Fixpoint raises_evm(p:prog 64):bool:=match p with
| Raise e _=>bool_decide(e=evm_tag)
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>raises_evm b
| Seq a b|If _ a b=>raises_evm a || raises_evm b
| Call(Some(_,Some(_,(_,b)))) _ _=>raises_evm b
| _=>false end.
Definition evm_risky:list funname:=map strlit
["check_gas"; "charge_gas"; "charge_state_gas"; "stack_pop"; "stack_push"; "stack_push_word"; "stack_push_bool";
"charge_with_memory"; "require_not_static"; "op_add"; "op_mul"; "op_sub"; "op_div"; "op_sdiv"; "op_mod";
"op_smod"; "op_addmod"; "op_mulmod"; "op_exp"; "op_signextend"; "op_lt"; "op_gt"; "op_slt"; "op_sgt"; "op_eq";
"op_iszero"; "op_and"; "op_or"; "op_xor"; "op_not"; "op_byte"; "op_shl"; "op_shr"; "op_sar"; "op_clz";
"op_keccak"; "op_jump"; "op_jumpi"; "op_pc"; "op_gas"; "op_jumpdest"; "op_mstore"; "op_mstore8"; "op_mload";
"op_msize"; "op_mcopy"; "op_pop"; "op_push"; "op_dup"; "op_swap"; "decode_single"; "op_dupn"; "op_swapn";
"op_exchange"; "op_log"; "op_sload"; "op_sstore"; "op_tload"; "op_tstore"; "op_address"; "op_balance";
"op_origin"; "op_caller"; "op_callvalue"; "op_calldataload"; "op_calldatasize"; "copy_from_buffer";
"op_calldatacopy"; "op_codesize"; "op_codecopy"; "op_gasprice"; "op_extcodesize"; "op_extcodecopy";
"op_returndatasize"; "op_returndatacopy"; "op_extcodehash"; "op_selfbalance"; "op_basefee"; "op_blobhash";
"op_blobbasefee"; "op_blockhash"; "op_coinbase"; "op_timestamp"; "op_number"; "op_gaslimit"; "op_chainid";
"op_prevrandao"; "op_slotnum"; "op_return"; "op_revert"; "op_selfdestruct"; "set_delegation";
"prepare_dispatch"; "op_dispatch"; "frame_prologue"; "frame_start"; "finish_child"; "run_frames";
"start_child"; "depth0_prepare"; "process_message"; "create_finish"; "process_create_message";
"generic_create"; "op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall";
"op_staticcall"; "process_message_call"; "pre_p256verify"; "pre_alt_bn128_add"; "pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check"; "pre_bls_g1_add"; "pre_bls_g1_msm"; "pre_bls_g2_add"; "pre_bls_g2_msm";
"pre_bls_pairing"; "pre_bls_map_fp_to_g1"; "pre_bls_map_fp2_to_g2"; "pre_kzg_point_evaluation"; "pre_identity";
"pre_sha256"; "pre_ecrecover"; "pre_ripemd160"; "pre_blake2f"; "pre_modexp"; "run_precompile";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "process_transaction";
"process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3";
"attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition evm_quiet_fn(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))evm_risky).
Example evm_quiet_table:forallb(fun d=>negb(evm_quiet_fn(fst d)) || evm_free evm_quiet_fn(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma quiet_callee {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->evm_quiet_fn f=true ->
evm_free evm_quiet_fn b=true.
Proof.
intros C(vs & _ & L & _)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof evm_quiet_table as All;rewrite forallb_forall in All.
pose proof(All _(Qze79.guest_table_in f _ T))as Ok;cbn [fst snd] in Ok;rewrite A in Ok;exact Ok.
Qed.
Theorem evm_free_sound {F}(x:prog 64*state 64 F):code(snd x)=guest_table ->evm_free evm_quiet_fn(fst x)=true ->
forall r t,evaluate x=(r,t) ->forall v,r<>Some(Exception evm_tag v).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs K r t E w ->.
assert(Desc:forall q u,child_run p st q u ->evm_free evm_quiet_fn q=true ->forall x v,evaluate(q,u)<>(Some(Exception evm_tag x),v)).
{ intros q u Step Kq x v Ev;exact(IH(q,u)(child_decreases _ _ _ _ Step)(path_code _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))Kq _ _ Ev x eq_refl). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [evm_free] in K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
- destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as -> _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as -> _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E)|exact(Desc _ _ Step K2 _ _ E)].
- destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:v<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;try discriminate E;
try solve[exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ _ E)];
injection E;intros;subst;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B).
+ exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ _ E).
- apply Bool.andb_true_iff in K as(Kf & Kh).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(quiet_callee st f l b ls sh Cs Entry Kf)as Kb.
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
destruct o as[[dst h]|].
+ destruct h as[[label[binding body]]|].
* destruct(bool_decide(tag=label))eqn:Tag.
-- apply bool_decide_spec in Tag;subst label.
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)Kh _ _ E).
-- injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
* injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
+ injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
- apply Bool.andb_true_iff in K as(Kf & Kq).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(quiet_callee st f l b ls rsh Cs Entry Kf)as Kb.
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val|tag exn|]|];try discriminate E.
+ destruct(_ && _)%bool eqn:Shp;[|discriminate E];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as -> _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Kq _ _ Tail).
+ injection E as Et _;subst tag;exact(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)Kb _ _ B).
- destruct(FLOOKUP(eshapes st)eid),(eval st e);try discriminate E;destruct(_ && _)%bool;[|discriminate E].
injection E as Eq _;subst eid;rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in K;discriminate K.
Qed.
End Qze89.

Module Qze8a.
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
Import Qz148.
Import Qz81 Qz8f Qz467 Qz3e4 Qz17c Qz2dd Qz2dc Qz2b5 Qz55 Qz2c5 Qz18.
Definition start_guard_parts:=(match function_body guestFn_start_child with Dec _ _ _ (Seq a(Seq b(Seq c _)))=>(a,b,c)|_=>(panLang.Skip,panLang.Skip,panLang.Skip) end).


Definition start_setup(p:prog 64):=no_body_return p && keeps_key(strlit "ev")leaves_active p &&keeps_key(strlit "cur_cont")leaves_active p &&frame_slot(strlit "cm")p &&frame_slot(strlit "kind")p.
Example start_setup_checked:let '(a,b,c):=start_guard_parts in start_setup a=true /\start_setup c=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition start_bindings {F} (s:state 64 F) parent prev msg kind:=
code s=guest_table /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\has_word s(strlit "cm")msg /\has_word s(strlit "kind")kind.
Lemma advance_start_setup {F} p q (s t:state 64 F) ret parent prev msg kind:start_setup p=true ->
start_bindings s parent prev msg kind ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\start_bindings u parent prev msg kind /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
unfold start_setup;rewrite !andb_true_iff;intros ((((Flow & E) & R) & M) & K) (Cs & Ev & Rec & Msg & Kind) Run.
destruct(seq_return_after p q s t ret (no_body_return_sound _ Flow) Run) as (u & Pre & Body).
exists u;split;[exact Pre|];split;[|exact Body];unfold start_bindings,has_word;rewrite(evaluate_code_invariant _ _ _ _ Pre),
(run_keeps_key _ _ (proj1 active_writer_table)(p,s) Cs E _ _ Pre),(run_keeps_key _ _ (proj2 active_writer_table)(p,s) Cs R _ _ Pre),
(frame_slot_sound _ _ M _ _ _ Pre I),(frame_slot_sound _ _ K _ _ _ Pre I);auto.
Qed.
End Qze8a.

Module Qze8b.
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

Import Qz47a Qz2df.
Import Qz481 Qz480 Qze8a.
Definition quiet_name {F} f:=forall vs p ls rt,lookup_code (a:=64) guest_table f vs=Some(p,(ls,rt)) ->@evm_quiet F p.
Local Opaque guest_table.
Lemma named_quiet_decl {F} allow f d: @quiet_environment F allow ->
FLOOKUP guest_table f=Some(fn_params d,(function_body d,One)) ->check_quiet allow(function_body d)=true ->@quiet_name F f.
Proof.
intros Env D Check vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(check_quiet_sound _ Env _ Check).
Qed.
Local Transparent guest_table.
Definition quiet_names names (f:mlstring):=existsb(fun k=>bool_decide(f=k))names.
Lemma quiet_name_env {F} names:(forall f,List.In f names ->@quiet_name F f) ->@quiet_environment F(quiet_names names).
Proof.
intros H f vs p ls rt Flag L;unfold quiet_names in Flag;apply existsb_exists in Flag as(k & In & Eq);apply bool_decide_spec in Eq;subst;exact(H _ In _ _ _ _ L).
Qed.
Definition basic_names:=map strlit ["state_snapshot";"refill_frame_state_gas";"frame_halt"].
Lemma basic_quiet {F}:@quiet_environment F(quiet_names basic_names).
Proof.
apply quiet_name_env;intros f In;destruct In as[<-|[<-|[<-|[]]]].
- apply(named_quiet_decl (fun _=>false) _ guestFn_state_snapshot);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(named_quiet_decl (fun _=>false) _ guestFn_refill_frame_state_gas);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(named_quiet_decl (fun _=>false) _ guestFn_frame_halt);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Lemma frame_exception_quiet {F}:@quiet_name F(strlit "frame_exception").
Proof. apply(named_quiet_decl _ _ guestFn_frame_exception basic_quiet);vm_compute;reflexivity. Qed.
Lemma frame_start_quiet {F}:@quiet_name F(strlit "frame_start").
Proof.
apply(named_quiet_decl (quiet_names [strlit "frame_exception"]) _ guestFn_frame_start);[|vm_compute;reflexivity|vm_compute;reflexivity].
apply quiet_name_env;intros f [<-|[]];exact frame_exception_quiet.
Qed.
Lemma after_open_quiet {F}:@evm_quiet F after_open.
Proof.
apply(check_quiet_sound (quiet_names [strlit "frame_start";strlit "state_snapshot"]));[|vm_compute;reflexivity].
apply quiet_name_env;intros f [<-|[<-|[]]];[exact frame_start_quiet|].
intros vs p ls rt L;exact(basic_quiet (strlit "state_snapshot") _ _ _ _ eq_refl L).
Qed.
End Qze8b.

Module LowCells.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz81 Qz17a Qze1 Qz17b Qz17c Qz318 Qze74 Qze3 Qz4a Qzd4 Qzde Qze76 Qze77 Qze78 Qze7a Qze79 Qze7d Qze7e Qze7f Qze80 Qze83 Qze84 Qz1 Qz304.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Low cells: a set of words below scratchStart (for the receipt record, the protected bo+off
   word) kept through the process run. Frame-geometry stores miss them; every other store
   except the two saved-mark stores must miss them (residual_low, explicit). *)
Section Low.
Variable low:word 64->Prop.
Hypothesis Low:forall a,low a ->w2n a<scratchStart.
Definition residual_low {F} root(start:state 64 F):=
(forall dst_e val_e u dst v,reached root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Definition low_kept {F}(t s:state 64 F):=forall a,low a ->memory t a=memory s a.
Theorem frag_low {F} root(start s t:state 64 F) p r base oev ocont rec ev:
code start=guest_table ->checked_writes root=true ->reached root start p s ->
frame_neutral p=true ->decls_good size_good p=true ->excludes_site mark_store neutral p=true ->
good_locals size_good s ->empty_shaped s ->marked_placement s base oev ocont rec ev ->residual_low root start ->
evaluate(p,s)=(r,t) ->low_kept t s.
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res & Resb)Run a La.
destruct neutral_frame_globals as(Gev & Gcc);apply Bool.andb_true_iff in Fn as(Kev & _).
pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Placed as(Ev & _ & Chain & _);destruct(framed_top s base rec ev(marked_framed s base rec ev Chain))as(B & R).
destruct(frame_record_room ev R)as(_ & Lo).
assert(Below:w2n a<w2n ev)by(pose proof(Low a La)as Hl;unfold scratchStart in *;lia).
refine(clocked_run_cell p s a 0 Cs _(p,s)(reached_root _ _)(reached_checked _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
- intros e value u dst v Path _ D V.
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))
by(rewrite(proj2(reached_keeps_key(strlit "ev")neutral Gev p s _ u Cs Kev Path));exact Ev).
destruct(full_site e value)eqn:G.
+ destruct Em as(w & Gw & Sw).
assert(Es:empty_shaped u).
{ destruct(reached_global_shape p s _ u _ _ Path Gw)as(x & Gx & Sx);exists x;split;[exact Gx|congruence]. }
exact(marked_full_site_misses u e value rec ev dst v a(proj1(reached_good_locals size_good guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(or_introl Below)).
+ pose proof(excluded_reach mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v(reached_trans _ _ _ _ _ _ At Path)G NoMark D V a La).
- intros e value u dst Path _ D;exact(Resb e value u dst(reached_trans _ _ _ _ _ _ At Path)D a La).
Qed.
End Low.
End LowCells.

Module Qze8d.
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
Import Qz622.
Import Qza0 Qz42.
Import Qzbcd Qz362.
Theorem separate_zero_block {F} d p:zero_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [zero_lane single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.

Lemma separate_zero_loop {F} dst size addr full d p:
zero_block d p ->chunk_checked(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/ w2n dst+size<=w2n addr) ->
@bounded_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t (x & Bound & Cur & D) E.
pose proof(chunk_segment (strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur) as End.
rewrite E in End;exists(chunk_end x size d);split;[apply chunk_end_le,Bound|split;[exact(proj2 End eq_refl)|]].
unfold has_word;rewrite(while_keeps_slot _ _ _ (zero_keeps_slot d p Shape Ordinary) s t None E Logic.I);exact D. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(separate_zero_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.

Theorem memzero_separate_range {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/ w2n dst+size<=w2n addr) ->table_writes_separate(function_body guestFn_memzero)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") zero_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(bounded_tail dst size addr).
2:{ apply bounded_tail;[|apply bounded_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(separate_zero_loop dst size addr true 8)|apply(separate_zero_loop dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply bounded_if,bounded_seq.
all:first [apply(separate_zero_loop dst size addr true 32)|apply(separate_zero_loop dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qze8d.

Module Qze8e.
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
Import Qze3 Qz17b Qzde Qze76 Qze77 Qze78 Qze79 Qze7d Qze7e Qze7f Qze80 Qze82 Qz60f Qz6b4 Qz2c2 Qz458 Qz456 Qz319 Qz2df Qz45c Qz318 Qze83 Qze84 Qze87 Qze88 Qz2c4 Qze89 Qze8b Qz481 Qz31e.
Import Parameters.
Import alignment.
Import LowCells Qz17a Qze8d Qz622 Qz318.
Import list.
Import alist.
Open Scope N_scope.
(* Writer families. A run's stores split into those reached without entering a family call,
   and those inside the run of a reached family call. A family summary (all stores of the call
   miss a given address under a region premise at the call site) then discharges the second
   kind, so residual_low and residual_marked reduce to the stores outside family calls plus
   the region premises at the family call sites. *)
Section Family.
Context {F:Type}(W:funname->bool).
(* An entry edge: the target is the callee body, not the caller's continuation or handler (a
   continuation equal to the callee body is treated as not entering). *)
Definition entry_edge(p q:prog 64):Prop:=match p with DecCall _ _ _ _ tl=>q<>tl
|panLang.Call(Some(_,Some(_,(_,h))))_ _=>q<>h |_=>True end.
Definition enters_family(p:prog 64)(s:state 64 F)(q:prog 64)(u:state 64 F):=exists f args ls rt,
W f=true /\calls_here p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s) /\entry_edge p q.
Inductive reached_av(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|av_root:reached_av root start root start
|av_child p s q u:reached_av root start p s ->child_run p s q u ->~enters_family p s q u ->reached_av root start q u.
Definition family_call root(start:state 64 F)(q:prog 64)(e:state 64 F):=exists p s f args ls rt,
reached_av root start p s /\W f=true /\calls_here p f args /\entry_call s f args q ls rt /\e=set_locals ls(dec_clock s).
Lemma av_reached root(start:state 64 F) p s:reached_av root start p s ->reached root start p s.
Proof. induction 1;[apply reached_root|eapply reached_child;eassumption]. Qed.
(* Steps that never enter a family call. *)
Lemma av_step_nc root(start:state 64 F) p s q u:reached_av root start p s ->child_run p s q u ->(forall f a,~calls_here p f a) ->reached_av root start q u.
Proof. intros A E N;apply(av_child _ _ _ _ _ _ A E);intros(f & a & _ & _ & _ & H & _);exact(N f a H). Qed.
Lemma av_step_call root(start:state 64 F) p s q u f a:reached_av root start p s ->child_run p s q u ->calls_here p f a ->W f=false ->reached_av root start q u.
Proof.
intros A E Here Wf;apply(av_child _ _ _ _ _ _ A E);intros(g & b & _ & _ & Wg & H & _).
destruct p;cbn [calls_here] in Here,H;try contradiction;destruct Here as[-> _];destruct H as[<- _];rewrite Wf in Wg;discriminate Wg.
Qed.
Lemma av_step_cont root(start:state 64 F) k sh f a tl s u:reached_av root start(DecCall k sh f a tl)s ->child_run(DecCall k sh f a tl)s tl u ->reached_av root start tl u.
Proof. intros A E;apply(av_child _ _ _ _ _ _ A E);intros(g & b & _ & _ & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Theorem family_split root(start:state 64 F) q u:reached root start q u ->
reached_av root start q u \/exists body e,family_call root start body e /\reached body e q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply av_root.
- destruct IH as[Av|(body & e & Call & In)].
+ destruct(classic(enters_family p s q u))as[(f & args & ls & rt & Wf & Here & Entry & -> & _)|Not].
* right;exists q,(set_locals ls(dec_clock s));split;[exists p,s,f,args,ls,rt;auto 7|apply reached_root].
* left;exact(av_child _ _ _ _ _ _ Av Edge Not).
+ right;exists body,e;split;[exact Call|exact(reached_child _ _ _ _ _ _ In Edge)].
Qed.
(* residual_low from the stores outside family calls and the family summaries *)
Definition residual_low_av(low:word 64->Prop) root(start:state 64 F):=
(forall dst_e val_e u dst v,reached_av root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached_av root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Theorem family_residual_low low root(start:state 64 F):residual_low_av low root start ->
(forall body e,family_call root start body e ->forall a,low a ->table_writes_separate body e a) ->
residual_low low root start.
Proof.
intros(Av & Avb)Sum;split.
- intros dst_e val_e u dst v R Fs Ms D V a La.
destruct(family_split _ _ _ _ R)as[A|(body & e & Call & In)];[exact(Av _ _ _ _ _ A Fs Ms D V a La)|].
exact(proj1(Sum body e Call a La)_ _ _ _ _ In D V).
- intros dst_e val_e u dst R D a La.
destruct(family_split _ _ _ _ R)as[A|(body & e & Call & In)];[exact(Avb _ _ _ _ A D a La)|].
exact(proj2(Sum body e Call a La)_ _ _ _ In D).
Qed.
(* residual_marked likewise; ev and cur_cont at a store inside a family call are those of
   the call site (family functions are neutral). *)
Definition residual_marked_av root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached_av root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,marked_cells rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached_av root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,marked_cells rec ev a ->a<>byte_align dst).
Theorem family_residual_marked root(start:state 64 F):code start=guest_table ->(forall f,W f=true ->neutral f=true) ->
residual_marked_av root start ->
(forall p s f args q ls rt,reached_av root start p s ->W f=true ->calls_here p f args ->entry_call s f args q ls rt ->
forall rec ev a,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->marked_cells rec ev a ->table_writes_separate q(set_locals ls(dec_clock s))a) ->
residual_marked root start.
Proof.
intros C0 Nw(Av & Avb)Sum;split.
- intros dst_e val_e u dst v rec ev R Fs Ms Ev Cc Fr B D V a Ma.
destruct(family_split _ _ _ _ R)as[A|(body & e & (p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->) & In)];
[exact(Av _ _ _ _ _ _ _ A Fs Ms Ev Cc Fr B D V a Ma)|].
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ Ap))as Cs.
destruct(neutral_reached_globals s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge & Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj1(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ _ In D V).
- intros dst_e val_e u dst rec ev R Ev Cc Fr B D a Ma.
destruct(family_split _ _ _ _ R)as[A|(body & e & (p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->) & In)];
[exact(Avb _ _ _ _ _ _ A Ev Cc Fr B D a Ma)|].
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ Ap))as Cs.
destruct(neutral_reached_globals s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge & Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj2(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ In D).
Qed.
End Family.

(* Transfer lemmas. *)
Section Transfer.
Context {F:Type}(W:funname->bool).
Lemma av_trans root(start:state 64 F) p s q u:reached_av W root start p s ->reached_av W p s q u ->reached_av W root start q u.
Proof. intros A B;induction B;[exact A|eapply av_child;eassumption]. Qed.
Definition w_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>W f|_=>false end.


(* A fragment reached outside family calls whose reach never enters a family call inherits the
   full residual obligations from the avoiding ones. *)




Lemma residual_marked_av_at root(start:state 64 F) p s:residual_marked_av W root start ->reached_av W root start p s ->residual_marked_av W p s.
Proof.
intros(Av & Avb)Rp;split.
- intros dst_e val_e u dst v rec ev R;exact(Av _ _ _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst rec ev R;exact(Avb _ _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
Qed.
Lemma residual_low_av_at low root(start:state 64 F) p s:residual_low_av W low root start ->reached_av W root start p s ->residual_low_av W low p s.
Proof.
intros(Av & Avb)Rp;split.
- intros dst_e val_e u dst v R;exact(Av _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst R;exact(Avb _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
Qed.


End Transfer.
End Qze8e.

Module Qze8f.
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
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz55 Qz56 Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qze69 Qz173 Qz2c.
Import Qze6a Qze68 Qz60c Qz5f3 Qz73 Qz4f5 Qze8e.
(* Reached-site form of the checked effect framework: if the root passes the effect check, the
   invariant holds at every node reached from the root without entering a boundary function or an
   arithmetic reader (in particular at every boundary call site), not only at the end of the run. *)
Definition eff_B(boundary:funname->bool)(f:funname):bool:=boundary f||arithmetic_reader 5 f.
Local Opaque arithmetic_reader guest_table guestAst evaluate.
Section effect_sites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis M:mapped start.
Definition Lift(x:state 64 F):=exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u.
Lemma lift_same(x y:state 64 F):memory_globals y=memory_globals x ->Lift x ->Lift y.
Proof. intros E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. Qed.
Lemma lift_get(x:state 64 F):memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x.
Proof. intros D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. Qed.
Lemma lift_start:P start ->Lift start.
Proof. intro Ps;exists start;repeat split;assumption. Qed.
Lemma lift_invocation n site f args:writes_or_reads(effect_function boundary n)f=true ->calls_here site f args ->
preserves_invocation root start Lift site f args.
Proof using Type*.
intros Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
- destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(lift_same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
- assert(Px:P x)by(apply lift_get;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(checked_function_invocation root start P transfer boundary writers M n site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma lift_phrase n p:checked_effects(effect_function boundary n)p=true ->preserves_phrase root start Lift p.
Proof using Type*.
intro Check;refine(invariant_check_sound root start Lift lift_same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(lift_same x t);[exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Pass x t r(path_code _ _(proj1 M)_ _ At)E)|exact L].
- intros site f args Allowed Here;exact(lift_invocation n site f args Allowed Here).
Qed.
Definition RO(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader 5)p.
Definition ck(n:nat)(q:prog 64):=checked_effects(effect_function boundary n)q=true \/RO q=true.
Lemma no_enter_call kind f args(s:state 64 F) body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->
(match kind with Some(_,Some _)=>False |_=>True end) ->enters_family(eff_B boundary)(panLang.Call kind f args)s body(set_locals ls(dec_clock s)).
Proof.
intros Bf En K;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|]]]].
destruct kind as[[d[h|]]|];cbn;[contradiction|exact Logic.I|exact Logic.I].
Qed.
Lemma no_enter_bound key sh f args q(s:state 64 F) body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->body<>q ->
enters_family(eff_B boundary)(DecCall key sh f args q)s body(set_locals ls(dec_clock s)).
Proof. intros Bf En N;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|exact N]]]]. Qed.
Lemma ro_step p(s:state 64 F) q u:RO p=true ->child_run p s q u ->~enters_family(eff_B boundary)p s q u ->code s=guest_table ->
Lift s ->RO q=true /\Lift u.
Proof using Type*.
intros Ro Edge NE C L;unfold RO in *;destruct Edge;cbn[arithmetic_read_only]in Ro;repeat rewrite andb_true_iff in Ro.
- split;[exact Ro|exact(lift_same _ _ eq_refl L)].
- split;[tauto|exact L].
- split;[tauto|].
apply(lift_same s u);[exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p(proj1 Ro)s u None C H)|exact L].
- split;[destruct(negb _);tauto|exact L].
- exfalso;apply NE;destruct kind as[[[[[] k]|][h|]]|];cbn[arithmetic_read_only]in Ro;
(lazymatch type of Ro with false=true=>discriminate Ro |_=>idtac end);
(apply(no_enter_call _ f args s body ls rt);[unfold eff_B;rewrite Ro;apply orb_true_r|exact H|exact Logic.I]).
- destruct(classic(body=q))as[->|N];[split;[tauto|exact(lift_same _ _ eq_refl L)]|].
exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;apply orb_true_iff;right;tauto|exact H|exact N].
- split;[exact Ro|exact(lift_same _ _ eq_refl L)].
- split;[cbn[arithmetic_read_only];exact Ro|].
apply(lift_same s u);[|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Ro(dec_clock s)u r C H2).
- destruct dst as[[[] k]|];cbn[arithmetic_read_only]in Ro;discriminate Ro.
- split;[tauto|].
destruct H as(vs & A & Look & _);rewrite C in Look.
apply(lift_same s _);[|exact L].
exact(arithmetic_reader_sound 5 f(proj1 Ro)vs body ls rt Look(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma ck_step n p(s:state 64 F) q u:checked_effects(effect_function boundary n)p=true ->RO p=false ->child_run p s q u ->
~enters_family(eff_B boundary)p s q u ->reached root start p s ->Lift s ->(exists m,ck m q) /\Lift u.
Proof using Type*.
intros Ck Ro Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold checked_effects in Ck;unfold RO in Ro;destruct Edge;cbn[invariant_check]in Ck;rewrite Ro in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(lift_phrase n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck |_=>idtac end);apply andb_true_iff in Ck as(_ & Wo).
unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_call(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_call(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(lift_same _ _ eq_refl L)]|].
destruct Ck as(Wo & _);unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(byte_flow_sound p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(lift_phrase n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(lift_same _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(lift_same u _ eq_refl(lift_invocation n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem effect_sites q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift x /\exists n,ck n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(lift_start Ps)|exact Ck0].
- destruct IH as(L & n & Ck).
pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+ destruct(ro_step p s q u Ro Edge NE C L)as(Rq & Lu);split;[exact Lu|exists n;right;exact Rq].
+ destruct Ck as[Ck|Ck];[|congruence].
destruct(ck_step n p s q u Ck Ro Edge NE At L)as(Cq & Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites_P q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply lift_get;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(effect_sites q x Ck0 Ps R))].
Qed.
End effect_sites.
End Qze8f.

Module PlacedSites.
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
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qz4f5 Qze8f Qze8e.
Local Opaque guest_table guestAst evaluate dispatcher arithmetic_reader.
(* The operand-stack placement at every node reached from a checked root without entering a stack
   effect (stack_push, stack_pop, slot helpers) or an arithmetic reader: in particular at every reached
   stack_push call. Instantiates effect_sites with the placement invariant of placed_opcode_tables. *)
Definition placed_at {F}(ev:word 64)(x:state 64 F):=active_child x ev /\placed_stack x ev.
Section PlacedSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.






End PlacedSites.
End PlacedSites.

Module Qze91.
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
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz4b7 Qz63 Qz2c0 Qz4a.
Import Qze6f.
Lemma opened_placed_stack {F}(s t:state 64 F)parent kind msg fp0 top0 len ret:
mapped s ->empty_word s ->active_child s parent ->continuation_word s ->has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top0) ->
w2n fp0<=w2n top0 ->(w2n msg+176<=w2n fp0 \/w2n top0<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->guest_arenas t ->
exists child rec,ret=ValWord child /\active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\placed_stack t child /\gas_cell t child 16=panSem.Word(n2w 0).
Proof.
intros M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run (hp & fp & top & (Hp & Fp & Top) & _ & _ & Floor & Order & _).
destruct(frame_open_operand_stack s t parent kind msg fp0 top0 len ret M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run)
as(child & rec & base & -> & Ev & Cur & Arena & Below & Bank & _ & Ptr & Height & Cap).
destruct Arena as(f' & sp' & Fp' & Sp' & Left & Right).
rewrite Fp in Fp';injection Fp' as <-;rewrite Top in Sp';injection Sp' as <-.
exists child,rec;split;[reflexivity|split;[exact Ev|split;[exact Cur|split;[lia|split;[lia|split;[|exact Height]]]]]].
exists base,(n2w 0),(n2w 32),fp,top;split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
change(0<=32 /\0<32<=1024 /\scratchStart<=w2n base /\w2n base+32*32<=w2n child /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp /\w2n fp<=w2n top /\w2n top<=w2n child).
repeat split;try assumption;pose proof(w2n_lt child);lia.
Qed.
End Qze91.

Module Qze92.
Import Qz301.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz1da Qz5ff.
Import Qzdf1 Qzcca.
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
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdf7 Qzdc9 Qze06.
Import Qze11.
Import Qz1da.
Import Qze5a Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64 Qz184.
Import Qz3d2 Qz3c8 Qzde Qz8b4 Qz3c9 Qz4e8 Qz2c2 Qz1af Qzddd Qz17c Qz8b1.
Import Qze6f Qz68.
Lemma exception_stack_placement {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->placed_stack s ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\empty_word t /\placed_stack t ev.
Proof.
intros M Empty Ev Fr Cur Gap (base & sp & cap & fp & top & B & S & C & Size & Limit & Floor & Fit & Hi & Lo & Low & Ordered & Top) Err Run.
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k (List.map strlit ["scratch_ptr";"frame_mem_ptr";"evm_empty"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [8;16;232] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
destruct(Keep 8 (or_introl eq_refl))as(Et & Ct & Bt).
split;[exact Et|split;[exact Ct|split;[destruct Empty as(w & Ew);exists w;rewrite Keys by(right;right;left;reflexivity);exact Ew|]]].
exists base,sp,cap,fp,top;unfold gas_cell;rewrite Bt,(proj2(proj2(Keep 16 ltac:(cbn;auto)))),(proj2(proj2(Keep 232 ltac:(cbn;auto)))),!Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End Qze92.

Module Qze93.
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
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qzde Qz50.
Local Opaque guestAst guest_table evaluate.
Import Qz703 Qzd78 Qzabc ProtectedGlobal Qz17c Qze5f Qze62 Qz1 Qz2ac Qz4f Qz159 Qzddc Qzd65 Qz8c Qz18.
Import Parameters.

Import Qze6f Qze63 Qze92 Qz8b1.
Definition startup_stack {F}(s:state 64 F)ev rec:=active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s /\placed_stack s ev.
Lemma startup_stack_data {F}(s t:state 64 F)ev rec:memory_globals t=memory_globals s ->startup_stack s ev rec ->startup_stack t ev rec.
Proof.
intros E(V & C & B & P);pose proof(f_equal snd E:globals t=globals s)as G.
split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|exact(placed_stack_same_data s t ev E P)]]].
Qed.
Theorem quiet_start_stack {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & _).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:startup_stack before ev rec).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- exact(startup_stack_data s before ev rec (eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body)) Live).
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body)as Same.
destruct(startup_stack_data s st ev rec (eq_trans(f_equal (@memory_globals F) Hst) Same) Live)as(V & R & B & P).
exact(startup_stack_data u before ev rec (f_equal (@memory_globals F) Res) (exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)). }
apply(startup_stack_data last t ev rec End);destruct Pre as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Keep).
assert(W:forall i,i<=232 ->gas_cell last ev i=gas_cell before ev i).
{ intros i Small;unfold gas_cell;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End Qze93.

Module Qze94.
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
Import Qz674 Qz14e Qz521 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.
Import Qz500 Qz593 Qz514 Qz505 Qz151.
Definition pool_head (slots:list(word 64)):=hd (n2w 0) slots.
Fixpoint pool_links {F}(s:state 64 F) nodes (slots:list(word 64)):Prop:=
match slots with []=>True |i::rest=>node_link s nodes i 0 (pool_head rest) /\pool_links s nodes rest end.
Definition free_node_pool {F}(s:state 64 F) tab nodes (frontier:word 64) (live:word 64->Prop) slots:=
leaf_table_slot s tab 72 (pool_head slots) /\NoDup slots /\
Forall(fun i:word 64=>0<w2n i<w2n frontier /\~live i)slots /\pool_links s nodes slots.
Definition pool_balance (count frontier:word 64)(slots:list(word 64)):=
w2n frontier=(if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots).
Lemma pool_links_frame {F}(s t:state 64 F) nodes slots:
pool_links s nodes slots ->(forall i,List.In i slots ->memory t(node_field_word nodes i(n2w 0))=memory s(node_field_word nodes i(n2w 0))) ->
pool_links t nodes slots.
Proof.
induction slots as[|i rest IH];intros L Frame;[exact I|].
destruct L as(Head & Tail);split;[unfold node_link in *;rewrite Frame by(now left);exact Head|].
apply IH;[exact Tail|intros j J;apply Frame;now right].
Qed.
Theorem pop_free_node {F}(s t:state 64 F) tab nodes frontier live i rest cap ret:
free_node_pool s tab nodes frontier live (i::rest) ->nodes_separate tab nodes cap ->w2n frontier<=cap+1 ->
leaf_table_slot s tab 40 nodes ->memaddrs s(node_field_word nodes i(n2w 0)) ->code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\ ~List.In i rest /\ ~live i /\
free_node_pool t tab nodes frontier live rest /\forall a,a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros([D H] & Dist & All & Link & Tail) Sep N Ns Access Code T Run.
inversion Dist as[|? ? Fresh Unique];subst.
inversion All as[|? ? [Inside Dead] Other];subst.
assert(NZ:i<>n2w 0) by(intro E;subst i;change(0<0<w2n frontier) in Inside;lia).
destruct(allocate_free_node_result s t tab i ret T D H NZ Run) as(-> & Frame).
destruct(allocate_free_node_head s t tab nodes i (pool_head rest) _ Code Ns (conj Link Access) T D H NZ Run) as(G & Top).
split;[reflexivity|split;[exact G|split;[exact Fresh|split;[exact Dead|split;[|exact Frame]]]]].
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|exact Top]|].
split;[exact Unique|split;[exact Other|]];apply(pool_links_frame s t nodes rest Tail).
intros j J;rewrite Forall_forall in Other;specialize(Other j J);apply Frame;intro E.
apply(header_outside_nodes tab nodes cap j(n2w 0)72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity));symmetry;exact E.
Qed.
End Qze94.

Module Qze95.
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
Import Qz674 Qz14e Qz521 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.
Import Qz500 Qz593 Qz514 Qz505 Qz151.
Import Qze94 Qz51c.
Lemma pool_word (m:word 64->word_lab 64) addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Fixpoint check_pool_nodes (m:word 64->word_lab 64)(nodes frontier:word 64)(live:word 64->bool)(slots:list(word 64)):bool:=
match slots with []=>true |i::rest=>
(0<?w2n i) && (w2n i<?w2n frontier) && negb(live i) &&
negb(existsb(fun j=>bool_decide(i=j))rest) &&
bool_decide(theWord(m(node_field_word nodes i(n2w 0)))=pool_head rest) &&
check_pool_nodes m nodes frontier live rest end.
Lemma absent_pool_slot (i:word 64) rest:
negb(existsb(fun j=>bool_decide(i=j))rest)=true <->~List.In i rest.
Proof.
rewrite Bool.negb_true_iff;split.
- intros No In;assert(Yes:existsb(fun j=>bool_decide(i=j))rest=true)
by(apply existsb_exists;exists i;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
- intros Not;destruct(existsb _ rest) eqn:E;[|reflexivity];apply existsb_exists in E as(j & J & Eq).
apply bool_decide_spec in Eq;subst j;contradiction.
Qed.
Theorem check_pool_nodes_exact {F}(s:state 64 F)nodes frontier live slots:
check_pool_nodes(memory s)nodes frontier live slots=true <->
NoDup slots /\Forall(fun i:word 64=>0<w2n i<w2n frontier /\~(live i=true))slots /\pool_links s nodes slots.
Proof.
induction slots as[|i rest IH];cbn [check_pool_nodes pool_links].
- split;[intros;split;[constructor|split;constructor]|reflexivity].
- rewrite !Bool.andb_true_iff,absent_pool_slot,!N.ltb_lt,Bool.negb_true_iff,IH.
split.
+ intros(Ch & Uni & Safe & Links);destruct Ch as [[[[L U] Dead] Fresh] Link].
apply bool_decide_spec in Link;split;[now constructor|split;[constructor;[split;[lia|congruence]|exact Safe]|]].
split;[unfold node_link;rewrite <-(Link);apply pool_word|exact Links].
+ intros(Uni & Safe & Lk & More);inversion Uni as[|? ? Fresh Unique];subst;inversion Safe as[|? ? [[L U] Dead] Valid];subst.
assert(B:live i=false) by(destruct(live i);auto;contradiction).
assert(Link:bool_decide(theWord(memory s(node_field_word nodes i(n2w 0)))=pool_head rest)=true)
by(apply bool_decide_spec;unfold node_link in Lk;rewrite Lk;reflexivity).
tauto.
Qed.
Definition check_free_pool (m:word 64->word_lab 64)(tab nodes count frontier:word 64) live slots:=
bool_decide(theWord(m(tab+n2w 72)%w)=pool_head slots) &&
(w2n frontier =? (if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots)) &&
check_pool_nodes m nodes frontier live slots.
Theorem reflected_pool_exact {F}(s:state 64 F)tab nodes count frontier live slots:
memaddrs s(tab+n2w 72)%w ->
(check_free_pool(memory s)tab nodes count frontier live slots=true <->
free_node_pool s tab nodes frontier(fun i=>live i=true)slots /\pool_balance count frontier slots).
Proof.
intro D;unfold check_free_pool;rewrite !Bool.andb_true_iff,N.eqb_eq,check_pool_nodes_exact.
split.
- intros(Pair & Unique & Ok & Links);destruct Pair as[Head Bal];apply bool_decide_spec in Head.
split;[split;[split;[exact D|unfold gas_cell;rewrite <-Head;apply pool_word]|auto]|exact Bal].
- intros(([Domain H] & Unique & Ok & Links) & Bal);split;[split;[apply bool_decide_spec;unfold gas_cell in H;rewrite H;reflexivity|exact Bal]|auto].
Qed.
End Qze95.

Module Qze96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz676 Qz6a5 Qz672 Qz184.
Import Qzc06 Qz5a4 Qz582 Qze94 Qze95 Qz5ae Qz16b Qz158 Qz581 Qz189.
Definition reusable_table_contents {F}(s:state 64 F)(hp tab:word 64)size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
1<=array_half a /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n hp /\
exists pos next live slots,insertion_table_layout s tab ks ns ord pos size stride cap /\node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\
(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0 /\root_known_empty s tab /\forall i,~live i) \/(0<w2n pos /\exists root tag,routed_index s tab ns ord root size pos cap live tag(fun i=>Qz581.slot_address ks i stride))).
Lemma fresh_empty_pool {F}(s:state 64 F)tab ns next cap stride live:
node_header s tab(n2w 0)next cap stride ->free_node_pool s tab ns next live [].
Proof.
intros H;split;[exact(H 72 _ (or_introl eq_refl))|split;[constructor|split;constructor]].
Qed.
Theorem fresh_contents_reusable {F}(s:state 64 F)hp tab size stride a:
table_contents s hp tab size stride a ->reusable_table_contents s hp tab size stride a.
Proof.
intros(Min & Ak & An & Ao & End & Shape);split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(Layout & Head & Empty)|(pos & next & ((Layout & Head) & root & live & tag & Idx & Bound) & Range & Twice)].
- exists(n2w 0),(n2w 1),(fun _:word 64=>False),([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply fresh_empty_pool;exact Head|split;[reflexivity|]]]].
split;[change(0<1<=2*array_half a);lia|split;[intros i Bad;contradiction|left;auto]].
- exists pos,next,live,([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply fresh_empty_pool;exact Head|]]].
assert(P:0<w2n pos)by lia;assert(Nz:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);split;[unfold pool_balance;rewrite Nz;change(w2n next=2*w2n pos+0);lia|].
split;[exact Range|split;[exact Bound|right;split;[exact P|exists root,tag;exact Idx]]].
Qed.
Lemma table_contents_free_head {F}(s:state 64 F)hp tab size stride a:
table_contents s hp tab size stride a ->gas_cell s tab 72=panSem.Word(n2w 0).
Proof.
intros(_ & _ & _ & _ & _ & [(L & Head & _)|(p & q & ((_ & Head) & _) & _)]);
exact(proj2(Head 72 _ (or_introl eq_refl))).
Qed.
Lemma released_head_excludes_fresh {F}(s:state 64 F)hp tab ns size stride a next live leaf slots:
leaf<>n2w 0 ->free_node_pool s tab ns next live(leaf::slots) ->~table_contents s hp tab size stride a.
Proof.
intros Nz ((D & H) & _) Fresh;pose proof(table_contents_free_head s hp tab size stride a Fresh)as Old;rewrite Old in H;injection H as Eq;apply Nz;exact(eq_sym Eq).
Qed.
End Qze96.

Module Qze97.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65 Qze96.
Definition reusable_instance_ready {F}(s:state 64 F)hp r:=
sourceBase<=w2n(table_address r) /\table_key_width(table_bytes r) /\8<=table_stride r /\
reusable_table_contents s hp (table_address r)(table_bytes r)(table_stride r)(table_arrays_at r).
Definition reusable_instance_group {F}(s:state 64 F)hp (owns:word 64->N->Prop) rows:=
(forall r,List.In r rows ->reusable_instance_ready s hp r /\apart_from owns r) /\
forall r q,List.In r rows ->List.In q rows ->table_address r<>table_address q ->apart_from(instance_segments q)r.
Definition runtime_message_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
exists hp old fresh warm,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
reusable_instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Theorem seed_runtime_group {F}(s:state 64 F) hp owns rows:
instance_group s hp owns rows ->reusable_instance_group s hp owns rows.
Proof.
intros(Items & Pairs);split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Stride & Contents) & Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Stride|now apply fresh_contents_reusable]]]|exact Apart].
Qed.
Theorem seed_runtime_message {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & B & T & W & Group & ND & Owned).
exists hp,old,fresh,warm;repeat first[assumption|apply seed_runtime_group;exact Group|split].
Qed.
End Qze97.

Module Qze98.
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
Import Qz582 Qz675 Qze96 Qzc06 Qze94.
Theorem reusable_contents_frame {F}(s t:state 64 F)hp stop tab size stride lanes a:
reusable_table_contents s hp tab size stride a ->w2n hp<=w2n stop ->table_key_width size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,array_segments tab stride a b n ->contained_word b n cell ->memory t cell=memory s cell) ->
reusable_table_contents t stop tab size stride a.
Proof.
intros(Min & Al & An & Ao & End & pos & next & live & slots & Layout & Head & Pool & Balance & Nx & Bound & Shape) Grow Width Step Dom Endian Same.
set(ks:=array_keys a)in *;set(ns:=array_nodes a)in *;set(ord:=array_order a)in *;set(cap:=array_capacity a)in *.
change(forall b n cell,table_segment tab ks ns ord cap stride b n ->contained_word b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off))).
{ intros i off Valid O;apply(Same ns ((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold contained_word;rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off)))by(intros;eapply AnyNode;auto).
split;[exact Min|split;[exact Al|split;[exact An|split;[exact Ao|split;[change(w2n ord+(cap+1)*8<=w2n stop);lia|]]]]].
exists pos,next,live,slots;split.
- pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+ intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+ split.
* destruct Pool as(H & U & All & Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(pool_links_frame s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
* split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Zero & Empty & None)|(Pos & root & tag & Idx & Part & Prefix)].
{ left;split;[exact Zero|split;[|exact None]];unfold root_known_empty,gas_cell in *.
rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact Empty|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia]. }
right;split;[exact Pos|exists root,tag].
{ change(routed_index t tab ns ord root size pos cap live tag(fun i=>Qz581.slot_address ks i stride)).
pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(rollback_tree_transfer s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In) as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord ((cap+1)*8));[exact Read|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64) in *.
assert(Tree0:ordered_nodes s ns bits live tag) by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(transport_key_invariants s t ns ns bits live tag Tree0 (fun i=>Qz581.slot_address ks i stride)(fun i=>Qz581.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold node_word;destruct side;rewrite Node by (assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive) as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Al Step Small ltac:(lia) Fit) as(_ & Cells).
assert(A:Qz581.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qz581.slot_address,byte_offset;rewrite <-(n2w_w2n i) at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le (size*8)(dimword 64) ltac:(discriminate));lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks ((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
Qed.
End Qze98.

Module Qze99.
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
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Lemma reusable_table_contents_segments {F}(s:state 64 F) hp tab size stride a:
reusable_table_contents s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,array_segments tab stride a b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(Min & Ak & An & Ao & End & (pos & next & live & slots & Layout & _))Low Str.
destruct Layout as((F0 & N0 & O0) & K0 & K1 & _).
change(2701131776<=w2n tab)in Low;intros b n [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity in *;repeat split;nia.
Qed.
Lemma runtime_group_data_frame {F}(s t:state 64 F) hp stop owns rows:
reusable_instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
reusable_instance_group t stop owns rows.
Proof.
intros(Items & Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp stop _ _ _ (table_lanes r)_ Rep Grow Width eq_refl Dom Byte (fun b n a=>W r b n a In)).
Qed.
Lemma runtime_message_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;lia.
Qed.

Import Qzddd.
Lemma runtime_heap_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G [H E A Span B T D By W];exact(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
End Qze99.

Module Qze9a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Definition instance_cell r a:=exists b n,instance_segments r b n /\contained_word b n a.
Lemma journal_instance_cell {F}(s:state 64 F)r hp a:
let tab:=table_address r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=array_capacity arr in
reusable_instance_ready s hp r ->journal_cell tab ns ord cap a ->instance_cell r a.
Proof.
intros tab arr ns ord cap (_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _).
change(insertion_table_layout s tab(array_keys arr)ns ord pos(table_bytes r)(table_stride r)cap)in Layout.
destruct Layout as((Floor & NR & OR) & KF & KN & _).
intros[(off & Off & ->)|[(i & off & B & Off & ->)|(i & B & ->)]].
- exists tab,88;split;[left;auto|unfold contained_word;destruct Off as[->|[->| ->]];rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia].
- exists ns,((cap+1)*32);split;[right;right;left;auto|unfold contained_word].
assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) B ltac:(lia)),Of;lia.
- exists ord,((cap+1)*8);split;[right;right;right;auto|unfold contained_word;rewrite(order_slot_unsigned ord i cap OR B);lia].
Qed.
Theorem returning_delete_footprint {F}(s t:state 64 F)r hp root pos live tag ret:
let tab:=table_address r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=array_capacity arr in
reusable_instance_ready s hp r ->indexed_rollback_table s tab ns ord root(n2w(table_bytes r))pos cap live tag ->0<w2n pos ->
code s=guest_table ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
writes_within(instance_cell r)(memory s)(memory t).
Proof.
intros tab arr ns ord cap Ready Index Pos Code T Run a Outside.
destruct(classical_dec(ret=ValWord(n2w 1)))as[->|Miss].
- change(holds(word_points_to a(memory s a))(memory t)).
apply(indexed_guest_delete_frame s t tab ns ord root(n2w(table_bytes r))pos cap live tag _ Index Pos Code T Run);[|reflexivity].
intros x Eq J;change(x=a)in Eq;subst x;apply Outside;exact(journal_instance_cell s r hp a Ready J).
- pose proof(unsuccessful_deletion_preserves_frame s t ret Code Run Miss)as E;rewrite(f_equal (@memory 64 F)E:memory t=memory s);reflexivity.
Qed.
Import Qz85d Qz158 Qz582.
Theorem runtime_delete_writes {F}(s t:state 64 F)r hp ret:
reusable_instance_ready s hp r ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
writes_within(instance_cell r)(memory s)(memory t).
Proof.
intros Ready Code T Run;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & _ & _ & _ & _ & _ & _ & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Index & _)].
- pose proof(empty_delete_returns_zero s t _ ret Code T Empty Run)as ->.
pose proof(unsuccessful_deletion_preserves_frame s t _ Code Run ltac:(discriminate))as Eq.
intros a _;rewrite(f_equal (@memory 64 F)Eq:memory t=memory s);reflexivity.
- exact(returning_delete_footprint s t r hp root pos live tag ret Ready Index Pos Code T Run).
Qed.
End Qze9a.

Module Qze9b.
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
Import Qze9a Qze97 Qze99 Qze98 Qze96 Qz378.
Lemma apart_cell r b n a:
apart_from(fun c k=>c=b /\k=n)r ->contained_word b n a ->~instance_cell r a.
Proof. intros Sep [Lo Hi](c & k & Seg & L & H);destruct(Sep b n c k(conj eq_refl eq_refl)Seg);lia. Qed.
Theorem runtime_mutated_member {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
memaddrs t=memaddrs s ->be t=be s ->writes_within(instance_cell r)(memory s)(memory t) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r) ->
reusable_instance_group t hp owns members /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members(Items & Pairs) Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:table_address r<>table_address q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique);rewrite <-map_app,Eq;apply in_map;exact InRest. }
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes q)_ Rep (N.le_refl _) Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Writes;apply(apart_cell r b n a);[|exact Cell].
intros c k d l [-> ->] S;exact(Pairs r q R Q Diff b n d l Seg S).
- intros b n a O Cell;apply Writes;apply(apart_cell r b n a);[|exact Cell].
intros c k d l [-> ->] S;exact(proj2(Items r R)b n d l O S).
Qed.
End Qze9b.

Module Qze9c.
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
Import Qze9a Qze97 Qze99 Qze98 Qze96 Qz378.
Theorem runtime_segment_member {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,table_outside_segment b n (table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word b n a ->memory t a=memory s a) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r) ->
reusable_instance_group t hp owns members /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members(Items & Pairs) Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:table_address r<>table_address q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique);rewrite <-map_app,Eq;apply in_map;exact InRest. }
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes q)_ Rep (N.le_refl _) Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(proj1(apart_as_segments _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(proj1(apart_as_segments _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Qze9c.

Module Qze9d.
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
Import Qz674 Qz14e Qz521 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.
Import Qz500 Qz593 Qz514 Qz505 Qz151.
Import Qze94 Qz51c.
Theorem remove_last_live_node {F}(s t:state 64 F) tab nodes root bytes cap next slots:
free_node_pool s tab nodes next (fun i=>i=root) slots ->pool_balance(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap+1 ->nodes_separate tab nodes cap ->
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->leaf_table_slot s tab 24(n2w 1) ->
ordered_nodes s nodes(bytes*n2w 8)%w (fun i=>i=root)(fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16(n2w 0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24(n2w 0) /\leaf_table_slot t tab 56(n2w 0) /\
free_node_pool t tab nodes next (fun _=>False)(root::slots) /\pool_balance(n2w 0)next(root::slots).
Proof.
intros(Free & Unique & All & Links) Bal Iroot Max Sep C T Len Nodes Root Count Tree Back Run.
destruct(public_singleton_removed s t tab nodes root bytes (pool_head slots) cap C T Sep ltac:(lia) Len Nodes Root Count Free Tree Back Run)
as(Zero & Empty & Head & Link & Frame).
split;[exact Zero|split;[exact Empty|split]].
- split;[exact Head|].
rewrite Forall_forall in All;split.
+ constructor;[intro H;exact(proj2(All root H)eq_refl)|exact Unique].
+ split.
* constructor;[split;[exact Iroot|auto]|rewrite Forall_forall;intros j J;split;[exact(proj1(All j J))|auto]].
* split;[exact Link|apply(pool_links_frame s t nodes slots Links)].
intros j J;destruct(All j J) as(R & Diff);apply Frame.
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 24 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 56 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
intro E;apply Diff;apply word_eq_w2n;apply(f_equal w2n) in E.
destruct Sep as(_ & Safe & _);rewrite (bounded_node_field nodes j (n2w 0) cap Safe ltac:(lia) ltac:(reflexivity)),(bounded_node_field nodes root (n2w 0) cap Safe ltac:(lia) ltac:(reflexivity)) in E;lia.
- unfold pool_balance in *;change(w2n next=2+N.of_nat(length slots)) in Bal.
change(w2n next=1+N.of_nat(S(length slots)));lia.
Qed.
End Qze9d.

Module Qze9e.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Theorem singleton_release_contents {F}(s t:state 64 F) hp tab a size stride root next slots:
let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let cap:=array_capacity a in
1<=array_half a ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
insertion_table_layout s tab keys nodes order (n2w 1) size stride cap ->
node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab nodes next(fun i=>i=root)slots ->pool_balance(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) ->
node_link s nodes root 16(n2w 0) ->code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reusable_table_contents t hp tab size stride a /\
check_free_pool(memory t)tab nodes(n2w 0)next(fun _=>false)(root::slots)=true /\
~table_contents t hp tab size stride a.
Proof.
intros keys nodes order cap Min Ak An Ao End (R & KL & KR & _ & Width & Len & Str & Keys & Ns & Count & Ord)
H Pool Bal Range Limit Root Tree Back Code T Run.
assert(Sep:nodes_separate tab nodes cap) by (destruct R as (Lo & NR & OR);pose proof(w2n_lt order);unfold nodes_separate;split;[lia|split;[lia|auto]]).
destruct(remove_last_live_node s t tab nodes root(n2w size)cap next slots Pool Bal Range ltac:(lia) Sep Code T Len Ns Root Count Tree Back Run)
as(Zero & Empty & New & Balanced).
destruct(public_singleton_removed s t tab nodes root(n2w size)(pool_head slots)cap Code T Sep ltac:(lia) Len Ns Root Count (proj1 Pool) Tree Back Run)
as(_ & _ & Free & _ & Frame).
assert(Keep:forall off w,off<88 ->off<>24 ->off<>56 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Low D24 D56 D72 [Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Valid|unfold gas_cell;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia|reflexivity].
exact(header_outside_nodes tab nodes cap root(n2w 0) off Sep ltac:(lia) ltac:(reflexivity) Low). }
split.
- split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),next,(fun _:word 64=>False),(root::slots);split.
+ change(insertion_table_layout t tab keys nodes order (n2w 0) size stride cap).
unfold insertion_table_layout;repeat first[assumption|solve[change(0<=cap);lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
+ split.
* intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first [exact Free|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply H;auto 8]].
* split;[exact New|split;[exact Balanced|split;[change(0<w2n next<=cap);lia|split;[intros i Bad;contradiction|left;split;[reflexivity|split;[exact(proj2 Empty)|tauto]]]]]].
- split.
+ apply(proj2(reflected_pool_exact t tab nodes(n2w 0)next(fun _=>false)(root::slots)(proj1 Free))).
split;[|exact Balanced];destruct New as(Head & Unique & All & Links);split;[exact Head|split;[exact Unique|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros i [Bounds _];split;[exact Bounds|discriminate].
+ eapply released_head_excludes_fresh;[|exact New];intro Eq;rewrite Eq in Range;change(w2n(n2w 0:word 64)) with 0 in Range;lia.
Qed.
End Qze9e.

Module Qze9f.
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
Import Qzd70.
Import Qzd65 Qzd62.
Import Qzd66.
Import Qz14b Qze98 Qze9b Qze9a Qze97 Qze99 Qze96 Qz2c8 Qzdf2 Qz5bc ProtectedGlobal Qz17c.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz17c.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Theorem runtime_message_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s(owner_record o bs tx msg)row r ->reusable_instance_ready s hp r ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:has_word s(strlit "t")(table_address r))by(congruence).
pose proof(runtime_delete_writes s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M) Run Miss)as Eq.
destruct Ready as(Base & Width & Wide & Rep);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _) Width eq_refl Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal (@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(runtime_mutated_member s t hp owns pre r post Group Unique Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Writes Contents)as(Kept & W).
split;[|split;[exact W|intros a High;apply Writes;intros(b & len & Seg & Lo & Hi);destruct Ready as(Base & Width & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End);lia]];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto)(proj1 M) Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t (strlit "bs") ret ltac:(cbn;auto)(proj1 M) Run);exact Bs|split;[rewrite(delete_global_read s t (strlit "ts") ret ltac:(cbn;auto)(proj1 M) Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* exact(conj Kept(conj Unique Bounds)).
Qed.
End Qze9f.

Module Qzea0.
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
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qze68.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis leaf_sound:forall p,leaf p=true ->preserves_phrase root start P p.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma checked_leaf_effects p:invariant_check leaf (writes_or_reads allow) p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(invariant_check_sound root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;split;[exact(leaf_sound q Pass x r t At Px E Flow)|].
destruct(Run q x r t At E)as(D & B);auto.
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look (set_locals ls(dec_clock x)) t r (proj1 Mx) E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qzea0.

Module Qzea1.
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
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qze68.
Import Qzea0 Qz464 Qz8c Qz1ba Qze46 Qzf5 Qz50.
Definition journal_leaf(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.






Local Opaque guest_table guestAst evaluate.
End Qzea1.

Module Qzea2.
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
Import Qzd70.
Import Qzd65 Qzd62.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[account_index_table]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qzd66.
Import Qzea1 Qzdf4 Qzdf2 Qz464 Qz51 Qz5bc Qzd6f Qz17c ProtectedGlobal.
End Qzea2.

Module Qzea3.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz500 Qz593 Qz151.
Import Qz530 Qz52d Qz507 Qz52f.
Import Qzdb5.
Theorem recycled_leaf_parent {F} (s t:state 64 F) tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride -> free<>n2w 0 -> valid_field s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
node_link t nodes free 0(n2w 0).
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 free (or_introl eq_refl)) as (Fd & Fv).
destruct(allocate_free_node_head entry z tab nodes free successor id (proj1 M) N Link eq_refl Fd Fv Nonzero Node) as (Gz & Changed).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node) as (-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab successor next cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap free LayoutP Ix) as Ready.
exact(constructed_leaf_parent pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail).
Qed.
End Qzea3.

Module Qzea4.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz500 Qz593 Qz151.
Theorem recycled_leaf_layout {F} (s t:state 64 F) tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride -> free<>n2w 0 -> valid_field s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ globals t=globals s /\ node_header t tab successor next cap stride /\
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 free (or_introl eq_refl)) as (Fd & Fv).
destruct(allocate_free_node_head entry z tab nodes free successor id (proj1 M) N Link eq_refl Fd Fv Nonzero Node) as (Gz & Changed).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node) as (-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab successor next cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(finish_leaf_layout pre fin tab free successor next size stride keys nodes order pos cap value ret
Cp Tp (bind_same _ _ _) Vp HeadP LayoutP Ix P Tail) as (Id & Gl & Hf & Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End Qzea4.

Module Qzea5.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz500 Qz593 Qz151.
Import Qz530 Qz52d Qz507 Qz52f.
Theorem recycled_leaf_effect {F} (s t:state 64 F) tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride -> free<>n2w 0 -> valid_field s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes free 24 (n2w(size*8)) /\ memory t(order_slot order pos)=Word free /\ node_link t nodes free 16 pos /\
(forall off w,off+8<=88 ->off<>24 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w) /\
forall a,w2n nodes<=w2n a ->~internal_cells nodes free a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 free (or_introl eq_refl)) as (Fd & Fv).
destruct(allocate_free_node_head entry z tab nodes free successor id (proj1 M) N Link eq_refl Fd Fv Nonzero Node) as (Gz & Changed).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node) as (-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab successor next cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap free LayoutP Ix) as Ready.
destruct(constructed_leaf_fields pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as (Tag & Entry & Back).
rewrite word_mul_n2w in Tag.
split;[exact Tag|split;[exact Entry|split;[exact Back|split]]].
- intros off w Limit CountOff FreeOff Slot.
destruct(leaf_construction_header_result pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as (_ & Frame).
destruct(Post off w Limit FreeOff Slot) as (Dom & Cell).
split;[change(memaddrs fin (tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Dom|change(gas_cell fin tab off=Word w);rewrite Frame by assumption;exact Cell].
- intros a Above Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(constructed_leaf_other pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail a Above Out E D).
Qed.
End Qzea5.

Module Qzea6.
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
Import Qz674 Qz14e Qz521 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.
Import Qz500 Qz593 Qz514 Qz505 Qz151.
Import Qze94 Qz51c.
Import Qz6ef Qz6ee Qz6ed.
Lemma distinct_node_links nodes cap (i j:word 64):
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->i<>j ->
node_field_word nodes i(n2w 0)<>node_field_word nodes j(n2w 0).
Proof.
intros Room I J Diff E;apply Diff;apply word_eq_w2n;apply(f_equal w2n) in E.
rewrite(bounded_node_field nodes i(n2w 0)cap Room I ltac:(reflexivity)),(bounded_node_field nodes j(n2w 0)cap Room J ltac:(reflexivity)) in E;lia.
Qed.
Theorem release_pool_slot {F}(s:state 64 F) tab nodes frontier live slots i cap:
free_node_pool s tab nodes frontier live slots ->live i ->0<w2n i<w2n frontier ->
nodes_separate tab nodes cap ->w2n frontier<=cap+1 ->
free_node_pool(set_memory(free_leaf_memory(memory s)tab nodes i)s)tab nodes frontier(fun j=>live j /\ j<>i)(i::slots).
Proof.
intros([Domain Head] & Unique & All & Links) Live I Sep Limit.
rewrite Forall_forall in All.
assert(Header:(tab+n2w 72)%w<>node_field_word nodes i(n2w 0)).
{ apply(header_outside_nodes tab nodes cap i(n2w 0)72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity)). }
assert(H:theWord(memory s(tab+n2w 72)%w)=pool_head slots) by(unfold gas_cell in Head;rewrite Head;reflexivity).
assert(Fresh:~List.In i slots) by(intro In;exact(proj2(All i In) Live)).
split;[split;[exact Domain|unfold gas_cell,free_leaf_memory,put_link;cbn [set_memory memory pool_head hd];unfold combin.UPDATE;destruct(decide _);congruence]|].
split;[now constructor|split].
- constructor;[split;[exact I|tauto]|rewrite Forall_forall;intros j In;destruct(All j In);split;tauto].
- split.
+ unfold node_link,free_leaf_memory,put_link;cbn [set_memory memory];unfold combin.UPDATE;repeat destruct(decide _);congruence.
+ apply(pool_links_frame s _ nodes slots Links);intros j J.
destruct(All j J) as(B & Dead);assert(D:j<>i) by(intro E;subst j;contradiction).
assert(Header2:(tab+n2w 72)%w<>node_field_word nodes j(n2w 0)).
{ apply(header_outside_nodes tab nodes cap j(n2w 0)72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity)). }
destruct Sep as(_ & Room & _);pose proof(distinct_node_links nodes cap j i Room ltac:(lia) ltac:(lia) D) as Apart.
cbn [set_memory memory];unfold free_leaf_memory,put_link;unfold combin.UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qzea6.

Module Qzea7.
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
Import Qz674 Qz14e Qz521 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.
Import Qz500 Qz593 Qz514 Qz505 Qz151.
Import Qze94 Qz51c.
Import Qz6ef Qz6ee Qz6ed.
Import Qzea6 Qz68.
Lemma pool_write_frame {F}(s:state 64 F) tab nodes frontier live slots a v:
free_node_pool s tab nodes frontier live slots ->(tab+n2w 72)%w<>a ->
(forall j,List.In j slots ->node_field_word nodes j(n2w 0)<>a) ->
free_node_pool(set_memory(put_link(memory s)a v)s)tab nodes frontier live slots.
Proof.
intros([D H] & U & Safe & Links) Head Cells;split;[split;[exact D|unfold gas_cell,put_link,combin.UPDATE in *;cbn [set_memory memory];destruct(decide _);congruence]|].
split;[exact U|split;[exact Safe|apply(pool_links_frame s _ nodes slots Links)]].
intros j J;specialize(Cells j J);cbn [set_memory memory];unfold put_link,combin.UPDATE;destruct(decide _);congruence.
Qed.
Lemma pool_lane_distinct nodes cap (i j:word 64) off:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->off=8 \/off=16 ->
node_field_word nodes i(n2w 0)<>node_field_word nodes j(n2w off).
Proof.
intros Safe I J [->| ->] E;apply(f_equal w2n) in E;
rewrite (bounded_node_field nodes i(n2w 0) cap Safe I ltac:(reflexivity)) in E.
- rewrite(bounded_node_field nodes j(n2w 8)cap Safe J ltac:(reflexivity)) in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+8) in E;lia.
- rewrite(bounded_node_field nodes j(n2w 16)cap Safe J ltac:(reflexivity)) in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+16) in E;lia.
Qed.
Theorem repaired_node_pool {F}(s:state 64 F)tab nodes frontier live slots parent grand sibling leaf cap:
free_node_pool s tab nodes frontier live slots ->nodes_separate tab nodes cap ->w2n frontier<=cap+1 ->
live parent ->live sibling ->live leaf ->leaf<>parent ->
0<w2n parent<w2n frontier ->0<w2n leaf<w2n frontier ->w2n sibling<=cap ->w2n grand<=cap ->
free_node_pool(set_memory(free_leaf_memory(relink_memory(memory s)tab nodes parent grand sibling)tab nodes leaf)s)
tab nodes frontier(fun i=>(live i /\i<>parent) /\i<>leaf)(leaf::parent::slots).
Proof.
intros Pool Sep Next P S L Diff PB LB SB GB.
pose proof Pool as(_ & _ & Valid & _);rewrite Forall_forall in Valid.
set(m1:=put_link(memory s)(node_field_word nodes sibling(n2w 0))grand).
set(s1:=set_memory m1 s).
assert(A:free_node_pool s1 tab nodes frontier live slots).
{ apply(pool_write_frame s tab nodes frontier live slots _ grand Pool).
- apply(header_outside_nodes tab nodes cap sibling(n2w 0)72 Sep SB ltac:(reflexivity) ltac:(reflexivity)).
- intros j In;destruct(Valid j In) as(B & Dead).
apply(distinct_node_links nodes cap j sibling (proj1(proj2 Sep)) ltac:(lia) SB);intro Eq;subst j;contradiction. }
set(a:=relink_address m1 tab nodes parent grand).
set(s2:=set_memory(put_link m1 a sibling)s1).
assert(B:free_node_pool s2 tab nodes frontier live slots).
{ apply(pool_write_frame s1 tab nodes frontier live slots a sibling A).
- unfold a,relink_address;destruct(bool_decide(grand=n2w 0));[intro E;apply offset_equal in E;[lia|reflexivity|reflexivity]|].
destruct(bool_decide _);[exact(header_outside_nodes tab nodes cap grand(n2w 8)72 Sep GB ltac:(reflexivity) ltac:(reflexivity))|exact(header_outside_nodes tab nodes cap grand(n2w 16)72 Sep GB ltac:(reflexivity) ltac:(reflexivity))].
- intros j In;pose proof(proj1(Valid j In)) as Bound;unfold a,relink_address;destruct(bool_decide(grand=n2w 0)).
+ intro E;exact(header_outside_nodes tab nodes cap j(n2w 0)56 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity)(eq_sym E)).
+ destruct(bool_decide _);[exact(pool_lane_distinct nodes cap j grand 8 (proj1(proj2 Sep)) ltac:(lia) GB (or_introl eq_refl))|exact(pool_lane_distinct nodes cap j grand 16 (proj1(proj2 Sep)) ltac:(lia) GB (or_intror eq_refl))]. }
pose proof(release_pool_slot s2 tab nodes frontier live slots parent cap B P PB Sep Next) as Released.
exact(release_pool_slot _ tab nodes frontier _ (parent::slots) leaf cap Released (conj L Diff) LB Sep Next).
Qed.
End Qzea7.

Module Qzea8.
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
Import Qz674 Qz14e Qz521 Qz560 Qz585 Qz549 Qz535 Qz581 Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.
Import Qz500 Qz593 Qz514 Qz505 Qz151.
Import Qze94 Qz51c.
Import Qz6ef Qz6ee Qz6ed.
Import Qzea6 Qz68.
Import Qzea7 Qz51e Qz527 Qz14d Qz14c Qz54d.




Lemma pool_memory_frame {F}(s t:state 64 F)tab nodes frontier live slots:
memory t=memory s ->memaddrs t=memaddrs s ->free_node_pool s tab nodes frontier live slots ->
free_node_pool t tab nodes frontier live slots.
Proof.
intros Mem Dom ([D V] & U & All & Links);split;[split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Mem;exact V]|].
split;[exact U|split;[exact All|apply(pool_links_frame s t nodes slots Links);intros;now rewrite Mem]].
Qed.
End Qzea8.

Module Qzea9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzea7 Qze94 Qzea8 Qzd9b.
Lemma prepared_pool_head m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(order_slot order last)))<=cap ->
load_table(prepared_delete m tab leaf) tab 72=load_table m tab 72.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(order_slot order last))) in *.
pose proof(header_outside_nodes tab nodes cap moved(n2w 16)72 (range_nodes_separated _ _ _ _ R) M ltac:(reflexivity) ltac:(lia)) as A.
destruct R as(T & N & O).
assert(B:(tab+n2w 72)%w<>order_slot order pos).
{ intro E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ O P),frame_slot_offset in E;pose proof(w2n_lt order);lia. }
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold load_table at 1;rewrite put_away by frame_offsets;unfold shuffled_from_input;fold order moved;unfold shuffled_memory;
destruct(bool_decide(pos=last));[reflexivity|rewrite put_away by exact A;rewrite put_away by exact B;reflexivity].
Qed.
Theorem nonroot_selected_pool {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in let sib:=repair_sibling m nodes leaf p in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
forall frontier slots,free_node_pool s tab nodes frontier live slots ->w2n frontier<=cap+1 ->
(forall i,live i ->0<w2n i<w2n frontier) ->
free_node_pool(set_memory(selected_delete m tab leaf)s)tab nodes frontier(bypass_live live p leaf)(leaf::p::slots).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
pose proof Tree as(Order & RootLive & Idx & Leaves).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
destruct(journal_sibling_role s nodes root bits live tag leaf Order Links L Nonroot) as(P & IP & Sib & Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=lookup_word m nodes p 0).
set(ready:=prepared_delete m tab leaf).
destruct(Leaves leaf L Leaf) as(PB & _);change(w2n(lookup_word m nodes leaf 16)<=cap) in PB.
destruct(Entries _ (positive_word_predecessor current Pos)) as(moved & Cell & ML & MT & MP).
assert(M:w2n(theWord(m(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite Cell;exact(Idx _ ML)).
assert(Head:load_table ready tab 56=root) by(rewrite <-H;apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->lookup_word ready nodes i 0=lookup_word m nodes i 0).
{ intros i I;rewrite <-N;apply(prepared_other_field _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->child_lane off ->lookup_word ready nodes i off=lookup_word m nodes i off).
{ intros i off V Internal Lane;rewrite <-N;apply(prepared_internal_children _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:repair_sibling ready nodes leaf p=sib).
{ unfold sib,repair_sibling;change(theWord(ready(node_field_word nodes p(n2w 8)))) with(lookup_word ready nodes p 8);
change(theWord(ready(node_field_word nodes p(n2w 16)))) with(lookup_word ready nodes p 16);
rewrite(Kid _ 8 P IP (or_introl eq_refl)),(Kid _ 16 P IP (or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g /\tag g<>bits /\(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap) by(destruct(classical_dec(g=n2w 0)) as[->|D];[apply N.le_0_l|exact(Idx _ (proj1(Grole D)))]).
assert(Final:selected_delete m tab leaf=free_leaf_memory(relink_memory ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with |- _ = ?rhs =>change(after_delete_links ready tab (load_table m tab 40) leaf=rhs) end;rewrite N;unfold after_delete_links;rewrite Head.
destruct(bool_decide(leaf=root)) eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold after_nonroot_repair;fold (lookup_word ready nodes leaf 0);rewrite(Pr leaf (Idx _ L));
fold p;fold (lookup_word ready nodes p 0);rewrite(Pr p (Idx _ P));fold g.
lazymatch goal with |- _ = ?rhs =>change(free_leaf_memory(relink_memory ready tab nodes p g (repair_sibling ready nodes leaf p))tab nodes leaf=rhs) end;rewrite SibReady;reflexivity. }
intros frontier slots Pool Max Bound.
assert(Prepared:free_node_pool(set_memory ready s) tab nodes frontier live slots).
{ destruct Pool as([Domain Val] & Unique & All & PoolLinks);split.
- split;[exact Domain|change(ready(tab+n2w 72)%w=Word(pool_head slots))].
rewrite(loaded_word ready(tab+n2w 72)%w);f_equal;change(load_table ready tab 72=pool_head slots).
unfold ready;rewrite(prepared_pool_head m tab leaf cap);[unfold load_table,gas_cell in *;unfold m;rewrite Val;reflexivity| | |];rewrite ?N,?O,?K;assumption.
- split;[exact Unique|split;[exact All|apply(pool_links_frame s (set_memory ready s)nodes slots PoolLinks)]].
intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In))as Range.
change(ready(node_field_word nodes i(n2w 0))=m(node_field_word nodes i(n2w 0))).
rewrite(loaded_word ready _),(loaded_word m _);f_equal;apply Pr;lia. }
rewrite Final.
assert(Ne:leaf<>p)by(intro Eq;apply IP;rewrite <-Eq;exact Leaf).
pose proof(repaired_node_pool(set_memory ready s)tab nodes frontier live slots p g sib leaf cap Prepared
(range_nodes_separated _ _ _ _ R)Max P (proj1 Sib)L Ne (Bound _ P)(Bound _ L)(Idx _ (proj1 Sib))GB)as Out.
destruct Out as(Header & U & Good & Q);split;[exact Header|split;[exact U|split;[|exact Q]]].
eapply Forall_impl;[|exact Good];intros i [B Dead];split;[exact B|unfold bypass_live;tauto].
Qed.
End Qzea9.

Module Qzeaa.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f.
Import Qz151.

Import Qz540.
Import Qz18b Qz181 Qz17f Qz34 Qz14b Qz25 Qz54 Qz42.
Import Qz548 Qz541 Qz53a Qz546.
Import Qz532 Qz534 Qz535.
Import Qz573 Qz56f Qz549 Qz559 Qz558 Qz182 Qz18a Qz53d.
Import Qz576.
Import Qz51e Qz577 Qz572 Qzd8a.
Section Paths.
Context (old new:word 64->N->word 64)(tag:word 64->word 64)(bits:word 64)(survives:word 64->Prop).
Hypothesis edge:forall i (side:bool),survives i ->tag i<>bits ->
let off:=if side then 16 else 8 in survives(new i off) /\child_path old tag bits(old i off)(new i off).
Lemma join_old_paths a b c:child_path old tag bits a b ->child_path old tag bits b c ->child_path old tag bits a c.
Proof. intros Left Right;induction Left;[exact Right|eapply below_child;eauto]. Qed.
Lemma expand_survivor_path a b:child_path new tag bits a b ->survives a ->survives b /\child_path old tag bits a b.
Proof.
intro Path;induction Path as[i|i side c leaf Internal Next Tail IH];intro At;[split;[exact At|constructor]|].
destruct(edge i side At Internal)as(C & Via);cbn zeta in C,Via;rewrite Next in C,Via;destruct(IH C)as(End & More).
split;[exact End|eapply below_child;[exact Internal|reflexivity|eapply join_old_paths;[exact Via|exact More]]].
Qed.
End Paths.
Theorem bypass_preserves_keys {F}(s t:state 64 F)nodes bits (live survives:word 64->Prop) tag stored:
(forall i,survives i ->live i) ->
(forall i(side:bool),survives i ->tag i<>bits ->let off:=if side then 16 else 8 in
survives(node_word t nodes i off) /\below s nodes tag bits(node_word s nodes i off)(node_word t nodes i off)) ->
(forall i q,survives i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q) ->
(forall i,live i ->w2n(tag i)<=w2n bits) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
partitioned_keys t nodes survives tag stored bits /\shared_key_prefix t nodes survives tag stored bits.
Proof.
intros Sub Edge Keys Bound Partition Prefix.
set(expand:=expand_survivor_path (node_word s nodes)(node_word t nodes)tag bits survives Edge).
split.
- intros i side leaf At Int Leaf Path;destruct(Edge i side At Int)as(C & Via);destruct(expand _ _ Path C)as(L & Tail).
assert(Q:w2n(tag i)<w2n bits)by(pose proof(Bound i(Sub i At));assert(w2n(tag i)<>w2n bits)by(intro E;apply Int;rewrite <-(n2w_w2n(tag i)),<-(n2w_w2n bits),E;reflexivity);lia).
rewrite(Keys leaf _ L Leaf Q);apply(Partition i side leaf(Sub i At)Int Leaf).
exact(join_old_paths _ _ _ _ _ _ Via Tail).
- intros i x y At X Y A B q Q;destruct(expand _ _ A At)as(L & P);destruct(expand _ _ B At)as(R & T).
assert(Small:w2n q<w2n bits)by(pose proof(Bound i(Sub i At));lia).
rewrite(Keys x _ L X Small),(Keys y _ R Y Small);exact(Prefix i x y(Sub i At)X Y P T q Q).
Qed.
End Qzeaa.

Module Qzeab.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzea7 Qze94 Qzea8.
Import Qz54d Qzeaa Qz582 Qz572 Qz577 Qz549 Qzd96 Qzd9b.
Theorem nonroot_key_routing {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf stored:
let bits:=(bytes*n2w 8)%w in let m:=memory s in let after:=set_memory(selected_delete m tab leaf)s in
let p:=lookup_word m nodes leaf 0 in let new:=bypass_live live p leaf in
linked_journal_table s tab nodes order root bytes current cap live tag ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
(forall i q,new i ->tag i=bits ->w2n q<w2n bits ->key_bit after(stored i)q=key_bit s(stored i)q) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
partitioned_keys after nodes new tag stored bits /\shared_key_prefix after nodes new tag stored bits.
Proof.
intros bits m after p new Linked Pos L Tag Ne Keys.
pose proof Linked as(T & Links & Entries);pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof(delete_linked_nonroot s tab nodes order root bytes current cap live tag leaf Linked Pos L Tag Ne)as(( _ & _ & _ & _ & _ & _ & _ & (Ord' & _) & _) & _).
pose proof(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag Ne)as(_ & _ & _ & Children).
set(sib:=repair_sibling m nodes leaf p);fold m bits after p new sib in Children,Ord'.
destruct(journal_sibling_role s nodes root bits live tag leaf Ord Links L Ne)as(P & Internal & Surv & _);fold m p sib in P,Internal,Surv.
apply(bypass_preserves_keys s after nodes bits live new tag stored);[intros i H;exact(proj1 H)| |exact Keys|intros i H;exact(proj1(proj2(Ord i H)))].
intros i side I Br;set(off:=if side then 16 else 8).
assert(Off:child_lane off)by(destruct side;[right|left];reflexivity).
assert(N:node_word after nodes i off=bypass_child p sib(node_word s nodes i off))by(exact(Children i off I Br Off)).
split.
- destruct(proj2(proj2(Ord' i I)) Br)as(l & h & LL & HH & VL & VH & _).
destruct side;unfold off;[rewrite(link_value _ _ _ _ _ (proj1 HH));exact VH|rewrite(link_value _ _ _ _ _ (proj1 LL));exact VL].
- rewrite N;unfold bypass_child;destruct(bool_decide(node_word s nodes i off=p))eqn:E;[|apply below_self].
apply bool_decide_spec in E;rewrite E;unfold sib,repair_sibling.
destruct(bool_decide _);[apply(below_child _ _ _ p true _ _ Internal eq_refl)|apply(below_child _ _ _ p false _ _ Internal eq_refl)];apply below_self.
Qed.
End Qzeab.

Module Qzeac.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Lemma key_row_outside_journal tab keys ns ord cap stride a:
array_ranges tab ns ord cap ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n ns ->
contained_word keys((cap+1)*stride)a ->~journal_cell tab ns ord cap a.
Proof.
intros(Floor & NR & OR) KF KN (L & H) [(off & Off & Eq)|[(i & off & B & Off & Eq)|(i & B & Eq)]];apply(f_equal w2n)in Eq.
- destruct Off as[->|[->| ->]];rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ns);lia);lia.
- assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(bounded_node_field ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia) B ltac:(lia)),Of in Eq;lia.
- rewrite(order_slot_unsigned ord i cap OR B)in Eq;lia.
Qed.
Theorem delete_keeps_key_bits {F}(s:state 64 F)tab ks ns ord root size pos stride lanes cap live tag leaf i q:
let capbits:=n2w(size*8):word 64 in let addr:=Qz581.slot_address ks i stride in
indexed_rollback_table s tab ns ord root(n2w size)pos cap live tag ->
insertion_table_layout s tab ks ns ord pos size stride cap ->aligned 3 ks ->stride=8*lanes ->
0<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->w2n i<=cap ->w2n q<w2n capbits ->
key_bit(set_memory(selected_delete(memory s)tab leaf)s)addr q=key_bit s addr q.
Proof.
intros bits addr T Layout Ak Step Pos L Tag I Q.
destruct Layout as(R & KF & KN & Pc & Small & _).
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Ak Step Small I Fit)as(_ & Cells).
assert(A:addr=(ks+i*n2w stride)%w).
{ unfold addr,Qz581.slot_address,byte_offset;rewrite <-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Q;rewrite w2n_n2w in Q;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
assert(Same:forall a,query_words addr size a ->selected_delete(memory s)tab leaf a=memory s a).
{ intros a K;apply(indexed_delete_frame s tab ns ord root(n2w size)pos cap live tag leaf (word_points_to a(memory s a)) T L Tag Pos);[|reflexivity].
intros x Eq Z;change(x=a)in Eq;subst x;eapply(key_row_outside_journal tab ks ns ord cap stride a R KF KN);[apply Cells;now rewrite <-A|exact Z]. }
unfold key_bit,loaded_byte,mem_load_byte;cbn[memory be memaddrs set_memory];rewrite Same;[reflexivity|exists(w2n q/8);auto].
Qed.
End Qzeac.

Module Qzead.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Import Qz572 Qzea9 Qzeab Qzeac Qzd9b Qze94 Qzd97 Qzd91 Qzd8a Qzd8d Qz582 Qze95 Qz16b Qz158 Qze98.
Definition linked_row_at {F}(s:state 64 F)r pos next live tag slots root:=
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord pos size stride cap /\node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
linked_journal_table s tab ns ord root(n2w size)pos cap live tag /\
partitioned_keys s ns live tag(fun i=>Qz581.slot_address ks i stride)(n2w(size*8)) /\
shared_key_prefix s ns live tag(fun i=>Qz581.slot_address ks i stride)(n2w(size*8)).
Theorem selected_nonroot_layout {F}(s:state 64 F)r pos next live tag slots root leaf:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in
let after:=set_memory(selected_delete(memory s)tab leaf)s in let p:=lookup_word(memory s)ns leaf 0 in
aligned 3(array_keys a) ->1<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->leaf<>root ->
linked_row_at s r pos next live tag slots root ->
linked_row_at after r(pos-n2w 1)%w next(bypass_live live p leaf)tag(leaf::p::slots)(load_table(memory after)tab 56).
Proof.
intros a ns tab size after p Ak Count L Tag Ne (Layout & Head & Pool & Bal & Nx & Bound & Linked & Part & Pref).
set(ks:=array_keys a);set(ord:=array_order a);set(cap:=array_capacity a);set(stride:=table_stride r).
change(insertion_table_layout s tab ks ns ord pos size stride cap)in Layout.
pose proof Layout as(R & KF & KN & C & Width & Len & Str & Keys & Nodes & OldCount & Ord).
pose proof Linked as(Index & Parents & Entries).
assert(Pos:0<w2n pos)by lia.
pose proof(delete_linked_nonroot s tab ns ord root(n2w size)pos cap live tag leaf Linked Pos L Tag Ne)as Tree.
pose proof(nonroot_selected_pool s tab ns ord root(n2w size)pos cap live tag leaf Index Parents Entries Pos L Tag Ne next slots Pool ltac:(change(w2n next<=cap+1);change(0<w2n next<=cap)in Nx;lia) Bound)as Free.
fold p after in Free,Tree.
assert(Pred:w2n(pos-n2w 1)%w=w2n pos-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);reflexivity).
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->leaf_table_slot s tab off v ->leaf_table_slot after tab off v).
{ intros off v O A B D [Dom Word];split;[exact Dom|unfold gas_cell;change(selected_delete(memory s)tab leaf(tab+n2w off)%w=panSem.Word v);rewrite(indexed_delete_stable_header s tab ns ord root(n2w size)pos cap live tag leaf off Index L Tag Pos O A B D);exact Word]. }
assert(Cnt:leaf_table_slot after tab 24(pos-n2w 1)%w)by(exact(proj1(proj2(proj2(proj2(proj1 Tree)))))).
split.
- change(insertion_table_layout after tab ks ns ord(pos-n2w 1)%w size stride cap).
unfold insertion_table_layout;repeat first[assumption|solve[lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
- split.
+ intros off v Cases;destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact(proj1 Free)|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply Head;auto 8]].
+ split;[exact Free|split].
* unfold pool_balance in Bal|-*;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;rewrite Pred.
assert(E':(w2n pos-1=?0)=false)by(apply N.eqb_neq;lia);rewrite E';change(w2n next=2*(w2n pos-1)+N.of_nat(S(S(length slots))));rewrite !Nat2N.inj_succ;lia.
* split;[exact Nx|split;[intros i V;exact(Bound i(proj1 V))|split;[exact Tree|]]].
set(stored:=fun i=>Qz581.slot_address ks i stride)in *.
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Part.
change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Pref.
change(partitioned_keys after ns (bypass_live live p leaf)tag stored(n2w(size*8)) /\shared_key_prefix after ns (bypass_live live p leaf)tag stored(n2w(size*8))).
replace(n2w(size*8):word 64)with((n2w size*n2w 8)%w:word 64) in Part,Pref|-* by(apply word_mul_n2w).
apply(nonroot_key_routing s tab ns ord root(n2w size)pos cap live tag leaf stored Linked Pos L Tag Ne);[|exact Part|exact Pref].
intros i q V _ Short;apply(delete_keeps_key_bits s tab ks ns ord root size pos stride(table_lanes r)cap live tag leaf i q Index Layout Ak eq_refl Pos L Tag).
-- pose proof(Bound i(proj1 V));change(0<w2n next<=cap)in Nx;lia.
-- rewrite <-word_mul_n2w;exact Short.
Qed.
End Qzead.

Module Qzeae.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Theorem recycled_first_leaf {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\insertion_table_layout t tab ks ns ord(n2w 1)size stride cap /\
node_header t tab(pool_head rest)next cap stride /\free_node_pool t tab ns next(fun j=>j=i)rest /\pool_balance(n2w 1)next rest /\
valid_field t ns i 24(n2w(size*8)) /\memory t(order_slot ord(n2w 0))=Word i /\node_link t ns i 16(n2w 0) /\node_link t ns i 0(n2w 0).
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head (Free & ND & All & Link & Tail) Balance Max M T V Run.
inversion All as[|? ? [Ix _] Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Keys & Ns & Count & Ord).
pose proof(range_nodes_separated _ _ _ _ R)as Sep;pose proof R as(Floor & NR & OR).
assert(Access:memaddrs s(node_field_word ns i(n2w 0))).
{ rewrite(proj2 M);apply heap_word_access.
- rewrite(bounded_node_field ns i(n2w 0) cap(proj1(proj2 Sep))ltac:(lia) ltac:(reflexivity));lia.
- rewrite(bounded_node_field ns i(n2w 0) cap(proj1(proj2 Sep))ltac:(lia) ltac:(reflexivity));change(w2n heap_limit)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(node_field_word ns i(n2w 0))mod 8=0).
rewrite(bounded_node_field ns i(n2w 0) cap(proj1(proj2 Sep))ltac:(lia) ltac:(reflexivity));change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n i*32+0)with(w2n ns+(w2n i*4)*8)by lia;rewrite N.Div0.mod_add;exact Align. }
assert(L:valid_field s ns i 0(pool_head rest))by(exact(conj Link Access)).
assert(B:w2n i<=cap)by lia;assert(Zero:w2n(n2w 0:word 64)<cap)by(change(0<cap);lia).
destruct(recycled_leaf_layout s t tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Id & G & H & Lay).
destruct(recycled_leaf_effect s t tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Tag & Cell & Back & _ & Keep).
pose proof(recycled_leaf_parent s t tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as Parent.
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|split]]]].
- split;[apply H;left;reflexivity|split;[exact Unique|split]].
+ rewrite Forall_forall in Others|-*;intros j J;split;[exact(proj1(Others j J))|intro E;subst j;contradiction].
+ apply(pool_links_frame s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB.
apply Keep.
* rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl);lia.
* intros(off & Off & Eq);assert(Small:off<32)by(destruct Off as[<-|[<-|[<-|[<-|[]]]]];lia);apply(node_address_unique ns ord cap j i 0 off NR ltac:(lia) B ltac:(reflexivity) Small)in Eq;destruct Eq as[Eq _];subst j;contradiction.
* intro Eq;apply(f_equal w2n)in Eq;rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl),(order_slot_unsigned ord(n2w 0)cap OR (N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
* intro Eq;exact(header_outside_nodes tab ns cap j(n2w 0)24 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
* intro Eq;exact(header_outside_nodes tab ns cap j(n2w 0)72 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- split;[|exact(conj Tag(conj Cell(conj Back Parent)))];unfold pool_balance in Balance|-*.
change(w2n next=1+N.of_nat(S(length rest)))in Balance;change(w2n next=2+N.of_nat(length rest));rewrite Nat2N.inj_succ in Balance;lia.
Qed.
End Qzeae.

Module Qzeaf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzea7 Qze94 Qzea8.
Import Qz54d Qzeaa Qz582 Qz572 Qz577 Qz549 Qzd96 Qzd9b.
Lemma terminal_root_only {F}(s:state 64 F)ns root bits live tag:
ordered_nodes s ns bits live tag ->journal_parent_links(memory s)ns root bits live tag ->tag root=bits ->
forall i,live i ->i=root.
Proof.
intros Ord Links Terminal;destruct Links as[Nz Root Children Dist Parent].
intros i;remember(w2n(tag i))as rank eqn:Size;revert i Size;induction rank as[n IH]using(well_founded_induction N.lt_wf_0).
intros i E Alive;destruct(classical_dec(i=root))as[Eq|Different];[exact Eq|].
destruct(Parent i Alive Different)as(P & Int & Edge);set(p:=lookup_word(memory s)ns i 0)in P,Int,Edge.
destruct(proj2(proj2(Ord p P))Int)as(l & h & LL & HH & VL & VH & SL & SH).
rewrite(read_valid_lookup_field _ _ _ _ _ LL),(read_valid_lookup_field _ _ _ _ _ HH)in Edge.
assert(Lt:w2n(tag p)<n)by(destruct Edge as[<-|<-];lia).
pose proof(IH _ Lt p eq_refl P)as Eq;rewrite Eq,Terminal in Int;contradiction.
Qed.
Lemma multiple_entries_internal_root {F}(s:state 64 F)tab ns ord root bytes pos cap live tag:
linked_journal_table s tab ns ord root bytes pos cap live tag ->1<w2n pos ->tag root<>(bytes*n2w 8)%w.
Proof.
intros((Ranges & Count & Len & Pos & Nodes & Order & Root & (Tree & _) & _) & Parents & Entries) Many Terminal.
pose proof(terminal_root_only s ns root _ live tag Tree Parents Terminal)as Unique.
destruct(Entries (n2w 0)ltac:(change(0<w2n pos);lia))as(a & _ & La & _ & A).
destruct(Entries (n2w 1)ltac:(change(1<w2n pos);lia))as(b & _ & Lb & _ & B).
rewrite(Unique a La)in A;rewrite(Unique b Lb),A in B;discriminate.
Qed.
End Qzeaf.

Module Qzeb0.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Definition singleton_row {F}(s:state 64 F) r:=
let arr:=table_arrays_at r in let tab:=table_address r in let ns:=array_nodes arr in let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity arr in
exists root next slots,insertion_table_layout s tab(array_keys arr)ns(array_order arr)(n2w 1) size stride cap /\
node_header s tab(pool_head slots)next cap stride /\ free_node_pool s tab ns next(fun i=>i=root)slots /\
pool_balance(n2w 1)next slots /\0<w2n root<w2n next /\w2n next<=cap /\leaf_table_slot s tab 56 root /\
ordered_nodes s ns(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) /\node_link s ns root 16(n2w 0).
Lemma singleton_row_after_delete {F}(s t:state 64 F)r hp:
reusable_instance_ready s hp r ->singleton_row s r ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r).
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & _) (root & next & slots & Layout & Head & Pool & Bal & R & Lim & Root & Tree & Back) C T Run.
exact(proj1(singleton_release_contents s t hp (table_address r)(table_arrays_at r)(table_bytes r)(table_stride r)root next slots Min Ak An Ao End Layout Head Pool Bal R Lim Root Tree Back C T Run)).
Qed.
Import Qz6a5 Qz51 Qz464 Qzea1 Qze99 Qzde Qz8c Qzc08.
End Qzeb0.

Module Qzeb1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzea7 Qze94 Qzea8.
Import Qz54d Qzeaa Qz582 Qz572 Qz577 Qz549 Qzd96 Qzd9b.
Lemma singleton_pool_unique {F}(s:state 64 F)tab nodes next (live:word 64->Prop)slots:
free_node_pool s tab nodes next live slots ->pool_balance(n2w 1)next slots ->
(forall i,live i ->0<w2n i<w2n next) ->forall i j,live i ->live j ->i=j.
Proof.
intros(_ & Unique & Valid & _) Bal Range i j I J;destruct(classical_dec(i=j))as[Eq|Diff];[exact Eq|exfalso].
rewrite Forall_forall in Valid;set(items:=i::j::slots).
assert(ND:List.NoDup items).
{ constructor;[intros[Eq|Hit];[congruence|exact(proj2(Valid i Hit)I)]|constructor;[intro Hit;exact(proj2(Valid j Hit)J)|exact Unique]]. }
set(num:=fun w:word 64=>N.to_nat(w2n w)).
assert(Inj:forall x y,num x=num y ->x=y).
{ intros x y Eq;unfold num in Eq;apply N2Nat.inj in Eq;rewrite <-(n2w_w2n x),<-(n2w_w2n y),Eq;reflexivity. }
assert(Mapped:List.NoDup(map num items)).
{ induction ND as[|x xs Sep ND IH];[constructor|constructor;[intro In;apply in_map_iff in In as(y & Eq & Y);apply Sep;rewrite <-(Inj y x Eq);exact Y|exact IH]]. }
assert(Sub:List.incl(map num items)(List.seq 1 (N.to_nat(w2n next)-1))).
{ intros x X;apply in_map_iff in X as(y & <- & Y);apply in_seq.
assert(B:0<w2n y<w2n next).
{ destruct Y as[<-|[<-|Hit]];[exact(Range i I)|exact(Range j J)|exact(proj1(Valid y Hit))]. }
unfold num;lia. }
pose proof(NoDup_incl_length Mapped Sub)as Too;rewrite length_map,length_seq in Too;unfold items in Too;cbn[length]in Too.
unfold pool_balance in Bal;change(w2n next=2+N.of_nat(length slots))in Bal;lia.
Qed.
End Qzeb1.

Module Qzeb2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Import Qz572 Qzea9 Qzeab Qzeac Qzd9b Qze94 Qzd97 Qzd91 Qzd8a Qzd8d Qz582 Qze95 Qz16b Qz158 Qze98.
Import Qzea8 Qzead Qzeaf.
Lemma linked_row_memory_frame {F}(s t:state 64 F)r pos next live tag slots root:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
linked_row_at s r pos next live tag slots root ->linked_row_at t r pos next live tag slots root.
Proof.
intros M D B (Layout & Head & Pool & Balance & Nx & Bound & Tree & Part & Pref).
pose proof(pool_memory_frame s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|split;[exact Tree|exact(conj Part Pref)]]]]]]].
Qed.
Theorem returning_linked_delete {F}(s t:state 64 F)r pos next live tag slots root:
let tab:=table_address r in let ns:=array_nodes(table_arrays_at r) in let size:=table_bytes r in
aligned 3(array_keys(table_arrays_at r)) ->1<w2n pos ->linked_row_at s r pos next live tag slots root ->
code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf /\tag leaf=(n2w size*n2w 8)%w /\leaf<>root /\
let p:=lookup_word(memory s)ns leaf 0 in
linked_row_at t r(pos-n2w 1)%w next(bypass_live live p leaf)tag(leaf::p::slots)(load_table(memory t)tab 56).
Proof.
intros tab ns size Ak Many Rep C T Run;pose proof Rep as(_ & _ & _ & _ & _ & _ & Linked & _).
pose proof Linked as(Index & _).
destruct(indexed_successful_delete s t tab ns _ root(n2w size)pos _ live tag Index C T Run)as(leaf & L & Tag & _ & M).
assert(D:leaf<>root)by(intro E;apply(multiple_entries_internal_root _ _ _ _ _ _ _ _ _ _ Linked Many);now rewrite <-E).
exists leaf;split;[exact L|split;[exact Tag|split;[exact D|]]].
pose proof(selected_nonroot_layout s r pos next live tag slots root leaf Ak Many L Tag D Rep)as Post.
set(after:=set_memory(selected_delete(memory s)tab leaf)s).
rewrite M;apply(linked_row_memory_frame after t);[exact M|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact Post].
Qed.
Lemma linked_contents {F}(s:state 64 F)r hp pos next live tag slots root:
let a:=table_arrays_at r in 1<=array_half a ->aligned 3(array_keys a) ->aligned 3(array_nodes a) ->aligned 3(array_order a) ->
w2n(array_order a)+(array_capacity a+1)*8<=w2n hp ->0<w2n pos ->linked_row_at s r pos next live tag slots root ->
reusable_table_contents s hp(table_address r)(table_bytes r)(table_stride r)a.
Proof.
intros a Min Ak An Ao End Pos (Layout & Head & Pool & Bal & Nx & Bound & (Index & _) & Part & Pref).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists pos,next,live,slots;split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|right;split;[exact Pos|exists root,tag;exact(conj Index(conj Part Pref))]]]]]]].
Qed.
End Qzeb2.

Module Qzeb3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Import Qz572 Qzea9 Qzeab Qzeac Qzd9b Qze94 Qzd97 Qzd91 Qzd8a Qzd8d Qz582 Qze95 Qz16b Qz158 Qze98.
Import Qzea8 Qzead Qzeaf.
Import Qz85d Qzeb0 Qzeb1 Qzeb2 Qze9d.
Lemma linked_single_row {F}(s:state 64 F)r next live tag slots root:
linked_row_at s r(n2w 1)next live tag slots root ->singleton_row s r.
Proof.
intros(Layout & Head & Pool & Bal & Nx & Bound & (Index & Links & Entries) & Part & Pref).
pose proof Index as(Ranges & P & Len & Count & Ns & O & Root & (Ord & Live & _) & Last).
pose proof(singleton_pool_unique s _ _ _ _ _ Pool Bal Bound)as Single.
destruct(Entries(n2w 0)ltac:(reflexivity))as(i & Cell & I & Bits & Back).
pose proof(Single i root I Live)as Eq;subst i.
exists root,next,slots;split;[exact Layout|split;[exact Head|split]].
- destruct Pool as(H & U & Valid & L);split;[exact H|split;[exact U|split;[|exact L]]].
eapply Forall_impl;[|exact Valid];intros i [B D];split;[exact B|intros ->;contradiction].
- split;[exact Bal|split;[exact(Bound root Live)|split;[exact(proj2 Nx)|split;[exact Root|split]]]].
+ intros i ->;destruct(Ord root Live)as(Tag & _);rewrite Bits in Tag;split;[exact Tag|split;[lia|tauto]].
+ unfold node_link;rewrite(loaded_word _ _);f_equal;exact Back.
Qed.
Definition linked_or_empty {F}(s:state 64 F)r:=
root_known_empty s(table_address r) \/exists pos next live tag slots root,0<w2n pos /\linked_row_at s r pos next live tag slots root.
Theorem linked_member_delete {F}(s t:state 64 F) hp r ret:
reusable_instance_ready s hp r ->linked_or_empty s r ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r) /\linked_or_empty t r.
Proof.
intros Ready Shape C T Run;destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(unsuccessful_deletion_preserves_frame s t ret C Run Miss)as Eq.
assert(Mem:memory t=memory s)by exact(f_equal (@memory 64 F)Eq).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct Ready as(Base & Width & Wide & Rep);split.
- apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _)Width eq_refl Dom Byte);intros;now rewrite Mem.
- destruct Shape as[Empty|(pos & next & live & tag & slots & root & P & Rep')].
+ left;unfold root_known_empty,gas_cell in *;now rewrite Mem.
+ right;exists pos,next,live,tag,slots,root;split;[exact P|exact(linked_row_memory_frame s t _ _ _ _ _ _ _ Mem Dom Byte Rep')]. }
subst ret;destruct Shape as[Empty|(pos & next & live & tag & slots & root & P & Rep)].
{ pose proof(empty_delete_returns_zero s t _ _ C T Empty Run);discriminate. }
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite <-(n2w_w2n pos),One;reflexivity);subst pos.
pose proof(linked_single_row s r next live tag slots root Rep)as Single;split;[exact(singleton_row_after_delete s t r hp Ready Single C T Run)|left].
destruct Single as(i & frontier & free & Layout & Head & Pool & Bal & I & Limit & Root & Order & Back).
destruct Layout as(Ranges & _ & _ & _ & _ & Len & _ & _ & Nodes & Count & _).
exact(proj2(proj1(proj2(remove_last_live_node s t _ _ i _ (array_capacity(table_arrays_at r)) frontier free Pool Bal I ltac:(lia) (range_nodes_separated _ _ _ _ Ranges) C T Len Nodes Root Count Order Back Run)))).
- destruct Ready as(_ & _ & _ & Min & Ak & An & Ao & End & _).
destruct(returning_linked_delete s t r pos next live tag slots root Ak ltac:(lia) Rep C T Run)as(i & L & Tag & D & Post).
assert(Pred:0<w2n(pos-n2w 1)%w)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);change(0<w2n pos-1);lia).
split;[eapply linked_contents;[exact Min|exact Ak|exact An|exact Ao|exact End|exact Pred|exact Post]|right;do 6 eexists;exact(conj Pred Post)].
Qed.
End Qzeb3.

Module Qzeb4.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzeb3 Qzeb0 Qzead Qzeb2 Qzdb6 Qz572 Qz577 Qz6a5 Qzea2.
Import Qz58e Qz58f Qz514 Qz515 Qzc06 Qz5b7 Qze96.
Import Qz866 Qz58d Qzd9b Qzd91 Qzd8d Qzea7 Qz582 Qz5ad Qz527 Qz51e Qz509.
Lemma concrete_single_linked {F}(s:state 64 F)r idx next slots:
let a:=table_arrays_at r in let tab:=table_address r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
0<w2n idx<w2n next ->w2n next<=cap ->
insertion_table_layout s tab keys nodes order(n2w 1)size stride cap ->node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab nodes next(fun i=>i=idx)slots ->pool_balance(n2w 1)next slots ->leaf_table_slot s tab 56 idx ->
ordered_nodes s nodes(n2w(size*8))(fun i=>i=idx)(fun _=>n2w(size*8)) ->
memory s(order_slot order(n2w 0))=Word idx ->node_link s nodes idx 16(n2w 0) ->node_link s nodes idx 0(n2w 0) ->
linked_row_at s r(n2w 1)next(fun i=>i=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap B Max Layout Head Pool Bal Root Tree Entry Back Parent.
split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[change(0<w2n next<=cap);lia|split;[intros i ->;exact B|]]]]]].
split;[|split;[apply singleton_key_partition|apply singleton_shared_prefix]].
change(linked_journal_table s tab nodes order idx(n2w size)(n2w 1)cap(fun j=>j=idx)(fun _=>n2w(size*8))).
destruct Layout as(R & _ & _ & P & _ & Len & _ & _ & Ns & Count & Ord).
split.
- split;[exact R|split;[exact P|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
+ split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;change(w2n idx<=cap);lia|]]].
intros i -> _;split;[unfold node_word,node_link in *;rewrite Back;apply N.le_0_l|contradiction].
+ intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite <-(n2w_w2n j),E;exists idx;auto.
- rewrite word_mul_n2w;split.
+ constructor;[intros i -> Eq;rewrite Eq in B;change(0<0<w2n next)in B;lia|unfold lookup_word,node_link in *;rewrite Parent;reflexivity|intros i off Alive Int;contradiction|intros i Alive Int;contradiction|intros i -> D;contradiction].
+ intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite <-(n2w_w2n j),E.
exists idx;split;[exact Entry|split;[reflexivity|split;[reflexivity|unfold lookup_word,node_link in *;rewrite Back;reflexivity]]].
Qed.
End Qzeb4.

Module Qzeb5.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzeb3 Qzeb0 Qzead Qzeb2 Qzdb6 Qz572 Qz577 Qz6a5 Qzea2.
Import Qz58e Qz58f Qz514 Qz515 Qzc06 Qz5b7 Qze96.
Import Qz866 Qz58d Qzd9b Qzd91 Qzd8d Qzea7 Qz582 Qz5ad Qz527 Qz51e Qz509.
Import Qzeb4 Qzd84 Qz521.
Theorem publish_recycled_singleton {F}(s t:state 64 F)r idx next slots ret:
let a:=table_arrays_at r in let tab:=table_address r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
0<w2n idx<w2n next ->w2n next<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")idx ->
insertion_table_layout s tab keys nodes order(n2w 1)size stride cap ->node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab nodes next(fun j=>j=idx)slots ->pool_balance(n2w 1)next slots ->
valid_field s nodes idx 24(n2w(size*8)) ->memory s(order_slot order(n2w 0))=Word idx ->node_link s nodes idx 16(n2w 0) ->node_link s nodes idx 0(n2w 0) ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->globals t=globals s /\linked_row_at t r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap Inside Max T I Layout Head Pool Bal Tag Entry Back Parent Run.
assert(Ix:w2n idx<=cap)by lia;set(pos:=n2w 0:word 64);assert(P:w2n pos<=cap)by apply N.le_0_l.
pose proof(publish_parent s t tab nodes order cap idx ret(proj1 Layout)Ix T I Parent Run)as Parent'.
destruct Layout as (R & KL & KR & PC & Width & L & S & K & N & C & O).
destruct(publish_allocated_leaf s t tab idx nodes order pos size cap cap ret ltac:(lia) R Ix P T I C N O Tag Entry Run)
as (ns & ord & capacity & _ & _ & _ & _ & _ & NewN & NewO & Root & Order & Tree).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot u tab off w).
{ intros off w B D [Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold gas_cell;rewrite Other;[exact Old|]].
intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity) ltac:(discriminate) N)) as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity) ltac:(discriminate) O)) as CO.
change (leaf_table_slot u tab 40 ns) in NewN;change (leaf_table_slot u tab 48 ord) in NewO.
destruct NewN as [_ EN];destruct NewO as [_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as <-;injection EO as <-.
split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
apply(linked_row_memory_frame u (empty_locals u) r (n2w 1) next (fun j=>j=idx)(fun _=>n2w(size*8)) slots idx eq_refl eq_refl eq_refl).
apply(concrete_single_linked u r idx next slots Inside Max).
- change(insertion_table_layout u tab keys nodes order(n2w 1)size stride cap);unfold insertion_table_layout;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split].
- intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- destruct Pool as(H & Unique & All & Links);split;[eapply Keep;[reflexivity|discriminate|exact H]|split;[exact Unique|split;[exact All|]]].
apply(pool_links_frame s u nodes slots Links);intros j J;rewrite Forall_forall in All;pose proof(proj1(All j J))as JB;apply Other;intro Eq;exact(header_outside_nodes tab nodes cap j(n2w 0)56 (range_nodes_separated _ _ _ _ R) ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- exact Bal.
- exact Root.
- exact Tree.
- exact Order.
- unfold node_link;rewrite Other;[exact Back|intro Eq;exact(header_outside_nodes tab nodes cap idx(n2w 16)56 (range_nodes_separated _ _ _ _ R) Ix eq_refl eq_refl(eq_sym Eq))].
- exact Parent'.
Qed.
End Qzeb5.

Module Qzeb6.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Theorem recycled_first_arm {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\linked_row_at t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Inside _] TailFree];subst.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(PoolEn:free_node_pool entry tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(recycled_first_leaf entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)
as(Id & G & Lay & H & New & B & Tag & Cell & Back & Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(PoolPre:free_node_pool pre tab ns next(fun j=>j=i)rest)by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl New)).
destruct(publish_recycled_singleton pre u r i next rest ret Inside Max (bind_other s (strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(bind_same _ _ _) Lay H PoolPre B Tag Cell Back Parent Tail)as(Glob & Linked).
split;[change(globals u=globals s);rewrite Glob;exact G|eapply(linked_row_memory_frame u);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End Qzeb6.

Module Qzeb7.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Theorem recycled_empty_set {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\linked_row_at t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[res|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab i next cap stride)by(unfold node_header,gas_cell;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab ks ns ord(n2w 0)size stride cap)by(change(insertion_table_layout z tab ks ns ord(n2w 0)size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
assert(Pool0:free_node_pool st0 tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s st0 _ _ _ _ _ Mem Dom Pool)).
destruct(recycled_first_arm st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max (mapped_preserved _ entry _ _ Call M) T0 V0 R)as(Globals & Linked).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|apply(linked_row_memory_frame fin);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End Qzeb7.

Module Qzeb8.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qz582 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzeb3 Qzeb0 Qzead Qzeb2 Qzdb6 Qz572 Qz577 Qz6a5 Qzea2.
Import Qz58e Qz58f Qz514 Qz515 Qzc06 Qz5b7 Qze96.
Theorem fresh_first_linked_set {F}(s t:state 64 F)r hp value ret:
let tab:=table_address r in let a:=table_arrays_at r in let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
table_contents s hp tab size stride a ->root_known_empty s tab ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\linked_row_at t r(n2w 1)(n2w 2)(fun i=>i=n2w 1)(fun _=>n2w(size*8))[](n2w 1).
Proof.
intros tab a size stride cap(Min & _ & _ & _ & _ & Shape) Empty M T V Run.
assert(Cap:2<=cap)by(unfold cap,array_capacity;lia).
assert(LayHead:insertion_table_layout s tab(array_keys a)(array_nodes a)(array_order a)(n2w 0)size stride cap /\node_header s tab(n2w 0)(n2w 1)cap stride).
{ destruct Shape as[(L & H & _)|(pos & next & (_ & root & live & tag & (Index & _) & Bound) & _ )];[exact(conj L H)|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
destruct LayHead as(Layout & Head).
destruct(empty_table_set_ready s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia) ltac:(change(0<cap);lia) Layout Run)as(G & Ready).
pose proof(empty_table_set_parent s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia) ltac:(change(0<cap);lia) Layout Run)as Parent.
split;[exact G|];pose proof Ready as(L & H & _).
split;[exact L|split;[exact H|split;[eapply fresh_empty_pool;exact H|split;[reflexivity|split;[change(0<2<=cap);lia|split;[intros i ->;change(0<1<2);lia|]]]]]].
split;[exact(singleton_linked t tab (array_keys a)(array_nodes a)(array_order a)size stride cap ltac:(lia)Ready Parent)|split;[apply singleton_key_partition|apply singleton_shared_prefix]].
Qed.
End Qzeb8.

Module Qzeb9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdab Qz1e Qz81 Qz18 Qz89c Qz869 Qz6f5 Qz85f Qz161.
Open Scope N_scope.

Definition active_rollback_calls {F}(start:state 64 F):=forall caller child ti ni entry,
rollback_prefix start caller ti ni ->has_word caller(strlit "child")child ->
reached Qz1e.entry_call start(function_body guestFn_htab_truncate)entry ->
memory entry=memory caller ->
let m:=memory caller in let tab:=load_table m child ti in let saved:=load_table m child ni in
has_word entry(strlit "t")tab ->has_word entry(strlit "n")saved ->
w2n saved<w2n(load_table m tab 24) ->load_table m tab 56<>n2w 0 ->
(exists fuel depth n,rollback_pass_bound fuel depth m tab saved=Some n /\ N.of_nat n<=2^64) \/
nonroot_repairs (function_body guestFn_htab_truncate) entry.

Theorem active_rollback_budget {F}(start:state 64 F):
code start=guest_table ->active_rollback_calls start ->
reached_budget Qz1e.entry_call start(function_body guestFn_htab_truncate)(8+truncate_cost(2^64)).
Proof.
intros Code Active s r t k At Map Run Done Work.
destruct(reached_truncate_operands start s Code At) as(c & child & i & j & Prefix & Call & Ch & _ & _ & Mem & T & N).
set(tab:=load_table(memory c)child i) in *;set(saved:=load_table(memory c)child j) in *.
assert(Replay:forall fuel depth n,rollback_pass_bound fuel depth(memory c)tab saved=Some n ->
N.of_nat n<=2^64 ->k<=8+truncate_cost(2^64)).
{ intros fuel depth n Calc Cap;rewrite <-Mem in Calc.
pose proof(computed_rollback_function s t tab saved fuel depth r k n Map T N Calc Run Done Work)as B.
unfold rollback_function_quote,truncate_cost in *;lia. }
destruct(w2n(load_table(memory c)tab 24)<=?w2n saved) eqn:Paid.
- apply(Replay O O O);[cbn [rollback_pass_bound];rewrite Paid;reflexivity|cbn;lia].
- destruct(classical_dec(load_table(memory c)tab 56=n2w 0))as[Empty|Live].
+ apply(Replay 1%nat O 1%nat);[cbn [rollback_pass_bound];rewrite Paid,Empty;reflexivity|cbn;lia].
+ apply N.leb_gt in Paid.
destruct(Active c child i j s Prefix Ch At Mem T N Paid Live)as[(fuel & depth & n & Calc & Cap)|Repairs].
* exact(Replay fuel depth n Calc Cap).
* exact(rooted_function_budget _ _ Repairs s r t k (reached_root _ _) Map Run Done Work).
Qed.
End Qzeb9.

Module Qzeba.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e Qz5 Qz3 Qz1 Qz18 Qz81 Qz2ac Qzdab Qz7 Qz14a Qzdb0 Qzdaa Qzdb1 Qzdb2 Qzd87 Qz6f5 Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzd4 Qz159 Qz8c Qz11 Qzd2 Qzdb3 Qz18d Qz167 Qzf0 Qzde Qzc Qz10 Qz1c Qz89c Qz869 Qz161 Qz508 Qz162.



Definition access_count_delta (m:word_heap) child ti ni:=
w2n(load_table m (load_table m child ti) 24)-w2n(load_table m child ni).

Lemma rollback_delta_replay {F} tab bytes saved m:
@journal_memory F tab bytes m ->
exists fuel n,rollback_pass_bound fuel (N.to_nat(w2n(bytes*n2w 8)%w)) m tab saved=Some n /\
N.of_nat n<=heap_node_limit /\ N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intros Layout;destruct Layout as[Empty|(st & nodes & order & root & count & cap & live & tag & <- & Linked)].
- destruct(N.leb_spec (w2n(load_table m tab 24))(w2n saved))as[Idle|Active].
+ exists O,O;split;[cbn [rollback_pass_bound];assert((w2n(load_table m tab 24)<=?w2n saved)=true)as A by(apply N.leb_le;exact Idle);rewrite A;reflexivity|cbn;lia].
+ destruct(empty_pass_estimate (N.to_nat(w2n(bytes*n2w 8)%w)) m tab saved Empty)as(n & R & B).
exists 1%nat,n;split;[exact R|rewrite reflected_heap_node_limit;lia].
- assert(L:@journal_memory F tab bytes(memory st))by(right;exists st,nodes,order,root,count,cap,live,tag;auto).
destruct(linked_journal_pass_bound tab bytes saved (memory st) L)as(n & R & B).
eexists;exists n;split;[exact R|split;[|exact B]].
pose proof Linked as((Range & Pos & _ & [_ Count] & _) & _);unfold load_table,gas_cell in *;rewrite Count in B;
change(N.of_nat n<=w2n count-w2n saved)in B.
pose proof(table_array_capacity _ _ _ _ Range).
lia.
Qed.
End Qzeba.

Module Qzebb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz1 Qzdab Qz1e Qz81 Qz18 Qz89c Qz869 Qz6f5 Qz85f Qz161.
Open Scope N_scope.

Import Qzc Qz10 Qzeb9 Qzeb3 Qzeb2 Qzead Qzdb1 Qzeba Qz158 Qzc08 Qzc06 Qz508 Qzcb Qz162 Qzd4 Qz51e.
Lemma linked_row_journal_memory {F}(s:state 64 F)r:
linked_or_empty s r ->@journal_memory F(table_address r)(n2w(table_bytes r))(memory s).
Proof.
intros[Empty|(pos & next & live & tag & slots & root & P & _ & _ & _ & _ & _ & _ & Linked & _)].
- left;unfold load_table,root_known_empty,gas_cell in *;rewrite Empty;reflexivity.
- right;exists s,(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),root,pos,(array_capacity(table_arrays_at r)),live,tag;auto.
Qed.
End Qzebb.

Module Qzebc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Import Qz572 Qzea9 Qzeab Qzeac Qzd9b Qze94 Qzd97 Qzd91 Qzd8a Qzd8d Qz582 Qze95 Qz16b Qz158.
Import Qzea8 Qzead Qzeaf.
Import Qz85d Qzeb0 Qzeb1 Qzeb2 Qze9d.
Import Qzeb3 Qze98 Qzebb Qz163 Qz161 Qz14b.
Definition truncate_row {F}(s:state 64 F)hp r:=reusable_instance_ready s hp r /\linked_or_empty s r.
Lemma truncate_row_data {F}(s t:state 64 F)hp r:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->truncate_row s hp r ->truncate_row t hp r.
Proof.
intros M D B ((Base & Width & Wide & Rep) & L);split.
- split;[exact Base|split;[exact Width|split;[exact Wide|]]];apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _)Width eq_refl D B);intros;now rewrite M.
- destruct L as[Empty|(pos & next & live & tag & slots & root & Pos & Linked)];[left;unfold root_known_empty,gas_cell in *;now rewrite M|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(linked_row_memory_frame s t _ _ _ _ _ _ _ M D B Linked)].
Qed.
Lemma truncate_row_frame {F}(s t:state 64 F)hp r:state_frame t=state_frame s ->truncate_row s hp r ->truncate_row t hp r.
Proof. intro E;apply(truncate_row_data s t hp r (f_equal (@memory 64 F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)). Qed.
Theorem truncate_body_row {F}(s t:state 64 F)hp r:
mapped s ->has_word s(strlit "t")(table_address r) ->truncate_row s hp r ->evaluate(truncate_body,s)=(None,t) ->
locals t=locals s /\truncate_row t hp r.
Proof.
intros M T Live Run;destruct(actual_truncate_deletion s t(proj1 M)Run)as(Loc & ret & (args & ls & sh & en & last & Lookup & At & Vars & Del & End & Tab) & _).
split;[exact Loc|];destruct(truncate_row_frame s en hp r At Live)as(Ready & Links).
assert(Code:code en=guest_table)by(rewrite(f_equal (@code 64 F)At:code en=code s);exact(proj1 M)).
destruct(linked_member_delete en last hp r ret Ready Links Code (Tab _ T)Del)as(Rep & Shape).
apply(truncate_row_frame last t hp r End);split;[destruct Ready as(Base & Width & Wide & _);exact(conj Base(conj Width(conj Wide Rep)))|exact Shape].
Qed.
Theorem reached_truncate_row {F}(s t:state 64 F)hp r saved:
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "n")saved ->truncate_row s hp r ->truncate_reached s t ->
mapped t /\has_word t(strlit "t")(table_address r) /\has_word t(strlit "n")saved /\truncate_row t hp r.
Proof.
intros M T N Live Reach;induction Reach as[|st u Path IH On Body];[auto|].
destruct IH as(Map & Tab & Cut & Row).
assert(Dec:truncate_row(dec_clock st)hp r)by(apply(truncate_row_frame st _ hp r);[unfold state_frame,dec_clock;destruct st;reflexivity|exact Row]).
destruct(truncate_body_row (dec_clock st)u hp r Map Tab Dec Body)as(Loc & Kept).
split;[exact(mapped_preserved _ _ _ _ Body Map)|split;[unfold has_word;rewrite Loc;exact Tab|split;[unfold has_word;rewrite Loc;exact Cut|exact Kept]]].
Qed.
End Qzebc.

Module Qzebd.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Theorem empty_linked_set {F}(s t:state 64 F)hp r value ret:
reusable_instance_ready s hp r ->root_known_empty s(table_address r) ->mapped s ->has_word s(strlit "t")(table_address r) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\truncate_row t hp r.
Proof.
intros (Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape) Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
assert(Post:globals t=globals s /\exists frontier idx rest,linked_row_at t r(n2w 1)frontier(fun j=>j=idx)(fun _=>n2w(table_bytes r*8))rest idx).
{ destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold pool_balance in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:table_contents s hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(fresh_first_linked_set s t r hp value ret Fresh Empty M T V Run)as(G & L);split;[exact G|do 3 eexists;exact L].
- assert(Pool':free_node_pool s(table_address r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j [B _];split;[exact B|tauto]. }
destruct(recycled_empty_set s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx) M T V Empty Run)as(G & L);split;[exact G|do 3 eexists;exact L]. }
destruct Post as(G & frontier & idx & rest & L);split;[exact G|split].
- split;[exact Base|split;[exact Width|split;[exact Wide|eapply linked_contents;[exact Min|exact Ak|exact An|exact Ao|exact End| |exact L];reflexivity]]].
- right;do 6 eexists;split;[|exact L];reflexivity.
Qed.
End Qzebd.

Module Qzebe.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz514.
Import Qz50f Qz5b1 Qz5b0.
Import Qz521 Qz670 Qz634 Qz63e.
Lemma fresh_first_arm_segment {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros base bytes cell (HT & KS & NS & OS) (Lo & Hi).
unfold segment_apart in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt nodes);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
apply(unused_leaf_write_exclusions entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell).
- destruct KS as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Ix);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(outside_array_excludes_node tab nodes order cap idx cell (proj1 Layout) Ix);unfold outside_array;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(order_slot_unsigned order pos cap OR Pos)in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
Theorem fresh_empty_set_segment {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
intros base bytes cell Apart Within;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(fresh_first_arm_segment st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R base bytes cell Apart Within).
Qed.
End Qzebe.

Module Qzebf.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz500 Qz593 Qz151.
Import Qz530 Qz52d Qz507 Qz52f.
Import Qz633.
Theorem recycled_leaf_write_exclusions {F} (s t:state 64 F) tab free next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride -> free<>n2w 0 -> w2n free<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n free*stride \/ w2n keys+w2n free*stride+size<=w2n a) ->~internal_cells nodes free a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 free (or_introl eq_refl)) as (Fd & Fv).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node) as (-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap free LayoutP Ix) as Ready.
intros a Away Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(constructed_leaf_outside_writes pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail a Away Out E D).
Qed.
End Qzebf.

Module Qzec0.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzebf Qz63e Qz670.
Theorem recycled_first_arm_segment {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Inside _] TailFree];subst.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(PoolEn:free_node_pool entry tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(recycled_first_leaf entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)
as(Id & G & Lay & H & New & B & Tag & Cell & Back & Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros base bytes cell (HT & KS & NS & OS) (Lo & Hi).
unfold segment_apart in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ns);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
apply(recycled_leaf_write_exclusions entry z tab i next size stride ks ns ord(n2w 0)cap value _ M eq_refl eq_refl Head Nz ltac:(lia) ltac:(change(0<cap);lia) Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(outside_array_excludes_node tab ns ord cap i cell (proj1 Layout) ltac:(lia));unfold outside_array;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(order_slot_unsigned ord(n2w 0)cap OR (N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End Qzec0.

Module Qzec1.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzec0 Qz670.
Theorem recycled_empty_set_segment {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[res|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab i next cap stride)by(unfold node_header,gas_cell;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab ks ns ord(n2w 0)size stride cap)by(change(insertion_table_layout z tab ks ns ord(n2w 0)size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
assert(Pool0:free_node_pool st0 tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s st0 _ _ _ _ _ Mem Dom Pool)).
intros base bytes cell Away In;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(recycled_first_arm_segment st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max (mapped_preserved _ entry _ _ Call M) T0 V0 R base bytes cell Away In).
Qed.
End Qzec1.

Module Qzec2.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebe Qzec1 Qz670.
Theorem empty_set_preserves_segment {F}(s t:state 64 F)hp r value ret:
reusable_instance_ready s hp r ->root_known_empty s(table_address r) ->mapped s ->has_word s(strlit "t")(table_address r) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,let a:=table_arrays_at r in table_outside_segment base bytes (table_address r)(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros (Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape) Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
intros base bytes cell a Apart Within;destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold pool_balance in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
exact(fresh_empty_set_segment s t (table_address r)(n2w 1)(table_bytes r)(table_stride r)(array_keys a)(array_nodes a)(array_order a)(n2w 0)(array_capacity a)value ret M T V Empty Head(proj2 Nx) ltac:(change(0<array_capacity a);unfold a;lia) Lay Run base bytes cell Apart Within).
- assert(Pool':free_node_pool s(table_address r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j [B _];split;[exact B|tauto]. }
exact(recycled_empty_set_segment s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx) M T V Empty Run base bytes cell Apart Within).
Qed.
End Qzec2.

Module Qzec3.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz52f Qz52d.
Import Qz530 Qz52c Qz521 Qz505.
Import Qz151 Qzea5.
Theorem recycled_leaf_old_records {F} (s t:state 64 F) tab next successor frontier size stride keys nodes order pos cap value ret :
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab next frontier cap stride ->next<>n2w 0 ->valid_field s nodes next 0 successor ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros M T V H NZ Link B P Lay Run;destruct(recycled_leaf_effect s t tab next successor frontier size stride keys nodes order pos cap value ret M T V H NZ Link B P Lay Run) as (_ & _ & _ & _ & Keep).
pose proof(proj1 Lay) as R;pose proof R as (Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off) by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64) with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w) by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(node_field_word nodes i(n2w off))) by(rewrite(bounded_node_field nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(compacted_node_separate tab nodes order cap i i pos off R I I ltac:(lia) Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros (k & In & Eq);apply D;exact(proj1(node_address_unique nodes order cap i next off k NR I B Small ltac:(cbn [List.In] in In;lia) Eq)).
- intros j Earlier;assert(J:w2n j<=cap) by lia.
assert(Adr:w2n(order_slot order j)=w2n order+w2n j*8) by exact(order_slot_unsigned _ _ _ OR J).
assert(A:w2n nodes<=w2n(order_slot order j)) by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+ intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k R B B J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
+ intro Eq;apply(f_equal w2n) in Eq;rewrite Adr,(order_slot_unsigned _ pos _ OR ltac:(lia)) in Eq;lia.
Qed.
End Qzec3.

Module Qzec4.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz504 Qz50f.
Import Qz151 Qz593 Qz500 Qz550.
Theorem recycled_internal_effect {F} (s t:state 64 F) tab nodes next successor bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 72 next ->next<>n2w 0 ->valid_field s nodes next 0 successor ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes next(n2w k))) /\forall a,memory t a=initialized_word internal_fields nodes next bit a
(if decide(a=(tab+n2w 72)%w) then Word successor else memory s a).
Proof.
intros C T Bit [D H] NZ Link Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocate_free_node_head entry z tab nodes next successor id C Ns Link eq_refl D H NZ Call) as (_ & Count).
destruct(allocate_free_node_result entry z tab next id eq_refl D H NZ Call) as (-> & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 72)%w) by(intro Eq;pose proof(proj1(offset_equal tab 40 72 ltac:(reflexivity) ltac:(reflexivity)) Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->);change(eval pre(table_arg 40)=Some v) in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")next) by apply bind_same.
assert(Dom:forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes next(n2w k))).
{ intros k In;change(memaddrs entry(node_field_word nodes next(n2w k)));rewrite <-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(node_field_word nodes next(n2w k))).
apply(initialize_node_domains internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init k In). }
destruct(initialize_node_contents internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init) as (-> & Mem).
split;[reflexivity|split;[exact Dom|intros a]];change(memory(last) a=initialized_word internal_fields nodes next bit a (if decide(a=(tab+n2w 72)%w) then Word successor else memory s a));rewrite Mem;change(memory stores a) with (memory z a).
destruct(decide(a=(tab+n2w 72)%w)) as [->|Ne];[unfold gas_cell in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End Qzec4.

Module Qzec5.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz504 Qz50f.
Import Qz510 Qz52c Qz521 Qz505.
Import Qz151 Qz52d Qzec4.
Theorem recycled_internal_frame {F} (s t:state 64 F) tab nodes order next successor cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 72 next ->next<>n2w 0 ->valid_field s nodes next 0 successor ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_link t nodes next 24 bit /\
(forall off,off<64 ->gas_cell t tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros Layout Next Code T Bit Head NZ Link Ns Run;pose proof Layout as (Lo & NR & OR).
destruct(recycled_internal_effect s t tab nodes next successor bit ret Code T Bit Head NZ Link Ns Run) as (Id & Dom & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 72)%w ->~internal_cells nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,initialized_word_elsewhere by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold node_link;rewrite Mem,checked_internal_field by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(offset_equal tab off 72 ltac:(change(off<18446744073709551616);lia) ltac:(reflexivity))) in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32) by(cbn [List.In] in In;lia).
exact(header_outside_nodes tab nodes cap next (n2w k) off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia]) ltac:(lia) Eq).
- split.
+ intros i off I Diff O;apply Keep.
* intro Eq;apply (header_outside_nodes tab nodes cap i (n2w off) 72 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia]) ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(node_address_unique nodes order cap i next off k NR I Next O ltac:(cbn [List.In] in In;lia) Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ OR J) in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 72:word 64)) with 72 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k Layout Next Next J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
Qed.
End Qzec5.

Module Qzec6.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qzd92 Qzda1 Qzd9b Qz866 Qzd91.
Import Qzec4 Qzec5.
Theorem linked_available_internal_insert {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
(unused_node_header s tab ni(n2w cap) \/ (leaf_table_slot s tab 72 ni /\ exists successor,valid_field s nodes ni 0 successor)) ->code s=guest_table ->has_word s(strlit "d")d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ lookup_word(memory s)nodes i 16=j) ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;destruct Head as [H|(H & successor & Link)].
- apply(unused_internal_domains entry z tab nodes ni (n2w cap) d id Code eq_refl eq_refl H Ix Ns Call);cbn [List.In];intuition congruence.
- destruct(recycled_internal_effect entry z tab nodes ni successor d id Code eq_refl eq_refl H IZ Link Ns Call) as (_ & D & _);apply D;cbn [List.In];intuition congruence. }
assert(Effects:id=ValWord ni /\ node_link z nodes ni 24 d /\
(forall off,off<64 ->gas_cell z tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>ni ->off<32 ->memory z(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory z(order_slot order j)=memory s(order_slot order j))).
{ destruct Head as [H|(H & successor & Link)].
- exact(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl H Ns Call).
- exact(recycled_internal_frame entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl H IZ Link Ns Call). }
destruct Effects as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(linked_journal_table fin tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)).
apply(general_splice_linked pre fin tab nodes order keys size stride cap root count ni nl n p d live tag ret Lay).
- destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell].
- exact Tr.
- exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) Top Field).
- exact BL.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- split;[exact Internal|rewrite Dom;apply Domain;auto].
- destruct TL as (Val & M);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact M].
- unfold node_word;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Ord.
- rewrite Dom;apply Domain;auto.
- rewrite Dom;apply Domain;auto.
- intros j J;destruct(Entries j J) as(i & E & Kind & Pos);exists i;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|].
split;[exact Kind|]. unfold lookup_word;destruct Kind as[(V & _)| ->].
+ rewrite(Field i 16 V eq_refl);exact Pos.
+ change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Pos.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.

Theorem linked_internal_insert {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ lookup_word(memory s)nodes i 16=j) ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
exact(linked_available_internal_insert s t tab nodes order keys size stride cap root count ni nl n p d live tag ret
Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict (or_introl Head) Code Bit TL Ord Entries T L N P Run).
Qed.
End Qzec6.

Module Qzec7.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qzea5 Qzec3 Qzea4.
Import Qzec6 Qzd9b Qzd92 Qzd91 Qz866.
Theorem recycled_pair_insert {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab next frontier cap stride ->valid_field s nodes next 0 successor ->
((successor=n2w 0 /\ ni=frontier) \/ (successor=ni /\ exists tail,valid_field s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni next)(inserted_tag tag ni next d bits).
Proof.
intros count bits Lay ((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items) Head Link Mode B BI Dist IZ Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links) as NZ.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(recycled_leaf_layout entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(recycled_leaf_effect entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Tag & E1 & Back & KeepHeader & _).
destruct(recycled_leaf_old_records entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap) \/ (leaf_table_slot pre tab 72 ni /\ exists tail,valid_field pre nodes ni 0 tail)).
{ destruct Mode as [(-> & ->)|(-> & tail & Val)].
- left;intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as (Read & D);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(linked_journal_table fin tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)).
apply(linked_available_internal_insert pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(KeepHeader 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root).
- exact Tr.
- exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) (proj1(proj2 Tree)) Field).
- exact B.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply bind_other;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(node_word z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
+ destruct(Items j Prior) as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold lookup_word;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold lookup_word,node_link in *;change(memory pre) with (memory z);rewrite Back;reflexivity.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qzec7.

Module Qzec8.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Definition second_node(frontier:word 64)(rest:list(word 64)):=match rest with []=>frontier|j::_=>j end.
Definition after_recycled_frontier(frontier:word 64)(rest:list(word 64)):=match rest with []=>(frontier+n2w 1)%w|_=>frontier end.
Lemma pool_node_domain {F}(s:state 64 F)r j:
let a:=table_arrays_at r in let tab:=table_address r in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
mapped s ->sourceBase<=w2n tab ->aligned 3 ns ->array_ranges tab ns ord cap ->w2n j<=cap ->memaddrs s(node_field_word ns j(n2w 0)).
Proof.
intros a tab ns ord cap M Low Align R B;pose proof(range_nodes_separated _ _ _ _ R)as Sep;destruct R as(Floor & NR & OR).
rewrite(proj2 M);apply heap_word_access.
- rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);lia.
- rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n heap_limit)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(node_field_word ns j(n2w 0))mod 8=0).
rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n j*32+0)with(w2n ns+(w2n j*4)*8)by lia;rewrite N.Div0.mod_add;exact Align.
Qed.
Theorem recycled_pair_from_pool {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab ns ord(splice_root p ni root)(n2w size)(pos+n2w 1)%w cap(inserted_live live ni i)(inserted_tag tag ni i d bits) /\
pool_balance(pos+n2w 1)%w(after_recycled_frontier frontier rest)(tl rest) /\w2n(after_recycled_frontier frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos (Lay & Head & (Free & ND & All & Link & More) & Bal & Nx & Bound & Linked & _) Sub Path Cut M T D V N P Run.
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead] Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:array_ranges tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_ & Nodes & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold pool_balance in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((pool_head rest=n2w 0 /\ni=frontier) \/ (pool_head rest=ni /\exists tail,valid_field s ns ni 0 tail)) /\
w2n ni<=cap /\ni<>i /\ni<>n2w 0 /\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap /\frontier<>i /\frontier<>n2w 0 /\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ] Later];subst;destruct More as(JLink & Links);unfold ni,second_node;split.
+ right;split;[reflexivity|exists(pool_head rest);split;[exact JLink|exact(pool_node_domain s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+ split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode & IB & Dist & IZ & NotLive).
split;[exact(recycled_pair_insert s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(pool_head rest)frontier ni n p d live tag value ret Lay Linked Head L Mode ltac:(lia) IB Dist IZ Room Nz NotLive Dead Sub Path Cut M T D V N P Run)|].
assert(Inc:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite frame_slot_offset by lia;reflexivity).
unfold pool_balance;rewrite Inc;assert(E:(w2n pos+1=?0)=false)by(apply N.eqb_neq;lia);rewrite E;destruct rest as[|j rest].
- change(w2n frontier=2*w2n pos+1)in Bal;unfold after_recycled_frontier;rewrite frame_slot_offset by lia;unfold cap,array_capacity in *;cbn[tl length];lia.
- change(w2n frontier=2*w2n pos+N.of_nat(S(S(length rest))))in Bal;rewrite !Nat2N.inj_succ in Bal;change(w2n frontier=2*(w2n pos+1)+N.of_nat(length rest) /\w2n frontier<=cap);lia.
Qed.
End Qzec8.

Module Qzec9.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzec8 Qzec5 Qzec4.
Theorem recycled_internal_pool {F}(s t:state 64 F)r pos next i rest live bit ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord pos size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next live(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\insertion_table_layout t tab ks ns ord pos size stride cap /\
node_header t tab(pool_head rest)next cap stride /\free_node_pool t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head (Free & ND & All & Link & Tail) Max M T Bit Run.
inversion All as[|? ? [Ix Dead] Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
destruct(recycled_internal_frame s t tab ns ord i(pool_head rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id & Mark & Fields & Old & Orders).
destruct(recycled_internal_effect s t tab ns i(pool_head rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_ & _ & Mem).
pose proof(range_nodes_separated _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->gas_cell t tab off=if decide((tab+n2w off)%w=(tab+n2w 72)%w)then Word(pool_head rest)else gas_cell s tab off).
{ intros off Small;unfold gas_cell;rewrite Mem,initialized_word_elsewhere;[reflexivity|].
intros(k & In & Eq);exact(header_outside_nodes tab ns cap i(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity) Small Eq). }
assert(Slot:forall off w,off<88 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff [D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply offset_equal in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:node_header t tab(pool_head rest)next cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- split;[rewrite Dom;exact(proj1 Free)|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB & JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(pool_links_frame s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End Qzec9.

Module Qzeca.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzec8 Qzec5 Qzec4.
Import Qz510.
Lemma unused_internal_pool {F}(s t:state 64 F)r pos next live bit ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\insertion_table_layout t tab ks ns ord pos size stride cap /\
node_header t tab(n2w 0)(next+n2w 1)%w cap stride /\free_node_pool t tab ns(next+n2w 1)%w live [].
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
assert(U:unused_node_header s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_ & N & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(unused_internal_words s t tab ns next(n2w cap)bit ret(proj1 M) T Bit U ltac:(now rewrite C) Ns Run)as(Id & Mem).
pose proof(range_nodes_separated _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->gas_cell t tab off=if decide((tab+n2w off)%w=(tab+n2w 64)%w)then Word(next+n2w 1)%w else gas_cell s tab off).
{ intros off Small;unfold gas_cell;rewrite Mem,initialized_word_elsewhere;[reflexivity|].
intros(k & In & Eq);exact(header_outside_nodes tab ns cap next(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity) Small Eq). }
assert(Slot:forall off w,off<88 ->off<>64 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff [D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply offset_equal in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:node_header t tab(n2w 0)(next+n2w 1)%w cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- apply Slot;[lia|discriminate|apply Head;auto].
- split;[rewrite Dom;exact(proj1(Head 64 next ltac:(auto)))|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[constructor|split;constructor]].
Qed.
End Qzeca.

Module Qzecb.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzec8 Qz63f Qz531 Qz512.
Theorem relink_pool {F}(s t:state 64 F)r count next live slots ni nl n p ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord count size stride cap ->node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab ns next live slots ->w2n next<=cap+1 ->
live ni ->live nl ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
insertion_table_layout t tab ks ns ord count size stride cap /\node_header t tab(pool_head slots)next cap stride /\free_node_pool t tab ns next live slots.
Proof.
intros a tab ks ns ord size stride cap Layout Head (Free & ND & All & Links) Max Li Ll Ln Bi Bl Bn Bp T I L N P Run.
pose proof Layout as(R & KF & KN & Pos & W & Len & Str & Key & Ns & Count & Ord);pose proof R as(HR & NR & OR).
assert(Read:eval s(table_arg 40)=Some(ValWord ns))by(exact(header_read_at s tab 40 ns T (proj1 Ns)(proj2 Ns))).
pose proof(range_nodes_separated _ _ _ _ R)as Sep.
assert(Slot:forall off w,off+8<=88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff [D V];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
assert(Dist:(tab+n2w off)%w<>(tab+n2w 56)%w)by(intro E;apply offset_equal in E;[lia|change(off<18446744073709551616);lia|reflexivity]).
assert(Away:Qz63e.outside_array (tab+n2w off)%w ns((cap+1)*32))by(left;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia).
unfold gas_cell;rewrite(relink_outside_regions s t tab ns ord cap ni nl n p ret (tab+n2w off)%w R Dist Away Bi Bl Bn Bp T Read I L N P Run);exact V. }
assert(H:node_header t tab(pool_head slots)next cap stride).
{ intros off v Case;apply Slot;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|exact(Head off v Case)]. }
split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]].
split;[apply H;left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(pool_links_frame s t ns slots Links);intros j J;rewrite Forall_forall in All;destruct(All j J)as(JB & Dead);assert(BJ:w2n j<=cap)by lia.
destruct(insertion_relink_values s t tab ns ni nl n p ret T Read I L N P Run (node_field_word ns j(n2w 0)))as[Same|(v & Val & In)];[exact Same|exfalso].
assert(Hdr:(tab+n2w 56)%w<>node_field_word ns j(n2w 0))by(exact(header_outside_nodes tab ns cap j(n2w 0)56 Sep BJ eq_refl eq_refl)).
unfold relink_word_pairs in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with node_field_word _ ?i (n2w ?k)=_=>destruct(node_address_unique ns ord cap i j k 0 NR ltac:(assumption) BJ ltac:(reflexivity) ltac:(reflexivity) Eq)as[EI EO];first[discriminate EO|subst j;contradiction]end.
Qed.
End Qzecb.

Module Qzecc.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qzec8 Qzec9 Qzeca.
Lemma weaken_pool_live {F}(s:state 64 F)tab ns next live more slots:
free_node_pool s tab ns next live slots ->(forall j,more j ->live j) ->free_node_pool s tab ns next more slots.
Proof. intros(H & U & All & Links) Sub;split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros j(B & Dead);split;[exact B|auto]. Qed.
Theorem available_internal_pool {F}(s t:state 64 F)r count frontier live nl rest d ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in let ni:=second_node frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord count size stride cap ->
node_header s tab(pool_head rest)frontier cap stride ->free_node_pool s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\insertion_table_layout t tab ks ns ord count size stride cap /\
node_header t tab(pool_head(tl rest))(after_recycled_frontier frontier rest)cap stride /\
free_node_pool t tab ns(after_recycled_frontier frontier rest)(inserted_live live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni Low Al Layout Head Pool Max M T D Run;destruct rest as[|j tail].
- exact(unused_internal_pool s t r count frontier (inserted_live live ni nl) d ret Layout Head Max M T D Run).
- destruct(recycled_internal_pool s t r count frontier j tail (fun i=>live i \/i=nl)d ret Low Al Layout Head Pool Max M T D Run)as(Id & Lay & H & New).
split;[exact Id|split;[exact Lay|split;[exact H|]]];apply(weaken_pool_live t tab ns frontier _ _ tail New).
unfold ni,second_node,inserted_live;tauto.
Qed.
End Qzecc.

Module Qzecd.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qzec8 Qzec9 Qzeca.
Import Qzea8 Qzecb Qzecc.
Theorem insertion_internal_pool {F}(s t:state 64 F)r count frontier live nl rest n p d ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in let ni:=second_node frontier rest in let next:=after_recycled_frontier frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord count size stride cap ->
node_header s tab(pool_head rest)frontier cap stride ->free_node_pool s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
insertion_table_layout t tab ks ns ord count size stride cap /\node_header t tab(pool_head(tl rest))next cap stride /\
free_node_pool t tab ns next(inserted_live live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(available_internal_pool entry z r count frontier live nl rest d id Low Al Layout Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool) Max M eq_refl eq_refl Call)as(-> & Lay & H & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns next (inserted_live live ni nl)(tl rest))by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "ni")ni)by(apply bind_same).
assert(Lp:has_word pre(strlit "nl")nl)by(apply bind_other;[discriminate|exact L]).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Z:inserted_live live ni nl ni)by(right;left;reflexivity).
assert(Y:inserted_live live ni nl nl)by(right;right;reflexivity).
assert(X:inserted_live live ni nl n)by(left;exact Ln).
destruct(relink_pool pre fin r count next (inserted_live live ni nl)(tl rest) ni nl n p ret Lay H PoolPre Max' Z Y X BI BL BN BP Tp Ip Lp Np Pp Tail)as(Lt & Ht & End).
split;[exact Lt|split;[exact Ht|exact(pool_memory_frame fin (leave_local s fin (strlit "ni")) tab ns next (inserted_live live ni nl)(tl rest) eq_refl eq_refl End)]].
Qed.
End Qzecd.

Module Qzece.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzec8 Qzec3.
Theorem recycled_leaf_pool {F}(s t:state 64 F)r pos next i rest live value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord pos size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next live(i::rest) ->
w2n next<=cap ->w2n pos<cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\insertion_table_layout t tab ks ns ord(pos+n2w 1)%w size stride cap /\
node_header t tab(pool_head rest)next cap stride /\free_node_pool t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head (Free & ND & All & Link & Tail) Max Pos M T V Run.
inversion All as[|? ? [Ix Dead] Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al(proj1 Layout)B)]).
destruct(recycled_leaf_layout s t tab i(pool_head rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Id & G & H & Lay).
destruct(recycled_leaf_old_records s t tab i(pool_head rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Old & _).
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|]]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB & JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(pool_links_frame s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End Qzece.

Module Qzecf.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzebf Qz63e Qz670.
Theorem recycled_leaf_segment {F}(s t:state 64 F) tab i next size stride ks ns ord pos cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab i next cap stride -> i<>n2w 0 -> w2n i<=cap -> w2n pos<cap ->
insertion_table_layout s tab ks ns ord pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->
contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Nz Ix P Layout Call base bytes cell (HT & KS & NS & OS) (Lo & Hi).
unfold segment_apart in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ns);lia);lia. }
apply(recycled_leaf_write_exclusions s t tab i next size stride ks ns ord pos cap value ret M T V Head Nz Ix P Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(outside_array_excludes_node tab ns ord cap i cell (proj1 Layout) Ix);unfold outside_array;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(order_slot_unsigned ord pos cap OR ltac:(lia))in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End Qzecf.

Module Qzed0.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzec8 Qzec5 Qzec4.
Import Qz670 Qz510 Qz63e.
Lemma unused_internal_segment {F}(s t:state 64 F)r pos next bit ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
assert(U:unused_node_header s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_ & N & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(unused_internal_words s t tab ns next(n2w cap)bit ret(proj1 M) T Bit U ltac:(now rewrite C) Ns Run)as(Id & Mem).
intros base bytes cell (HT & KS & NS & OS) (Lo & Hi);unfold segment_apart in HT,NS.
rewrite Mem,initialized_word_elsewhere.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(destruct R as(H & _);pose proof(w2n_lt ns);lia);destruct R as(H & _);lia|reflexivity].
- apply(outside_array_excludes_node tab ns ord cap next cell R B);unfold outside_array;lia.
Qed.
Theorem recycled_internal_segment {F}(s t:state 64 F)r pos next i rest live bit ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord pos size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next live(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head (Free & ND & All & Link & Tail) Max M T Bit Run.
inversion All as[|? ? [Ix Dead] Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
destruct(recycled_internal_frame s t tab ns ord i(pool_head rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id & Mark & Fields & Old & Orders).
destruct(recycled_internal_effect s t tab ns i(pool_head rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_ & _ & Mem).
intros base bytes cell (HT & KS & NS & OS) (Lo & Hi);unfold segment_apart in HT,NS.
rewrite Mem,initialized_word_elsewhere.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(destruct R as(H & _);pose proof(w2n_lt ns);lia);destruct R as(H & _);lia|reflexivity].
- apply(outside_array_excludes_node tab ns ord cap i cell R B);unfold outside_array;lia.
Qed.
End Qzed0.

Module Qzed1.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qzec8 Qzec9 Qzeca.
Import Qzea8 Qzecb Qzecc.
Import Qz670 Qz63f Qzed0.
Theorem insertion_internal_segment {F}(s t:state 64 F)r count frontier live nl rest n p d ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in let ni:=second_node frontier rest in let next:=after_recycled_frontier frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord count size stride cap ->
node_header s tab(pool_head rest)frontier cap stride ->free_node_pool s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(available_internal_pool entry z r count frontier live nl rest d id Low Al Layout Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool) Max M eq_refl eq_refl Call)as(-> & Lay & H & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns next (inserted_live live ni nl)(tl rest))by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "ni")ni)by(apply bind_same).
assert(Lp:has_word pre(strlit "nl")nl)by(apply bind_other;[discriminate|exact L]).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
intros base bytes cell Apart Own.
transitivity(memory pre cell).
- pose proof Lay as(R & _ & _ & _ & _ & _ & _ & _ & Ns & _).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns))by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
destruct Apart as(HT & _ & NS & _);destruct Own as(Lo & Hi);unfold segment_apart in HT,NS.
assert(Root:cell<>(tab+n2w 56)%w).
{ intro Eq;apply(f_equal w2n)in Eq;change(array_ranges tab ns ord cap)in R;destruct R as(HR & _);rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ns);lia);lia. }
assert(Area:Qz63e.outside_array cell ns((cap+1)*32))by(unfold Qz63e.outside_array;lia).
exact(relink_outside_regions pre fin tab ns ord cap ni nl n p ret cell R Root Area BI BL BN BP Tp Read Ip Lp Np Pp Tail).
- change(memory z cell=memory entry cell);destruct rest as[|j tail].
+ exact(unused_internal_segment entry z r count frontier d _ Layout Head Max M eq_refl eq_refl Call base bytes cell Apart Own).
+ exact(recycled_internal_segment entry z r count frontier j tail (fun j=>live j \/j=nl)d _ Low Al Layout Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call base bytes cell Apart Own).
Qed.
End Qzed1.

Module Qzed2.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qzea8 Qzecd Qzece Qzec8.
Import Qz670 Qzecf Qzed1.
Definition read_table_word {F}(s:state 64 F)tab off:word 64:=theWord(gas_cell s tab off).
Definition read_table_instance {F}(s:state 64 F)tab:=Build_table_instance tab(w2n(read_table_word s tab 0))(w2n(read_table_word s tab 8)/8)
(Build_table_arrays(read_table_word s tab 32)(read_table_word s tab 40)(read_table_word s tab 48)(w2n(read_table_word s tab 80)/2)).
Lemma read_reusable_instance {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->read_table_instance s(table_address r)=r.
Proof.
destruct r as[tab size lanes [ks ns ord half]];intros(_ & _ & _ & Min & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
change(insertion_table_layout s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
destruct Lay as((HR & NR & OR) & KL & KN & P & W & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
change(node_header s tab(pool_head slots)next(2*half)(8*lanes))in Head.
pose proof(proj2(Head 80 (n2w(2*half))ltac:(auto)))as Cap.
unfold read_table_instance,read_table_word;cbn[table_address];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n heap_limit)with 2952790016 in OR.
assert(Bounds:size<dimword 64 /\8*lanes<dimword 64 /\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma reusable_address_unique {F}(s:state 64 F)hp stop a b:
reusable_instance_ready s hp a ->reusable_instance_ready s stop b ->table_address a=table_address b ->a=b.
Proof. intros A B Same;rewrite <-(read_reusable_instance s hp a A),<-(read_reusable_instance s stop b B);now rewrite Same. Qed.
End Qzed2.

Module Qzed3.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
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
Definition linked_access_group {F}(s:state 64 F) hp msg (other:list table_instance):=
exists account storage, List.Forall2(represents_block_row s msg)message_access_rows [account;storage] /\
linked_or_empty s account /\linked_or_empty s storage /\
exists owns,reusable_instance_group s hp owns(other++[account;storage]) /\
List.NoDup(map table_address(other++[account;storage])).
Lemma linked_access_snapshot {F}(s:state 64 F) hp msg child other:
linked_access_group s hp msg other ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->
load_table(memory s)child 176=load_table(memory s)msg 160 ->
exists account storage,table_address account=load_table(memory s)child 168 /\table_address storage=load_table(memory s)child 176 /\
table_bytes account=20 /\table_bytes storage=52 /\truncate_row s hp account /\truncate_row s hp storage /\
apart_from(instance_segments storage)account.
Proof.
intros(a & b & Rows & A & B & owns & (Items & Apart) & Unique) Ca Cb.
inversion Rows as[|? ? ? ? RA Rest];subst;inversion Rest as[|? ? ? ? RB End];subst.
destruct RA as((Da & Sa) & Wa & _),RB as((Db & Sb) & Wb & _).
change(gas_cell s msg 152=Word(table_address a))in Sa.
change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a (other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ib:List.In b (other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ne:table_address a<>table_address b).
{ rewrite map_app in Unique;change(List.NoDup(map table_address other++[table_address a;table_address b]))in Unique.
apply(List.NoDup_remove_2 (map table_address other)[table_address b](table_address a))in Unique.
intro E;apply Unique;apply in_or_app;right;cbn;auto. }
exists a,b;rewrite Ca,Cb;unfold load_table,gas_cell in *;rewrite Sa,Sb.
repeat first[reflexivity|exact Wa|exact Wb|exact A|exact B|apply(proj1(Items a Ia))|apply(proj1(Items b Ib))|exact(Apart a b Ia Ib Ne)|split].
Qed.
End Qzed3.

Module Qzed4.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzda5 Qzda4.
Lemma linked_ready_from_row {F}(s:state 64 F)r pos next live tag root:
let a:=table_arrays_at r in linked_row_at s r pos next live tag [] root ->
linked_ready s(table_address r)(array_keys a)(array_nodes a)(array_order a)(table_bytes r)(table_stride r)(array_capacity a)pos next.
Proof.
intros a(Lay & Head & Pool & Balance & Nx & Bound & Journal & Part & Prefix).
split;[exact(conj Lay Head)|exists root,live,tag;split;[exact(conj(conj(proj1 Journal)(conj Part Prefix)) Journal)|exact Bound]].
Qed.
Lemma linked_ready_to_row {F}(s:state 64 F)r pos next:
let a:=table_arrays_at r in
linked_ready s(table_address r)(array_keys a)(array_nodes a)(array_order a)(table_bytes r)(table_stride r)(array_capacity a)pos next ->
pool_balance pos next [] ->0<w2n next<=array_capacity a ->
exists live tag root,linked_row_at s r pos next live tag [] root.
Proof.
intros a ((Lay & Head) & root & live & tag & ((Index & Part & Prefix) & Journal) & Bounds) Balance Nx.
exists live,tag,root;split;[exact Lay|split;[exact Head|split;[apply(fresh_empty_pool s _ _ _ _ _ live Head)|]]].
exact(conj Balance(conj Nx(conj Bounds(conj Journal(conj Part Prefix))))).
Qed.
End Qzed4.

Module Qzed5.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzed4 Qzda5 Qzda8 Qzda9 Qz5b9 Qz66e.
Definition relocated_row r keys nodes order:=
Build_table_instance(table_address r)(table_bytes r)(table_lanes r)
(Build_table_arrays keys nodes order(array_capacity(table_arrays_at r))).
Theorem growing_set_row {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let cap:=array_capacity a in let size:=table_bytes r in
reusable_instance_ready s hp r ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier=cap ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qzc08.table_stride r)key size ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size (Base & Width & Wide & Min & Ak & An & Ao & End & Rep) Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
destruct(resident_linked_set s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qzc08.table_stride r)(table_lanes r)cap frontier value key ret Ready (proj1 Nx) AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns & ord & New & ks' & ns' & ord' & stop & KCell & NCell & OCell & Aks & Ans & Aord & Hp & Stop & Top)].
- left;destruct(linked_ready_to_row t r pos frontier Same Bal Nx)as(l & g & rt & Link).
split;[exact(conj Base(conj Width(conj Wide(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n heap_limit)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite frame_slot_offset by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !frame_slot_offset by(rewrite ?frame_slot_offset by lia;lia);lia).
assert(Bal':pool_balance cnt next [])by(unfold pool_balance;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=array_capacity(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(linked_ready_to_row t q cnt next New Bal' Nx')as(l & g & rt & Link).
pose proof Link as(Lt & _);destruct Lt as(_ & _ & _ & _ & _ & _ & _ & (_ & Ks) & (_ & Ns) & _ & (_ & Os)).
change(gas_cell t tab 32=Word hp)in Ks;change(gas_cell t tab 40=Word ns)in Ns;change(gas_cell t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as <-;rewrite Ns in NCell;injection NCell as <-;rewrite Os in OCell;injection OCell as <-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+ split;[exact Base|split;[exact Width|split;[exact Wide|apply(linked_contents t q stop cnt next l g [] rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+ right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
End Qzed5.

Module Qzed6.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qzea8 Qzecd Qzece Qzec8.
Theorem recycled_pair_layout {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
insertion_table_layout t tab(array_keys a)ns ord(pos+n2w 1)%w size(table_stride r)cap /\
node_header t tab(pool_head(tl rest))(after_recycled_frontier frontier rest)cap(table_stride r) /\
free_node_pool t tab ns(after_recycled_frontier frontier rest)(inserted_live live ni i)(tl rest) /\
linked_journal_table t tab ns ord(splice_root p ni root)(n2w size)(pos+n2w 1)%w cap(inserted_live live ni i)(inserted_tag tag ni i d bits) /\
pool_balance(pos+n2w 1)%w(after_recycled_frontier frontier rest)(tl rest) /\w2n(after_recycled_frontier frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(recycled_pair_from_pool s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal & Balance & NewMax).
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Linked & _).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _] Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _] _];subst;unfold ni,second_node;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(recycled_leaf_pool entry z r pos frontier i rest live value id Low Al Lay Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(mapped_preserved _ entry _ _ Call M)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Ip:has_word pre(strlit "nl")i)by(apply bind_same).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
change(w2n(after_recycled_frontier frontier rest)<=cap)in NewMax.
assert(Fit:w2n(after_recycled_frontier frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
destruct(insertion_internal_pool pre fin r (pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail)as(Lt & Ht & Pt).
split;[exact Lt|split;[exact Ht|split;[exact(pool_memory_frame fin (leave_local s fin (strlit "nl")) tab ns (after_recycled_frontier frontier rest)(inserted_live live ni i)(tl rest) eq_refl eq_refl Pt)|exact(conj Journal(conj Balance NewMax))]]].
Qed.
End Qzed6.

Module Qzed7.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qzea8 Qzecd Qzece Qzec8.
Import Qzed6.
Lemma inserted_live_below {F}(s:state 64 F)r pos frontier live tag i rest root:
let ni:=second_node frontier rest in let next:=after_recycled_frontier frontier rest in
linked_row_at s r pos frontier live tag(i::rest)root ->
0<w2n next /\forall j,inserted_live live ni i j ->0<w2n j<w2n next.
Proof.
intros ni next (Layout & Head & Pool & Bal & Nx & Bound & _).
destruct Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _] Tail];subst.
pose proof Layout as((_ & _ & Lim) & _);change(w2n heap_limit)with 2952790016 in Lim.
set(cap:=array_capacity(table_arrays_at r))in *.
assert(Fit:w2n frontier+1<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct rest as[|k tail].
- unfold next,after_recycled_frontier;rewrite frame_slot_offset by exact Fit;unfold ni,second_node.
split;[lia|intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia]].
- inversion Tail as[|? ? [K _] Rem];subst;unfold next,after_recycled_frontier,ni,second_node;split;[lia|intros j[J|[->| ->]];auto].
Qed.
End Qzed7.

Module Qzed8.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz52f Qz52d.
Import alignment.
Import Qz588 Qz530 Qz53c Qz581 Qz535 Qz549.
Import Qz500.
Theorem recycled_leaf_bits {F} (s t:state 64 F) tab next frontier size stride keys nodes order pos cap value key ret :
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab next frontier cap stride ->next<>n2w 0 -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->key_bit t(slot_address keys next stride)bit=key_bit s key bit /\
forall old,old<>next ->w2n old<=cap ->key_bit t(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head NZ Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 next (or_introl eq_refl))as(Fd & Fv).
destruct(allocate_free_node_result entry z tab next id eq_refl Fd Fv NZ Node)as(-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:has_word pre(strlit "key")key) by(apply bind_other;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 72)%w ->loaded_byte pre a=loaded_byte s a).
{ intros a Safe;change(loaded_byte z a=loaded_byte entry a);unfold loaded_byte,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node) as (Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(constructed_leaf_bits pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(bind_same _ _ _) Kp SR Sep Vp (next_leaf_layout _ _ _ _ _ _ _ _ _ _ LayoutP Ix) Width Tail bit B) as (New & Prior).
set(j:=w2n bit/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(key_bit fin(slot_address keys next stride)bit=key_bit s key bit);rewrite New;unfold key_bit;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes) by nia.
change(key_bit fin(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold key_bit;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j) by(unfold a;apply slot_lane_value;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 72)%w) in Eq;rewrite(frame_slot_offset tab 72 ltac:(pose proof(w2n_lt keys);lia)) in Eq;lia.
Qed.
End Qzed8.

Module Qzed9.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.
Import Qz189 Qz597 Qz188 Qz50f Qz551 Qz59a Qz54b Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5.
Theorem recycled_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab nl frontier cap stride ->nl<>n2w 0 ->valid_field s nodes nl 0 successor ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);unfold separated_query,key_above_table in Above;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj1(separated_byte_addresses tab nodes order cap key size Ranges Above SR j J))as Where.
rewrite Eq,frame_slot_offset in Where by(pose proof(w2n_lt keys);lia);destruct Ranges as(Floor & _);lia. }
pose proof(recycled_leaf_bits s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep
H72
M T V Head NZ B Pos Lay Run) as Copy.
destruct(recycled_leaf_old_records s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
assert(Qsame:key_bit t key d=key_bit s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(separated_byte_addresses tab nodes order cap key size Ranges Above SR j J)as(Loc & (Hdr & Node) & Ord).
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(recycled_leaf_write_exclusions s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
rewrite N.mul_add_distr_r,N.mul_1_l in Room;destruct Loc as[Ge|Le];[right|left];clear -Ge Room Prod Width || clear -Le Low;lia.
- intros(off & In & Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qzed9.

Module Qzeda.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.
Import Qz535 Qzec4 Qzec5.
Definition away_from_recycled tab nodes cap cell:=away_from_links tab nodes cap cell /\cell<>(tab+n2w 72)%w.
Lemma stored_recycled_away tab nodes order cap a:array_ranges tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->away_from_recycled tab nodes cap(byte_align a).
Proof.
intros R Lo Hi;split;[exact(key_byte_away _ _ _ _ _ R Lo Hi)|intro E;apply(f_equal w2n)in E].
assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
rewrite Lane,(frame_slot_offset tab 72 ltac:(pose proof(w2n_lt a);lia))in E;lia.
Qed.
Lemma query_recycled_away tab nodes order cap key size j:
array_ranges tab nodes order cap ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->j<size ->
away_from_recycled tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(separated_byte_addresses tab nodes order cap key size R S Fit j J)as(Loc & Away & _).
split;[exact Away|intro E;rewrite E,frame_slot_offset in Loc by(destruct R as(Floor & _);pose proof(w2n_lt nodes);lia);destruct R as(Floor & _);lia].
Qed.
Lemma recycled_internal_bytes {F}(s t:state 64 F)tab nodes i successor cap bit ret:
w2n i<=cap ->code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 72 i ->i<>n2w 0 ->valid_field s nodes i 0 successor ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,away_from_recycled tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof.
intros B Code T Bit Head NZ Link Ns Run a ((_ & Nodes) & No72).
destruct(recycled_internal_effect s t tab nodes i successor bit ret Code T Bit Head NZ Link Ns Run)as(_ & _ & Mem).
apply(frame_byte_from_cell _ _ _ _ _ Run);rewrite Mem,initialized_word_elsewhere.
- destruct(decide _);congruence.
- intros(off & In & Eq);apply(Nodes i off B ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
End Qzeda.

Module Qzedb.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.
Import Qzeda Qzec4 Qzec5.
Theorem recycled_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
leaf_table_slot s tab 72 ni ->valid_field s nodes ni 0 successor ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Link Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;destruct(recycled_internal_effect entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_ & Dom & _);apply Dom;cbn[List.In];intuition congruence. }
destruct(recycled_internal_frame entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(recycled_internal_bytes entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(stored_recycled_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(publish_separated_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(query_recycled_away tab nodes order cap key size (w2n d/8) Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qzedb.

Module Qzedc.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.
Import Qz5a2 Qzedb.
Theorem available_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(unused_node_header s tab ni(n2w cap) \/(leaf_table_slot s tab 72 ni /\exists successor,valid_field s nodes ni 0 successor)) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head & succ & Next)].
- exact(fresh_internal_routed s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(recycled_internal_routed s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.
End Qzedc.

Module Qzedd.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz5a2 Qz592 Qz581 Qz549 Qz54a Qz582.
Import Qzed9 Qzedc Qzea4 Qzec3 Qzea5.
Theorem recycled_pair_routed {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab next frontier cap stride ->valid_field s nodes next 0 successor ->
((successor=n2w 0 /\ni=frontier) \/(successor=ni /\exists tail,valid_field s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(recycled_leaf_layout entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(recycled_leaf_effect entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Tag & E1 & Back & KeepHeader & _).
destruct(recycled_leaf_old_records entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap) \/ (leaf_table_slot pre tab 72 ni /\ exists tail,valid_field pre nodes ni 0 tail)).
{ destruct Mode as [(-> & ->)|(-> & tail & Val)].
- left;intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as (Read & D);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(recycled_leaf_key_facts entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value (ValWord next) Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(available_internal_routed pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.
End Qzedd.

Module Qzede.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qzec6 Qzd9b Qzd92 Qzd91 Qz866.
Theorem linked_pair_insert {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni next)(inserted_tag tag ni next d bits).
Proof.
intros ni count bits Lay ((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items) Head Room Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links) as NZ.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(linked_journal_table fin tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)).
apply(linked_internal_insert pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root).
- exact Tr.
- exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) (proj1(proj2 Tree)) Field).
- exact B.
- intro Eq;rewrite Eq in IS;lia.
- intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply bind_other;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(node_word z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
+ destruct(Items j Prior) as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold lookup_word;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold lookup_word,node_link in *;change(memory pre) with (memory z);rewrite Back;reflexivity.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qzede.

Module Qzedf.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qz592 Qzec8 Qzed6 Qzed7 Qzedd Qz54b Qz5a3 Qz549 Qz581 Qz577.
Import Qz5a6 Qzede Qzed4.
Theorem fresh_split_linked {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qz581.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w((ni+n2w 1)%w)(inserted_live live ni frontier)(inserted_tag tag ni frontier d bits)[](splice_root p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos (Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix) Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_ & NR & OR) & _);change(w2n heap_limit)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite frame_slot_offset by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite frame_slot_offset by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold pool_balance in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> & _)|(J & _)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(fresh_pair_layout s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret (conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt & Ht).
pose proof(linked_pair_insert s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(fresh_pair_routed s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & Pt & St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite frame_slot_offset by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(fresh_empty_pool t tab ns (ni+n2w 1)%w cap (table_stride r) _ Ht)|split]]].
- unfold pool_balance;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End Qzedf.

Module Qzee0.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qz592 Qzec8 Qzed6 Qzed7 Qzedd Qz54b Qz5a3 Qz549 Qz581 Qz577.
Theorem recycled_split_linked {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qz581.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w(after_recycled_frontier frontier rest)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl rest)(splice_root p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(recycled_pair_layout s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT & HT & PoolT & LinkedT & BalanceT & MaxT).
destruct(inserted_live_below s r pos frontier live tag i rest root Row)as(NxT & BoundT).
destruct Row as(Lay & Head & (Free & ND & All & Link & More) & Bal & Nx & Bound & Linked & Part & Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead] Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:array_ranges tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_ & Nodes & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold pool_balance in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((pool_head rest=n2w 0 /\ni=frontier) \/ (pool_head rest=ni /\exists tail,valid_field s ns ni 0 tail)) /\
w2n ni<=cap /\ni<>i /\ni<>n2w 0 /\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap /\frontier<>i /\frontier<>n2w 0 /\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ] Later];subst;destruct More as(JLink & Links);unfold ni,second_node;split.
+ right;split;[reflexivity|exists(pool_head rest);split;[exact JLink|exact(pool_node_domain s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+ split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode & IB & Dist & IZ & NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(recycled_pair_routed s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(pool_head rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia) IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & PT & ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.
End Qzee0.

Module Qzee1.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qz592 Qzec8 Qzed6 Qzed7 Qzedd Qz54b Qz5a3 Qz549 Qz581 Qz577.
Import Qzedf Qzee0.
Definition allocated_leaf(frontier:word 64)(slots:list(word 64)):=hd frontier slots.
Definition allocated_branch(frontier:word 64)(slots:list(word 64)):=match slots with []=>(frontier+n2w 1)%w|_::rest=>second_node frontier rest end.
Definition allocated_frontier(frontier:word 64)(slots:list(word 64)):=match slots with []=>((frontier+n2w 1)+n2w 1)%w|_::rest=>after_recycled_frontier frontier rest end.
Definition allocation_room(frontier:word 64)(slots:list(word 64))cap:=slots=[] ->w2n frontier+2<=cap.
Theorem nongrowing_split_linked {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qz581.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl(tl slots))(splice_root p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(fresh_split_linked s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row (Room eq_refl) Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(recycled_split_linked s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End Qzee1.

Module Qzee2.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz592 Qz582 Qz577 Qz581 Qz54a.
Import alignment.
Import Parameters.
Import Qzee1 Qzead Qzee0 Qzec8 Qzeb2 Qzc08 Qzc06.
Theorem searched_nongrowing_split {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl(tl slots))(splice_root p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:linked_row_at u r pos frontier live tag slots root).
{ apply(linked_row_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Fu:split_key_facts u ns bits live tag stored n leaf d side)by(change(split_key_facts(state_frame u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:key_bit u key d=Some side)by(change(key_bit(state_frame u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->key_bit u key q=key_bit u(stored leaf)q)by(change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
pose proof(nongrowing_split_linked u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(linked_row_memory_frame fin t);[exact(eq_sym(f_equal (@memory 64 F)Final))|exact(eq_sym(f_equal (@memaddrs 64 F)Final))|exact(eq_sym(f_equal (@be 64 F)Final))|exact Post].
Qed.
End Qzee2.

Module Qzee3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Import Qz572 Qzea9 Qzeab Qzeac Qzd9b Qze94 Qzd97 Qzd91 Qzd8a Qzd8d Qz582 Qze95 Qz16b Qze98.
Import Qzea8 Qzead Qzeaf.
Import Qz18c Qze9a Qz58a Qz584 Qzda7 Qz583 Qz5ad Qz15e Qzea7 Qzd65 Qz158.
Theorem overwrite_linked_row {F}(s t:state 64 F)r pos next live tag slots root idx value ret:
let size:=table_bytes r in let tab:=table_address r in let a:=table_arrays_at r in let nodes:=array_nodes a in let cap:=array_capacity a in
linked_row_at s r pos next live tag slots root ->live idx ->tag idx=n2w(size*8) ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r pos next live tag slots root /\writes_within(instance_cell r)(memory s)(memory t).
Proof.
intros size tab a nodes cap(Layout & Head & Pool & Bal & Nx & Bound & Linked & Part & Pref) Li Leaf T I V Run.
set(ks:=array_keys a);set(ord:=array_order a);set(stride:=table_stride r).
change(insertion_table_layout s tab ks nodes ord pos size stride cap)in Layout.
pose proof Layout as(Ranges & Low & Room & P & W & Len & Str & Keys & Ns & Count & Order).
assert(B:w2n idx<=cap)by(pose proof(Bound idx Li);change(0<w2n next<=cap)in Nx;lia).
pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run)as(Dom & Mem).
assert(Sep:=range_nodes_separated _ _ _ _ Ranges).
assert(Keep:forall off v,off<88 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v Fit(D & Cell);split;[now rewrite Dom|unfold gas_cell;rewrite Mem;[exact Cell|exact(header_outside_nodes tab nodes cap idx(n2w 8) off Sep B ltac:(reflexivity)Fit)]]. }
pose proof(update_existing_routed s t tab ks nodes ord root size stride pos cap live tag idx value ret (conj(proj1 Linked)(conj Part Pref))Low Room W Li Leaf T I V Run)as(_ & Part' & Pref').
pose proof(update_existing_linked s t tab nodes ord root(n2w size)pos cap live tag idx value ret Linked Li ltac:(rewrite word_mul_n2w;exact Leaf)T I V Run)as Tree.
split.
- split.
+ change(insertion_table_layout t tab ks nodes ord pos size stride cap);unfold insertion_table_layout;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split;[apply Keep;[lia|assumption]|]|split;[assumption|]].
+ split.
* intros off v Cases;apply Keep;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head _ _ Cases)].
* split.
-- destruct Pool as(H & U & A & Links);split;[apply Keep;[lia|exact H]|split;[exact U|split;[exact A|apply(pool_links_frame s t nodes slots Links)]]].
intros j J;rewrite Forall_forall in A;pose proof(proj1(A j J))as Valid;apply Mem;apply(pool_lane_distinct nodes cap j idx 8 (proj1(proj2 Sep)));[change(0<w2n next<=cap)in Nx;lia|exact B|left;reflexivity].
-- exact(conj Bal(conj Nx(conj Bound(conj Tree(conj Part' Pref'))))).
- intros addr Out;apply Mem;intros ->;apply Out;exists nodes,((cap+1)*32);split;[right;right;left;auto|].
unfold contained_word;rewrite(bounded_node_field nodes idx(n2w 8)cap(proj1(proj2 Sep)) B ltac:(reflexivity));change(w2n(n2w 8:word 64))with 8;lia.
Qed.
End Qzee3.

Module Qzee4.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz54a.
Import Qzee2 Qzee1 Qz5ad Qzec8 Qzead Qzee3 Qzeb2 Qzc08 Qzc06.
Definition nongrowing_set_result {F}(s:state 64 F)r pos frontier live tag slots root:=
linked_row_at s r pos frontier live tag slots root \/
let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in exists p d,linked_row_at s r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d(n2w(table_bytes r)*n2w 8)%w)(tl(tl slots))(splice_root p ni root).
Theorem nongrowing_comparison {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->nongrowing_set_result t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:linked_row_at pre r pos frontier live tag slots root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(overwrite_linked_row pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag) Tu Iu Vu Up))as Post.
apply(linked_row_memory_frame fin t);[exact(f_equal (@memory 64 F)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:linked_row_at pre r pos frontier live tag slots root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(searched_nongrowing_split pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p & Post).
exists p,d;apply(linked_row_memory_frame fin t);[exact(f_equal (@memory 64 F)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|exact Post].
Qed.
End Qzee4.

Module Qzee5.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qzee4 Qzee1 Qz5ad Qzead Qzec8 Qzeb2 Qzc08 Qzc06.
Lemma nongrowing_result_frame {F}(s t:state 64 F)r pos frontier live tag slots root:
state_frame t=state_frame s ->nongrowing_set_result s r pos frontier live tag slots root ->nongrowing_set_result t r pos frontier live tag slots root.
Proof.
intros Fr [Old|(p & d & New)].
- left;exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)Old).
- right;exists p,d;exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)New).
Qed.
Theorem public_nongrowing_set {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
nongrowing_set_result t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
apply(nongrowing_result_frame last);[reflexivity|].
apply(nongrowing_comparison st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(linked_row_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qzee5.

Module Qzee6.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qzea8 Qzecd Qzece Qzec8.
Import Qz670 Qzecf Qzed1.
Theorem recycled_pair_segment {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(recycled_pair_from_pool s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal & Balance & NewMax).
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Linked & _).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _] Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _] _];subst;unfold ni,second_node;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(recycled_leaf_pool entry z r pos frontier i rest live value id Low Al Lay Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(mapped_preserved _ entry _ _ Call M)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Ip:has_word pre(strlit "nl")i)by(apply bind_same).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
change(w2n(after_recycled_frontier frontier rest)<=cap)in NewMax.
assert(Fit:w2n(after_recycled_frontier frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(insertion_internal_segment pre fin r (pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(recycled_leaf_segment entry z tab i frontier size (table_stride r)(array_keys a) ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End Qzee6.

Module Qzee7.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz592 Qz582 Qz577 Qz581 Qz54a.
Import alignment.
Import Parameters.
Import Qzead Qzee0 Qzec8 Qzeb2 Qzc08 Qzc06.
Import Qzee6 Qz670.
Theorem searched_recycled_segment {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:linked_row_at u r pos frontier live tag(i::rest)root).
{ apply(linked_row_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Fu:split_key_facts u ns bits live tag stored n leaf d side)by(change(split_key_facts(state_frame u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:key_bit u key d=Some side)by(change(key_bit(state_frame u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->key_bit u key q=key_bit u(stored leaf)q)by(change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal (@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(recycled_pair_segment u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal (@memory 64 F)Fr:memory u=memory s).
Qed.
End Qzee7.

Module Qzee8.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz54a.
Import Qz5ad Qzec8 Qzead Qzee3 Qzeb2 Qzc08 Qzc06.
Import Qzee7 Qze9a Qz670.
Theorem recycled_comparison_segment {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,table_outside_segment base bytes tab(array_keys a)nodes order cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:linked_row_at pre r pos frontier live tag(i::rest)root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(overwrite_linked_row pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag) Tu Iu Vu Up))as Writes.
intros base bytes cell (HT & KS & NS & OS) Own.
rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b & len & Seg & At);unfold contained_word in At,Own;unfold segment_apart in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in *;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:linked_row_at pre r pos frontier live tag(i::rest)root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros base bytes cell Apart Own;rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin).
exact(searched_recycled_segment pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qzee8.

Module Qzee9.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qz5ad Qzead Qzec8 Qzeb2 Qzc08 Qzc06.
Import Qzee8 Qz670.
Theorem public_recycled_segment {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Above SR M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal (@memory 64 F)F0:memory st0=memory s).
refine(recycled_comparison_segment st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(linked_row_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact Above.
- exact SR.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qzee9.

Module Qzeea.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e Qze99.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Theorem public_older_key_segment {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n key+size+7<=w2n tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
table_outside_segment base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qzc08.table_stride r) ->
contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap (Ready & Shape) Heap Limit Older M T K V Run base bytes cell Base Len Top Apart Own.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & Rep).
destruct slots as[|i rest].
+ destruct(linked_ready_from_row s r pos frontier live tag root Row)as(Fresh & rt & l & g & (Routed & Journal) & Bound).
destruct Row as(Lay & Head & Pool & Bal & Nx & _);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(setter_segment_frame s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qzc08.table_stride r)cap frontier hp key value ret base bytes M Heap _ Limit _ T K V _ Base Len Top Apart Run cell Own).
* change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
* change(1<=array_half a)in Min;unfold cap,array_capacity;lia.
* right;split;[exact Width|split;[split;[exact Fresh|exists rt,l,g;auto]|lia || (repeat split;lia)]].
+ exact(public_recycled_segment s t r pos frontier live tag i rest root (Word value) key ret Low An Pos Row (or_intror Older) ltac:(pose proof(w2n_lt tab);lia) M T V K Width Run base bytes cell Apart Own).
Qed.
End Qzeea.

Module Qzeeb.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e Qze99.
Theorem public_set_older_key {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n key+size+7<=w2n tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab size (Ready & Shape) Heap Al Lim Older M T K V Run.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ left;exact(proj2(empty_linked_set s t hp r value ret Ready Empty M T V Run)). }
set(cap:=array_capacity a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- assert(Q:resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qzc08.table_stride r)key size).
{ pose proof(proj1 Row)as Lay;pose proof Lay as((_ & NR & _) & KL & _).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & End & _).
change(w2n tab+88<=w2n(array_keys a))in KL;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR.
pose proof(proj1(proj1 Lay))as Lo;change(w2n tab+88<=w2n(array_nodes a))in Lo.
change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
split;[apply query_below_header;lia|split;[lia|apply(query_before_arrays s tab(array_keys a)(array_nodes a)(array_order a)pos size(Qzc08.table_stride r)cap key Lay);[apply query_below_header;lia|lia]]]. }
exact(growing_set_row s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
assert(Fit:w2n key+size<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(public_nongrowing_set s t r pos frontier live tag slots root value key ret Base An Pos Row Room (or_intror Older)Fit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n heap_limit)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite frame_slot_offset;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qzeeb.

Module Qzeec.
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
Import Qz582 Qz675 Qze96 Qzc06 Qze94.
Import Qzd92 Qzd8d Qzead Qze97 Qzeb3 Qzebc Qzeb2 Qzc08 Qze98 Qzd9b Qz866.
Theorem linked_row_frame {F}(s t:state 64 F)r pos next live tag slots root:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let stride:=table_stride r in let lanes:=table_lanes r in
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
aligned 3 ks ->table_key_width size ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,instance_segments r b len ->contained_word b len cell ->memory t cell=memory s cell) ->
linked_row_at s r pos next live tag slots root ->linked_row_at t r pos next live tag slots root.
Proof.
intros a tab size stride lanes ks ns ord cap Al Width Dom Endian Same (Layout & Head & Pool & Balance & Nx & Bound & (Idx & Parents & Entries) & Part & Prefix).
change(insertion_table_layout s tab ks ns ord pos size stride cap)in Layout;change(0<w2n next<=cap)in Nx.
assert(Step:stride=8*lanes)by reflexivity.
change(forall b n cell,table_segment tab ks ns ord cap stride b n ->contained_word b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off))).
{ intros i off Valid O;apply(Same ns ((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold contained_word;rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off)))by(intros;eapply AnyNode;auto).
assert(Routed:routed_index t tab ns ord root size pos cap live tag(fun i=>Qz581.slot_address ks i stride)).
{ pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(rollback_tree_transfer s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In) as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord ((cap+1)*8));[exact Read|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64) in *.
assert(Tree0:ordered_nodes s ns bits live tag) by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(transport_key_invariants s t ns ns bits live tag Tree0 (fun i=>Qz581.slot_address ks i stride)(fun i=>Qz581.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold node_word;destruct side;rewrite Node by (assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive) as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Al Step Small ltac:(lia) Fit) as(_ & Cells).
assert(A:Qz581.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qz581.slot_address,byte_offset;rewrite <-(n2w_w2n i) at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le (size*8)(dimword 64) ltac:(discriminate));lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks ((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
split.
- change(insertion_table_layout t tab ks ns ord pos size stride cap);pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+ intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+ split.
* destruct Pool as(H & U & All & Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(pool_links_frame s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
* split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
split;[|exact(proj2 Routed)];split;[exact(proj1 Routed)|split].
-- pose proof Idx as(_ & _ & _ & _ & _ & _ & _ & (Tree & Top & _) & _).
exact(relocated_journal_parents s (memory t)ns ns root(n2w size*n2w 8)%w live tag Parents Tree Top Node).
-- intros j J;destruct(Entries j J)as(i & E & I & Tag & Back);exists i;split.
++ change(memory t(order_slot ord j)=Word i);rewrite(Same ord((cap+1)*8));[exact E|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
++ split;[exact I|split;[exact Tag|change(lookup_word(memory t)ns i 16=j);unfold lookup_word;rewrite Node by (exact I||lia);exact Back]].
Qed.
End Qzeec.

Module Qzeed.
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
Import Qz582 Qz675 Qze96 Qzc06 Qze94.
Import Qzd92 Qzd8d Qzead Qze97 Qzeb3 Qzebc Qzeb2 Qzc08 Qze98 Qzd9b Qz866.
Import Qz378 Qzeec Qze9b Qze9a Qze99.
Lemma truncate_row_segments {F}(s t:state 64 F)hp r:
truncate_row s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,instance_segments r b len ->contained_word b len cell ->memory t cell=memory s cell) ->
truncate_row t hp r.
Proof.
intros((Base & Width & Wide & Rep) & Shape) Dom Byte Same;pose proof Rep as(Min & Al & An & Ao & End & pos & next & live & slots & Layout & _).
split.
- split;[exact Base|split;[exact Width|split;[exact Wide|exact(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _)Width eq_refl Dom Byte Same)]]].
- destruct Shape as[Empty|(p & q & vl & tag & free & root & Pos & Linked)].
+ left;unfold root_known_empty,gas_cell in *.
rewrite(Same(table_address r)88 _ (or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Layout as((Floor & NR & OR) & _);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
+ right;exists p,q,vl,tag,free,root;split;[exact Pos|exact(linked_row_frame s t r p q vl tag free root Al Width Dom Byte Same Linked)].
Qed.
Lemma truncate_row_apart {F}(s t:state 64 F)hp changed other:
truncate_row s hp other ->apart_from(instance_segments other)changed ->
memaddrs t=memaddrs s ->be t=be s ->writes_within(instance_cell changed)(memory s)(memory t) ->
truncate_row t hp other.
Proof.
intros Row Sep D B W;apply(truncate_row_segments s t hp other Row D B).
intros b len addr Seg Cell;apply W;apply(apart_cell changed b len addr);[intros c k e n [-> ->] S;exact(Sep b len e n Seg S)|exact Cell].
Qed.
End Qzeed.

Module Qzeee.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzeea Qzeeb Qzed5 Qzeed Qze99 Qze9c.
Lemma relocated_sibling_apart {F}(s t:state 64 F)hp stop row peer ns ord:
reusable_instance_ready s hp peer ->reusable_instance_ready t stop(relocated_row row hp ns ord) ->
apart_from(instance_segments peer)row ->apart_from(instance_segments peer)(relocated_row row hp ns ord).
Proof.
intros(Base & Width & Wide & Rep)(_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _) Old.
pose proof Layout as((H & NR & OR) & KL & KN & _).
intros b len c n Seg Target;pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Below).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply(Old b len (table_address row)88 Seg);left;auto.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Theorem older_set_with_peer {F}(s t:state 64 F)hp r peer key value ret:
truncate_row s hp r ->truncate_row s hp peer ->apart_from(instance_segments peer)r ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n key+table_bytes r+7<=w2n(table_address r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp peer /\(truncate_row t hp r \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\
truncate_row t stop(relocated_row r hp ns ord) /\apart_from(instance_segments peer)(relocated_row r hp ns ord)).
Proof.
intros Row Peer Apart Ptr Al Limit Older M T K V Run.
pose proof(public_older_key_segment s t hp r key value ret Row Ptr Limit Older M T K V Run)as W.
pose proof Peer as((Base & Width & Wide & Contents) & _).
split.
- apply(truncate_row_segments s t hp peer Peer (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(W b len c Low Len Top(proj1(apart_as_segments _ _)Apart b len Seg)Own).
- destruct(public_set_older_key s t hp r key (Word value)ret Row Ptr Al Limit Older M T K V Run)as[Same|(ns & ord & stop & Hp & Align & New)].
+ left;exact Same.
+ right;exists ns,ord,stop;exact(conj Hp(conj Align(conj New(relocated_sibling_apart s t hp stop r peer ns ord(proj1 Peer)(proj1 New)Apart)))).
Qed.
End Qzeee.

Module Qzeef.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzeea Qzeeb Qzed5 Qzeed Qze99 Qze9c.
Import Qze9b.
Lemma relocated_row_keeps_segment_apart {F}(t:state 64 F)r hp ns ord stop base bytes:
reusable_instance_ready t stop(relocated_row r hp ns ord) ->w2n base+bytes<=w2n hp ->
segment_apart base bytes(table_address r)88 ->
apart_from(fun b n=>b=base /\n=bytes)(relocated_row r hp ns ord).
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _) Below Header.
pose proof Layout as((H & NR & OR) & KL & KN & _).
intros b len c n [-> ->] Target;destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- exact Header.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Lemma child_rollback_cells_apart r child:
w2n child+280<=dimword 64 ->apart_from(fun b n=>b=child /\n=280)r ->
~instance_cell r(child+n2w 176)%w /\ ~instance_cell r(child+n2w 272)%w.
Proof.
intros Room Apart;split;apply(apart_cell r child 280);try exact Apart;unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qzeef.

Module Qzef0.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzeea Qzeeb Qzed5 Qzeed Qze99 Qze9c.
Import Qze9b.
Import Qzeee Qzeef Qz6f5.
Lemma widen_truncate_row {F}(s:state 64 F)hp stop r:
w2n hp<=w2n stop ->truncate_row s hp r ->truncate_row s stop r.
Proof.
intros H ((Base & W & S & Min & Ak & An & Ao & End & Rest) & Link).
exact(conj(conj Base(conj W(conj S(conj Min(conj Ak(conj An(conj Ao(conj(N.le_trans _ _ _ End H) Rest))))))))Link).
Qed.
End Qzef0.

Module Qzef1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz153 Qz519.
Import Qz4f Qz51d Qz51f Qz51e.
Import Qz520 Qz521 Qz522 Qz516.
Import Qz523 Qz525 Qz151.
Import Qz526 Qz163 Qz15f Qz508 Qz6e1 Qz6e2.






Lemma successful_backedge_count {F} (s u t:state 64 F) tab current r :
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 24 current ->
deletion_table_layout s tab current ->enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(truncate_loop,s)=(r,t) ->r<>Some TimeOut ->
has_word u(strlit "t")tab /\leaf_table_slot u tab 24 (current-n2w 1)%w.
Proof.
intros Code T Count Layout On Body Loop Good.
destruct(truncate_back_edge_deletes s u t r Code On Body Loop Good) as (args & ls & sh & entry & fin & _ & Fr & _ & Delete & Out & Arg).
pose proof(f_equal (@memory 64 F) Fr:memory entry=memory s) as Mem.
pose proof(f_equal (@memaddrs 64 F) Fr:memaddrs entry=memaddrs s) as Dom.
assert(CodeE:code entry=guest_table) by(rewrite(f_equal (@code 64 F) Fr:code entry=code s);exact Code).
assert(CountE:leaf_table_slot entry tab 24 current) by(unfold leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Count).
pose proof(successful_table_count entry fin tab current CodeE (Arg tab T) CountE (deletion_layout_frame s entry _ _ Mem Dom Layout) Delete) as New.
split;[unfold has_word;rewrite(proj1(actual_truncate_deletion (dec_clock s) u Code Body));exact T|].
unfold leaf_table_slot,gas_cell;rewrite(f_equal (@memory 64 F) Out:memory u=memory fin),(f_equal (@memaddrs 64 F) Out:memaddrs u=memaddrs fin);exact New.
Qed.
End Qzef1.

Module Qzef2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz517.
Import Qz159 Qz184 Qz152 Qz505.
Import Qz518.
Import Qz153 Qz519.
Import Qz4f Qz51d Qz51f Qz51e.
Import Qz520 Qz521 Qz522 Qz516.
Import Qz523 Qz525.
Import Qz526 Qz508 Qz6e1 Qz6e2.
Import Qzef1.
Import Qz15e Qzebc Qzeb3 Qze96 Qze97 Qzc08 Qz527 Qz869 Qz6f5 Qz189 Qzc06 Qz582 Qz163 Qz151 Qz15f.
Lemma ready_count_word {F}(s:state 64 F)hp r:reusable_instance_ready s hp r ->
leaf_table_slot s(table_address r)24(load_table(memory s)(table_address r)24).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Layout & _).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (D & Cell) & _);unfold load_table,gas_cell in *;rewrite Cell;exact(conj D Cell).
Qed.
Lemma positive_row_layout {F}(s:state 64 F)hp r current:
reusable_instance_ready s hp r ->gas_cell s(table_address r)24=Word current ->0<w2n current ->
deletion_table_layout s(table_address r)current /\ordered_access_table s(table_address r)(table_bytes r).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Layout & _ & _ & _ & _ & _ & Shape) Cell Positive.
destruct Layout as(_ & _ & _ & _ & _ & Len & _ & _ & Ns & (_ & Count) & _);rewrite Cell in Count;injection Count as Eq;subst pos.
destruct Shape as[(Zero & _)|(Pos & root & tag & Index & _)].
{ rewrite Zero in Positive;change(0<0)in Positive;lia. }
split;[exact(indexed_table_deletion _ _ _ _ _ _ _ _ _ _ Positive Index)|].
destruct Index as(_ & _ & _ & _ & _ & _ & Root & (Tree & Top & _) & _).
do 2 eexists;exists live,tag;split;[intros off w [E|[E|E]];injection E as -> ->;first[exact Len|exact Ns|exact Root]|auto].
Qed.
Theorem linked_loop_price {F}(start finish:state 64 F)hp row saved n price r k:
truncate_row start hp row ->counted_header start(table_address row)saved n ->table_bytes row+32<dimword 64 ->
deletion_key_price(lookup_table_price(n2w 1)(table_bytes row*8))(table_bytes row)=Some price ->
evaluate(truncate_loop,start)=(r,finish) ->r<>Some TimeOut ->source_work statement_steps truncate_loop start=Some k ->
k<=7+(7+(27+price))*n.
Proof.
intros Live Header Fit Calc Run Good Work;set(tab:=table_address row)in *.
pose proof Header as(M0 & T0 & N0 & _).
eapply (ranked_fine_work statement_steps truncate_guard truncate_body
(fun s j=>truncate_reached start s /\ evaluate(truncate_loop,s)=(r,finish) /\ counted_header s tab saved j) (27+price));
[|exact(conj (truncate_first start) (conj Run Header))|exact Run|exact Good|exact Work].
intros s j v res u (Reach & Loop & Mapped & T & N & D & current & Cell & ->) Guard NZ Clock Body Ok.
pose proof(truncate_guard_above _ _ _ _ _ T N D Cell Guard NZ)as Above.
destruct(reached_truncate_row start s hp row saved M0 T0 N0 Live Reach)as(_ & _ & _ & Ready & Shape).
destruct(positive_row_layout s hp row current Ready Cell ltac:(lia))as(Layout & Ordered).
split;[intros h W;exact(bounded_ordered_pass (dec_clock s)tab(table_bytes row)price Mapped T Fit Ordered Calc res u h Body Ok W)|].
destruct res as [res|];[destruct res;try lia;exfalso;eapply truncate_never_continues;exact Body|].
assert (On:enters_loop truncate_guard s=true).
{ unfold enters_loop;rewrite Guard;cbn [ValWord];destruct (bool_decide (v=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct (clock s=?0) eqn:C;[apply N.eqb_eq in C;lia|reflexivity]. }
destruct(successful_backedge_count s u finish tab current r (proj1 Mapped) T (conj D Cell)Layout On Body Loop Good)as(Tu & Du & New).
set(next:=(current-n2w 1)%w)in *.
assert(Rank:w2n next+1=w2n current)by(unfold next;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1+1=w2n current);lia).
destruct (actual_truncate_deletion (dec_clock s) u (proj1 Mapped) Body) as (Loc & _).
exists (w2n next-w2n saved);split;[lia|split;[eapply truncate_next;eassumption|]].
split.
{ change (evaluate(While truncate_guard truncate_body,s)=(r,finish)) in Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite Guard in Loop;cbn [ValWord] in Loop.
destruct (bool_decide(v=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|];destruct (clock s=?0) eqn:X;[apply N.eqb_eq in X;lia|].
cbn [negb] in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop. }
split;[exact(mapped_preserved truncate_body (dec_clock s) u None Body Mapped)|split;[unfold has_word;rewrite Loc;exact T|split;[unfold has_word;rewrite Loc;exact N|]]].
split;[rewrite (proj1(evaluate_invariants _ _ _ _ Body));exact D|exists next;split;[exact New|reflexivity]].
Qed.
Theorem linked_function_price {F}(s:state 64 F)hp row saved price:
mapped s ->has_word s(strlit "t")(table_address row) ->has_word s(strlit "n")saved ->truncate_row s hp row ->
table_bytes row+32<dimword 64 ->deletion_key_price(lookup_table_price(n2w 1)(table_bytes row*8))(table_bytes row)=Some price ->
Qzcb.work_at s(function_body guestFn_htab_truncate)
(15+(7+(27+price))*(w2n(load_table(memory s)(table_address row)24)-w2n saved)).
Proof.
intros M T N Live Fit Calc.
set(excess:=w2n(load_table(memory s)(table_address row)24)-w2n saved).
replace(15+(7+(27+price))*excess)with(5+(1+((7+(7+(27+price))*excess)+2)))by lia.
apply truncate_entry_work;intros v Read t u k Run Good Work.
set(en:=set_var(strlit "stride")v s)in *.
apply(linked_loop_price en u hp row saved excess price t k);try assumption.
- apply(truncate_row_frame s en hp row);[unfold en,state_frame,set_var;destruct s;reflexivity|exact Live].
- destruct(ready_count_word s hp row(proj1 Live))as(D & Cell).
split;[exact M|split;[apply bind_other;[discriminate|exact T]|split;[apply bind_other;[discriminate|exact N]|split;[exact D|eexists;split;[exact Cell|reflexivity]]]]].
Qed.
End Qzef2.

Module Qzef3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz18 Qz14a Qz7f Qzdac Qz868 Qzdad Qz14b Qz6f5 Qz8c Qz51e Qz863 Qz378 Qzd9b Qzdae Qzdaf Qzd87 Qzd89 Qz867 Qz866 Qz527 Qzd8a Qz4d Qz51 Qz67 Qz3 Qz5 Qz161 Qzf Qz8f Qz150 Qzdab Qzd2 Qzd4.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz54 Qzebc Qze9a Qze97 Qzc08 Qzeb3 Qze9f Qz378 Qzef2.
Lemma truncate_body_writes {F}(s t:state 64 F)hp row:
mapped s ->has_word s(strlit "t")(table_address row) ->truncate_row s hp row ->evaluate(truncate_body,s)=(None,t) ->
writes_within(instance_cell row)(memory s)(memory t).
Proof.
intros M T Row Run;destruct(actual_truncate_deletion s t(proj1 M)Run)as(_ & ret & (args & ls & sh & en & last & Lookup & At & Vars & Del & End & Tab) & _).
destruct(truncate_row_frame s en hp row At Row)as(Ready & _).
assert(Code:code en=guest_table)by(rewrite(f_equal (@code 64 F)At:code en=code s);exact(proj1 M)).
intros addr Out;rewrite(f_equal (@memory 64 F)End:memory t=memory last),(runtime_delete_writes en last row hp ret Ready Code (Tab _ T)Del addr Out),(f_equal (@memory 64 F)At:memory en=memory s);reflexivity.
Qed.
Theorem truncate_loop_writes {F}(s t:state 64 F)hp row:
mapped s ->has_word s(strlit "t")(table_address row) ->truncate_row s hp row ->evaluate(truncate_loop,s)=(None,t) ->
truncate_row t hp row /\writes_within(instance_cell row)(memory s)(memory t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> Map T Row Run.
change(evaluate(While truncate_guard truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s truncate_guard)as[[[v]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;[|injection Run as <-;split;[exact Row|intros a _;reflexivity]].
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(truncate_never_breaks _ _ Body)|exact(truncate_never_continues _ _ Body)]. }
assert(Dec:truncate_row(dec_clock s)hp row)by(apply(truncate_row_frame s _ hp row);[unfold state_frame,dec_clock;destruct s;reflexivity|exact Row]).
destruct(truncate_body_row (dec_clock s) u hp row Map T Dec Body)as(Loc & Next).
pose proof(truncate_body_writes (dec_clock s) u hp row Map T Dec Body)as First.
pose proof(evaluate_clock _ _ _ _ Body)as Clock;change(clock u<=clock s-1)in Clock;apply N.eqb_neq in C.
destruct(IH(clock u)ltac:(lia) u eq_refl (mapped_preserved _ _ _ _ Body Map) ltac:(unfold has_word;rewrite Loc;exact T) Next Run)as(Final & More).
split;[exact Final|intros addr Out;rewrite(More addr Out);exact(First addr Out)].
Qed.
Theorem truncate_function_writes {F}(s t:state 64 F)hp row ret:
mapped s ->has_word s(strlit "t")(table_address row) ->truncate_row s hp row ->
evaluate(function_body guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp row /\writes_within(instance_cell row)(memory s)(memory t).
Proof.
intros M T Row Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & _ & Tail & ->).
set(entry:=set_var(strlit "stride")v s) in *.
destruct(seq_return_after truncate_loop (panLang.Return(panLang.Const(n2w 0))) entry fin ret
(fun a b w=>while_no_local_return truncate_guard truncate_body a b w eq_refl) Tail) as(u & Loop & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(RowEn:truncate_row entry hp row)by(apply(truncate_row_frame s entry hp row);[unfold entry,state_frame,set_var;destruct s;reflexivity|exact Row]).
destruct(truncate_loop_writes entry u hp row M (bind_other s (strlit "stride")v(strlit "t")_ ltac:(discriminate)T)RowEn Loop)as(L & W).
split;[apply(truncate_row_frame u _ hp row);[unfold state_frame,empty_locals;destruct u;reflexivity|exact L]|exact W].
Qed.
End Qzef3.

Module Qzef4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e Qz5 Qz3 Qz1 Qz18 Qz81 Qz2ac Qzdab Qz7 Qz14a Qzdb0 Qzdaa Qzdb1 Qzdb2 Qzd87 Qz6f5 Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzd4 Qz159 Qz8c Qz11 Qzd2 Qzdb3 Qz18d Qz167 Qzf0 Qzde Qzc Qz10 Qz1c Qz89c Qz869 Qz161 Qz508 Qz162.
Import Qzeba Qzebc Qzeed Qzef3 Qzef2 Qze9a Qzc08 Qze99 Qze96 Qz15e Qz152 Qz54.
Theorem priced_truncate_call {F}(s t:state 64 F)child ti ni hp row price k:
mapped s ->has_word s(strlit "child")child ->table_address row=load_table(memory s)child ti ->
truncate_row s hp row ->table_bytes row+32<dimword 64 ->
deletion_key_price(lookup_table_price(n2w 1)(table_bytes row*8))(table_bytes row)=Some price ->
evaluate(trunc_call ti ni,s)=(None,t) ->source_work statement_steps(trunc_call ti ni)s=Some k ->
locals t=locals s /\truncate_row t hp row /\writes_within(instance_cell row)(memory s)(memory t) /\
k<=24+(7+(27+price))*access_count_delta(memory s)child ti ni.
Proof.
intros Map Child Addr Live Fit Calc Run Work.
set(tab:=load_table(memory s)child ti)in *;set(saved:=load_table(memory s)child ni).
destruct(discard_returned_grade _ _ _ _ _ Run Work)as(vs & b & ls & sh & rv & z & j & Args & L & Call & J & -> & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load ti;child_gas_load ni]=Some vs)in Args;cbn [extra.OPT_MMAP]in Args.
destruct(eval s(child_gas_load ti))as[x|]eqn:A;try discriminate Args.
destruct(eval s(child_gas_load ni))as[y|]eqn:B;try discriminate Args;injection Args as <-.
destruct(child_load_contents s child ti x Child A)as(_ & ->);destruct(child_load_contents s child ni y Child B)as(_ & ->).
unfold lookup_code in L;rewrite(proj1 Map),truncate_decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in * end.

assert(Row:truncate_row en hp row)by(apply(truncate_row_data s en hp row);[reflexivity|reflexivity|reflexivity|exact Live]).
assert(Tab:has_word en(strlit "t")(table_address row))by(rewrite Addr;reflexivity).
pose proof(linked_function_price en hp row saved price Map Tab eq_refl Row Fit Calc (Some(panSem.Return rv))z j Call ltac:(discriminate) J)as Bound.
destruct(truncate_function_writes en z hp row rv Map Tab Row Call)as(Kept & Frame).
split;[reflexivity|split;[apply(truncate_row_data z _ hp row);[reflexivity|reflexivity|reflexivity|exact Kept]|split;[exact Frame|]]].
unfold access_count_delta;fold tab saved;change(9+j<=24+(7+(27+price))*(w2n(load_table(memory s)tab 24)-w2n saved)).
change(j<=15+(7+(27+price))*(w2n(load_table(memory s)(table_address row)24)-w2n saved))in Bound;rewrite Addr in Bound;lia.
Qed.
End Qzef4.

Module Qzef5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz3 Qz1 Qz18 Qz81 Qz2ac Qzdab Qz7 Qz14a Qzdb0 Qzdaa Qzdb1 Qzdb2 Qzd87 Qz6f5 Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzd4 Qz159 Qz8c Qz11 Qzd2 Qz18d Qz167 Qzf0 Qzde Qzc Qz10 Qz1c Qz89c Qz869 Qz161 Qz508 Qz162.
Import Qzeba Qzebc Qzeed Qzef3 Qzef2 Qze9a Qzc08 Qze99 Qze96 Qz15e Qz152 Qz54.
Import Qzef4 Qze9b Qze97 Qz670 Qzc06 Qz4a Qz189 Qzd5b Qzdb3.
Import Qzebb Qzeb9 Qz85f.
Definition separated_rollback_entry_rows {F}(start:state 64 F):=forall s child,
reached Qz1e.entry_call start(function_body guestFn_rollback_child_access)s ->
has_word s(strlit "child")child ->
exists hp account storage,~instance_cell account(child+n2w 176)%w /\
table_address account=load_table(memory s)child 168 /\table_address storage=load_table(memory s)child 176 /\
table_bytes account=20 /\table_bytes storage=52 /\truncate_row s hp account /\truncate_row s hp storage /\
apart_from(instance_segments storage)account.
Theorem separated_entry_rows_supply_rollback {F}(start:state 64 F):
mapped start ->separated_rollback_entry_rows start ->active_rollback_calls start.
Proof.
intros Map Rows caller child ti ni entry Prefix Ch Reach Mem m tab saved T N Paid Live.
assert(J:exists bytes,@journal_memory F tab bytes m).
{ unfold tab,m;destruct Prefix as[(-> & -> & Here)|(-> & -> & s & Here & A)].
- destruct(Rows caller child Here Ch)as(hp & account & storage & Outside & Ac & St & A20 & S52 & AR & SR & Away).
rewrite <-Ac;eexists;apply linked_row_journal_memory;exact(proj2 AR).
- assert(C:has_word s(strlit "child")child)by(unfold has_word in *;rewrite(discard_call_locals _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Here C)as(hp & account & storage & Outside & Ac & St & A20 & S52 & AR & SR & Away).
pose proof(path_mapped _ _ _ _ Map Here)as M.
destruct(source_work_total statement_steps (trunc_call 168 264) s)as(j & J).
destruct(priced_truncate_call s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity) ltac:(rewrite A20;vm_compute;reflexivity) A J)as(Loc & AM & Write & AC).
pose proof(truncate_row_apart s caller hp account storage SR Away (proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A)))) Write)as SM.
assert(Slot:load_table(memory caller)child 176=load_table(memory s)child 176).
{ unfold load_table;f_equal;exact(Write _ Outside). }
rewrite Slot,<-St;eexists;apply linked_row_journal_memory;exact(proj2 SM). }
destruct J as(bytes & Journal).
destruct(rollback_delta_replay tab bytes saved m Journal)as(fuel & n & Calc & Cap & Delta).
left;eexists _,_,n;split;[exact Calc|rewrite reflected_heap_node_limit in Cap;change(N.of_nat n<=18446744073709551616);lia].
Qed.
End Qzef5.

Module Qzef6.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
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
Definition child_table_region(child:word 64)(b:word 64)(n:N):=b=child /\n=280.
Definition child_access_rows {F}(s:state 64 F)hp child account storage:=
table_address account=load_table(memory s)child 168 /\table_address storage=load_table(memory s)child 176 /\
table_bytes account=20 /\table_bytes storage=52 /\truncate_row s hp account /\truncate_row s hp storage /\
apart_from(instance_segments storage)account /\apart_from(child_table_region child)account /\apart_from(child_table_region child)storage.
Lemma older_instance_apart_child {F}(s:state 64 F)floor r child:
reusable_instance_ready s floor r ->w2n floor<=w2n child ->apart_from(child_table_region child)r.
Proof.
intros(Base & Width & Wide & Contents) Low b len c n [-> ->] Seg;right.
destruct(reusable_table_contents_segments s floor _ _ _ _ Contents Base Wide c n Seg)as(_ & _ & End);lia.
Qed.


Lemma reached_child_rows_supply_entries {F}(start:state 64 F):
(forall s child,reached Qz1e.entry_call start(function_body guestFn_rollback_child_access)s ->
has_word s(strlit "child")child ->exists hp a b,w2n child+280<=dimword 64 /\child_access_rows s hp child a b) ->
separated_rollback_entry_rows start.
Proof.
intros All s child At C;destruct(All s child At C)as(hp & a & b & Room & Pa & Pb & Wa & Wb & Ra & Rb & Sep & ChildA & ChildB).
exists hp,a,b;exact(conj(proj1(child_rollback_cells_apart a child Room ChildA))(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Sep))))))).
Qed.
End Qzef6.

Module Qzef7.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz592 Qz582 Qz577 Qz581 Qz54a.
Import alignment.
Import Parameters.
Import Qzead Qzee0 Qzec8 Qzeb2 Qzc08 Qzc06.
Import Qzee6 Qz670.
Theorem searched_recycled_write_frame {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ru:linked_row_at u r pos frontier live tag(i::rest)root).
{ apply(linked_row_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal (@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(recycled_pair_segment u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal (@memory 64 F)Fr:memory u=memory s).
Qed.
End Qzef7.

Module Qzef8.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz54a.
Import Qz5ad Qzec8 Qzead Qzee3 Qzeb2 Qzc08 Qzc06.
Import Qzef7 Qze9a Qz670.
Theorem recycled_comparison_write_frame {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,table_outside_segment base bytes tab(array_keys a)nodes order cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:linked_row_at pre r pos frontier live tag(i::rest)root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(overwrite_linked_row pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag) Tu Iu Vu Up))as Writes.
intros base bytes cell (HT & KS & NS & OS) Own.
rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b & len & Seg & At);unfold contained_word in At,Own;unfold segment_apart in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in *;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:linked_row_at pre r pos frontier live tag(i::rest)root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros base bytes cell Apart Own;rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin).
exact(searched_recycled_write_frame pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qzef8.

Module Qzef9.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qz5ad Qzead Qzec8 Qzeb2 Qzc08 Qzc06.
Import Qzef8 Qz670.
Theorem public_recycled_write_frame {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal (@memory 64 F)F0:memory st0=memory s).
refine(recycled_comparison_write_frame st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(linked_row_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qzef9.

Module Qzefa.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qzea2 Qzdf2 Qzd65 Qzc0c Qz158.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qz558 Qz559 Qz554 Qz556 Qz183 Qzec7 Qz582 Qzd9b.
Import Qzea8 Qzecd Qzece Qzec8.
Import Qz670 Qzecf Qzed1.
Definition routed_pool_row {F}(s:state 64 F)r pos next live tag slots root:=
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord pos size stride cap /\node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
routed_index s tab ns ord root size pos cap live tag(fun i=>Qz581.slot_address ks i stride).
Theorem routed_pool_pair_segment {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->routed_pool_row s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Routed).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _] Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _] _];subst;unfold ni,second_node;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(recycled_leaf_pool entry z r pos frontier i rest live value id Low Al Lay Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(mapped_preserved _ entry _ _ Call M)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Ip:has_word pre(strlit "nl")i)by(apply bind_same).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Fit:w2n(after_recycled_frontier frontier rest)<=cap+1).
{ destruct rest;cbn[after_recycled_frontier];[rewrite frame_slot_offset;[lia|pose proof Lay as((_ & _ & OR) & _);change(w2n heap_limit)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(w2n ord+(cap+1)*8<=2952790016)in OR;lia]|lia]. }
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(insertion_internal_segment pre fin r (pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(recycled_leaf_segment entry z tab i frontier size (table_stride r)(array_keys a) ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End Qzefa.

Module Qzefb.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz592 Qz582 Qz577 Qz581 Qz54a.
Import alignment.
Import Parameters.
Import Qzead Qzee0 Qzec8 Qzeb2 Qzc08 Qzc06.
Import Qzee6 Qz670.
Import Qzea8 Qzefa.
Lemma routed_pool_memory_frame {F}(s t:state 64 F)r pos next live tag slots root:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
routed_pool_row s r pos next live tag slots root ->routed_pool_row t r pos next live tag slots root.
Proof.
intros M D B (Layout & Head & Pool & Balance & Nx & Bound & Tree).
pose proof(pool_memory_frame s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|exact Tree]]]]]].
Qed.
Theorem routed_pool_search_frame {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->routed_pool_row s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & Index & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ru:routed_pool_row u r pos frontier live tag(i::rest)root).
{ apply(routed_pool_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal (@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(routed_pool_pair_segment u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal (@memory 64 F)Fr:memory u=memory s).
Qed.
End Qzefb.

Module Qzefc.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz54a.
Import Qz5ad Qzec8 Qzead Qzee3 Qzeb2 Qzc08 Qzc06.
Import Qzef7 Qze9a Qz670.
Import Qzefa Qzefb Qz584 Qz63e.
Theorem routed_pool_comparison_frame {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->routed_pool_row s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,table_outside_segment base bytes tab(array_keys a)nodes order cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:routed_pool_row pre r pos frontier live tag(i::rest)root)by(exact(routed_pool_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct Ru as(Lay & Head & Pool & Bal & Nx & Bound & Tree).
pose proof Lay as(Ranges & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(update_existing_footprint _ _ _ _ _ _ (header_read_at pre tab 40 nodes Tu(proj1 Ns)(proj2 Ns)) Iu Vu Up)as(Dom & Writes).
intros base bytes cell (_ & _ & NS & _) (Lo & Hi).
rewrite(f_equal (@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros Eq;apply(outside_array_excludes_node tab nodes order cap leaf cell Ranges ltac:(change(0<w2n frontier<=cap)in Nx;pose proof(Bound _ Live);lia) ltac:(unfold outside_array,segment_apart in *;lia)).
exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:routed_pool_row pre r pos frontier live tag(i::rest)root)by(exact(routed_pool_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros base bytes cell Apart Own;rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin).
exact(routed_pool_search_frame pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qzefc.

Module Qzefd.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qz5ad Qzead Qzec8 Qzeb2 Qzc08 Qzc06.
Import Qzef8 Qz670.
Import Qzefa Qzefb Qzefc.
Theorem public_routed_pool_frame {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->routed_pool_row s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & Index & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal (@memory 64 F)F0:memory st0=memory s).
refine(routed_pool_comparison_frame st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(routed_pool_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qzefd.

Module Qzefe.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzcd5 Qze99 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.
Theorem reusable_set_segment {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->table_outside_segment base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qzc08.table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,array_capacity;lia).
assert(Rdy:ready_routed_table s tab(array_keys a)(array_nodes a)(array_order a)size(Qzc08.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(setter_segment_frame s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qzc08.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V (or_intror(conj Width(conj Rdy Bounds))) LowBase Len Top Apart Run cell Own).
+ refine(public_routed_pool_frame s t r pos frontier live tag i rest root (Word value) key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Qzefe.

Module Qzeff.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzcd5 Qze99 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.
Theorem reusable_set_high {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run cell High.
assert(Apart:table_outside_segment cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qzc08.table_stride r)).
{ apply(proj1(apart_as_segments (fun b n=>b=cell /\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w [-> ->] Seg;right;destruct Ready as(Base & Width & Wide & Contents);pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c w Seg)as(_ & _ & End);lia. }
assert(Own:contained_word cell 8 cell)by(unfold contained_word;lia).
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(public_set_high_cell s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qzc08.table_stride r)cap frontier (Word value)key ret _ (proj1 Nx) ltac:(lia) ltac:(lia) _ Heap _ Limit M T V K Width Run cell High).
* split;[exact(conj Lay Head)|exists root,live,tag;auto].
* change(1<=array_half a)in Min;unfold cap,array_capacity;lia.
* change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+ refine(public_routed_pool_frame s t r pos frontier live tag i rest root (Word value) key ret Low An Pos _ M T V K Width Run cell 8 cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Qzeff.
