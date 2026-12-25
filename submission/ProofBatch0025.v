From Candidate Require Import ProofBatch0007 ProofBatch0004 ProofBatch0002 ProofBatch0014 ProofBatch0013 ProofBatch0000 ProofBatch0003 ProofBatch0006 ProofBatch0011 ProofBatch0022 ProofBatch0012 ProofBatch0023 ProofBatch0024 ProofBatch0001 ProofBatch0008 ProofBatch0005 ProofBatch0010 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.

Module Qz320.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qze0 Qz81 Qz55.
Open Scope N_scope.
Local Opaque evaluate.
Lemma caller_path_exit_memory {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\memory_globals t=memory_globals last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite H0;destruct(bool_decide _) eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
destruct H0 as (vs & Args & Look & Cl).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qz320.

Module Qz321.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qze3 Qz1da Qz1a5 Qz5 Qz3 Qzc Qz7f Qz80 Qzc7 Qzc8 Qz18 Qze0 Qzfc Qz1c6 Qzb Qz10.
Open Scope N_scope.
Definition start_call:prog 64:=Call(Some(None,None))(strlit "frame_start")[].
Definition process_launch_tail:=Seq start_call driver_tail.
Example root_frame_launch_path:prefix_target(before_call "frame_start") [] prepared=Some process_launch_tail.
Proof. reflexivity. Qed.
Definition snapshot_prefix:=before_mark(before_call "frame_start") prepared.







Import panProps.
Import extra.
Import option.
Import Qz81 Qzf7 Qz8f Qz173 Qze7 Qz11 Qz1c7.
Local Opaque guest_table evaluate source_work.









Import Qz320 Qz55.
End Qz321.

Module Qz322.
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
Local Opaque guestAst.


Local Opaque guest_table evaluate.
Section Pairs.
Context {F:Type} (start:state 64 F).
Let root:=Qz1e.entry_call.






End Pairs.
End Qz322.

Module Qz323.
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
Import Qz322 Qz2e0 Qzd4.
Lemma read_pair_before {F} tag (s t:state 64 F):locals t=locals s ->memory t=memory s ->memaddrs t=memaddrs s ->
structs t=structs s ->eval t(frame_operand tag)=eval s(frame_operand tag).
Proof. intros L M D S;destruct tag;cbn [frame_operand eval lookup_kvar OPT_MMAP];rewrite L,?M,?D,?S;reflexivity. Qed.
Definition pair_words {F} tag (s:state 64 F) scratch frame:Prop:=match tag with
|system_pair=>has_word s(strlit "system_mark")scratch /\exists p,has_word s(strlit "out")p /\gas_cell s p 88=panSem.Word frame
|transaction_pair=>has_word s(strlit "tx_frame_mark")scratch /\exists p,has_word s(strlit "out")p /\gas_cell s p 88=panSem.Word frame
|continuation_pair=>has_word s(strlit "child_mark")scratch /\has_word s(strlit "child_mem_mark")frame
|child_pair=>exists p,has_word s(strlit "child")p /\gas_cell s p 208=panSem.Word scratch /\gas_cell s p 224=panSem.Word frame end.
Lemma frame_operand_cell {F} (s:state 64 F) k off w:
eval s(panLang.Load One(Op Add[Var Local k;panLang.Const(n2w off)]))=Some(ValWord w) ->
exists p,has_word s k p /\gas_cell s p off=panSem.Word w.
Proof.
intro E;destruct(loaded_value_address _ _ _ E) as (addr & A & _ & Cell).
destruct(Qz5c.addition_inputs s _ _ _ A) as (p & delta & P & D & Sum).
change(Some(ValWord(n2w off))=Some(ValWord delta)) in D;injection D as <-;injection Sum as ->.
exists p;exact(conj P Cell).
Qed.
Lemma pair_at_input {F} tag (s:state 64 F) scratch frame:
eval s(scratch_operand tag)=Some(ValWord scratch) ->eval s(frame_operand tag)=Some(ValWord frame) ->pair_words tag s scratch frame.
Proof.
destruct tag;intros S Fm.
- split;[exact S|exact(frame_operand_cell s _ _ _ Fm)].
- split;[exact S|exact(frame_operand_cell s _ _ _ Fm)].
- exact(conj S Fm).
- destruct(frame_operand_cell s _ _ _ S) as (p & P & S0);destruct(frame_operand_cell s _ _ _ Fm) as (q & Q & F0).
unfold has_word in P,Q;rewrite P in Q;injection Q as <-;exists p;auto.
Qed.
Local Opaque guest_table guestAst evaluate.
End Qz323.

Module Qz324.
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
Definition first_key:=strlit "child_mark".
Definition second_key:=strlit "child_mem_mark".
Definition rec_field i:=panLang.Load One(Op Add[Var Local(strlit "rec");panLang.Const(n2w i)]):exp 64.
Inductive phase:=unseen|first_read|pair_read.
Definition read_step (key:mlstring) sh e name offset:=match sh with One=>bool_decide(key=name) && operand_eq e(rec_field offset)|_=>false end.
Definition preserve_names k:=bool_decide(k<>first_key /\ k<>second_key).
Definition dec_phase phase k sh e:=if read_step k sh e first_key 48 then first_read else match phase with
|first_read=>if read_step k sh e second_key 56 then pair_read else unseen
|pair_read=>if preserve_names k then pair_read else unseen|unseen=>unseen end.
Definition seq_phase phase p:=match phase with pair_read=>if frame_slot first_key p && frame_slot second_key p then pair_read else unseen|_=>unseen end.
Definition legal phase f (args:list(exp 64)):=match args with [Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=first_key) then match phase with pair_read=>true|_=>false end else true|_=>true end.
Fixpoint checked phase(p:prog 64):=match p with
|Dec k sh e q=>checked(dec_phase phase k sh e)q
|If _ a b=>checked unseen a &&checked unseen b
|Seq a b=>checked phase a &&checked(seq_phase phase a)b
|While _ q=>checked unseen q
|DecCall _ _ f args q=>legal phase f args &&checked unseen q
|panLang.Call(Some(_,Some(_,(_,q)))) f args=>legal phase f args &&checked unseen q
|panLang.Call _ f args=>legal phase f args
|_=>true end.
Definition check_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=checked unseen(fst(snd(snd d))).
Example continuation_sources_checked:forallb check_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma check_callee {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz81.entry_call s f args b ls sh ->checked unseen b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof continuation_sources_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=Qz1e.entry_call.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|first_read=>exists rec w,has_word s(strlit "rec")rec /\has_word s first_key w /\gas_cell s rec 48=panSem.Word w
|pair_read=>exists rec w v capture sh q,reached root start(Dec second_key sh(rec_field 56)q)capture /\
has_word capture(strlit "rec")rec /\gas_cell capture rec 48=panSem.Word w /\gas_cell capture rec 56=panSem.Word v /\clock s<=clock capture /\
has_word s first_key w /\has_word s second_key v end.
Lemma keep_pair (s u:state 64 F):clock u<=clock s ->
FLOOKUP(locals u)first_key=FLOOKUP(locals s)first_key ->FLOOKUP(locals u)second_key=FLOOKUP(locals s)second_key ->
observed pair_read s ->observed pair_read u.
Proof. intros Time A B (r & w & v & c & sh & q & R & K & X & Y & Earlier & W & V);exists r,w,v,c,sh,q;unfold has_word in *;rewrite A,B;repeat split;try assumption;lia. Qed.
Lemma read_step_ok k sh e name off:read_step k sh e name off=true ->k=name /\sh=One /\e=rec_field off.
Proof. destruct sh;try discriminate;intros H;apply andb_true_iff in H as (K & E);apply bool_decide_spec in K;apply operand_identical in E;auto. Qed.
Lemma on_decl mode k sh e q (s:state 64 F) v:reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->
observed mode s ->observed(dec_phase mode k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold dec_phase;destruct(read_step k sh e first_key 48) eqn:A.
- destruct(read_step_ok _ _ _ _ _ A) as (-> & -> & ->);destruct(shaped_one v(eq_sym Sh)) as (w & ->).
destruct(frame_operand_cell _ _ _ _ V) as (rec & K & Cell);exists rec,w;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
- destruct mode;[exact I| |].
+ destruct(read_step k sh e second_key 56) eqn:B;[|exact I];destruct(read_step_ok _ _ _ _ _ B) as (-> & -> & ->).
destruct(shaped_one v(eq_sym Sh)) as (w & ->);destruct(frame_operand_cell _ _ _ _ V) as (rec & K & Cell).
destruct Old as (r & sm & K2 & M & S);unfold has_word in K2;rewrite K in K2;injection K2 as <-.
exists rec,sm,w,s,One,q;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;reflexivity.
+ destruct(preserve_names k) eqn:N;[unfold preserve_names in N;apply bool_decide_spec in N|exact I].
apply(keep_pair s _);try exact Old;try apply N.le_refl;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Theorem reached_phase p s:code start=guest_table ->reached root start p s ->exists phase,checked phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (mode & Q & Seen);pose proof(path_code _ _ C _ _ Site) as Code;destruct H;cbn [checked] in Q.
+ exists(dec_phase mode x sh e);split;[exact Q|eapply on_decl;eassumption].
+ exists mode;apply andb_true_iff in Q;tauto.
+ exists(seq_phase mode p);apply andb_true_iff in Q;split;[tauto|].
destruct mode;try exact I;unfold seq_phase;destruct(_ && _)%bool eqn:Keep;[apply andb_true_iff in Keep as (K & Fm)|exact I].
apply(keep_pair s u);[exact(evaluate_clock _ _ _ _ H)|exact(frame_slot_sound _ _ K _ _ _ H I)|exact(frame_slot_sound _ _ Fm _ _ _ H I)|exact Seen].
+ exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
Qed.
End Observed.
Theorem continuation_pair_timed_snapshot {F} (start s:state 64 F) scratch frame:code start=guest_table ->
reached Qz1e.entry_call start(release_call(strlit "scratch_release")(scratch_operand continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists rec capture sh q,reached Qz1e.entry_call start(Dec second_key sh(rec_field 56)q)capture /\
clock s<=clock capture /\has_word capture(strlit "rec")rec /\gas_cell capture rec 48=panSem.Word scratch /\gas_cell capture rec 56=panSem.Word frame.
Proof.
intros C Site (M & Fm);destruct(reached_phase start _ s C Site) as (phase & Q & Ob);destruct phase;try discriminate Q.
destruct Ob as (rec & a & b & u & sh & q & At & K & X & Y & Time & Ma & Fb);unfold has_word in M,Fm,Ma,Fb.
change(FLOOKUP(locals s)first_key=Some(ValWord scratch)) in M;change(FLOOKUP(locals s)second_key=Some(ValWord frame)) in Fm.
rewrite M in Ma;injection Ma as <-;rewrite Fm in Fb;injection Fb as <-;exists rec,u,sh,q;auto 7.
Qed.
End Qz324.

Module Qz325.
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
Definition finish_body:=function_body guestFn_finish_child.
Inductive phase:=unseen|finish_entry|record_bound.
Definition initial_phase f:=if bool_decide(f=strlit "finish_child") then finish_entry else unseen.
Definition rec_decl k sh(e:exp 64):=match sh,e with One,Var Global g=>bool_decide(k=strlit "rec" /\g=strlit "cur_cont")|_,_=>false end.
Definition advance phase k sh e:=match phase with
|finish_entry=>if rec_decl k sh e then record_bound else unseen
|record_bound=>if bool_decide(k<>strlit "rec") then record_bound else unseen|unseen=>unseen end.
Definition inspected k (_:shape) e:=read_step k One e second_key 56.
Fixpoint checked_at phase(p:prog 64):=match p with
|Dec k sh e q=>(if inspected k sh e then match phase with record_bound=>true|_=>false end else true) &&checked_at(advance phase k sh e)q
|Seq a b|If _ a b=>checked_at unseen a &&checked_at unseen b
|While _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q)))) _ _=>checked_at unseen q
|_=>true end.
Definition checked_fn(d:funname*(list(varname*shape)*(prog 64*shape))):=checked_at(initial_phase(fst d))(fst(snd(snd d))).
Example finish_only_source:forallb checked_fn(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example finish_decl:FLOOKUP guest_table(strlit "finish_child")=Some([],(finish_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst guest_table evaluate finish_body.
Lemma checked_table_member rows f ps b rt:
FLOOKUP(FUPDATE_LIST FEMPTY rows) f=Some(ps,(b,rt)) ->
forallb checked_fn rows=true ->checked_at(initial_phase f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _)) Check _ Found).
Qed.
Local Transparent guest_table.
Lemma callee_checked {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz81.entry_call s f args b ls sh ->checked_at(initial_phase f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_table_member (functions guestAst) f ps q rt D finish_only_source).
Qed.
Local Opaque guest_table.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=Qz1e.entry_call.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|finish_entry=>reached root start finish_body s
|record_bound=>exists entry rec,reached root start finish_body entry /\memory s=memory entry /\clock s=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\has_word s(strlit "rec")rec end.
Lemma callee_observation (s:state 64 F) f args b ls sh:code s=guest_table ->Qz81.entry_call s f args b ls sh ->
reached root start b(set_locals ls(dec_clock s)) ->observed(initial_phase f)(set_locals ls(dec_clock s)).
Proof.
intros C (vs & _ & L & _) Site;unfold initial_phase;destruct(bool_decide _) eqn:Is;[apply bool_decide_spec in Is;subst f|exact I].
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C finish_decl L) as ->;exact Site.
Qed.
Lemma rec_declaration k sh e:rec_decl k sh e=true ->k=strlit "rec" /\sh=One /\e=Var Global(strlit "cur_cont").
Proof. unfold rec_decl;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H;intuition congruence. Qed.
Lemma advance_ok phase k sh e (s:state 64 F) v:eval s e=Some v ->sh=shape_of v ->observed phase s ->observed(advance phase k sh e)(set_var k v s).
Proof.
intros V Sh Old;destruct phase;[exact I| |].
- cbn [advance];destruct(rec_decl k sh e) eqn:R;[|exact I];destruct(rec_declaration _ _ _ R) as (-> & -> & ->);destruct(shaped_one v(eq_sym Sh)) as (w & ->).
exists s,w;split;[exact Old|split;[reflexivity|split;[reflexivity|split;[exact V|]]]];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn [advance];destruct(bool_decide _) eqn:K;[apply bool_decide_spec in K|exact I];destruct Old as (entry & rec & At & Mem & Time & Cur & W).
exists entry,rec;split;[exact At|split;[exact Mem|split;[exact Time|split;[exact Cur|]]]];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
Qed.
Theorem reached_phase p s:code start=guest_table ->reached root start p s ->exists phase,checked_at phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (mode & Q & Obs);pose proof(path_code _ _ C _ _ Site) as Code;pose proof(reached_child _ _ _ _ _ _ Site H) as At;destruct H;cbn [checked_at] in Q.
+ exists(advance mode x sh e);apply andb_true_iff in Q;split;[tauto|eapply advance_ok;eassumption].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+ exists(initial_phase f);exact(conj(callee_checked _ _ _ _ _ _ Code H)(callee_observation _ _ _ _ _ _ Code H At)).
+ exists(initial_phase f);exact(conj(callee_checked _ _ _ _ _ _ Code H)(callee_observation _ _ _ _ _ _ Code H At)).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
Qed.
End Reach.
Theorem finish_entry_at_read {F} (start capture:state 64 F) rec sh q:
code start=guest_table ->reached Qz1e.entry_call start (Dec second_key sh(rec_field 56)q)capture ->
has_word capture(strlit "rec")rec ->exists entry,reached Qz1e.entry_call start finish_body entry /\
clock capture=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\memory capture=memory entry.
Proof.
intros C At K;destruct(reached_phase start _ _ C At) as (mode & Q & Obs);cbn [checked_at] in Q;apply andb_true_iff in Q as (OK & _).
destruct mode;try discriminate OK;destruct Obs as (entry & r & R & Mem & Time & Cur & W).
unfold has_word in W,K;rewrite K in W;injection W as <-;exists entry;auto.
Qed.
Theorem finish_entry_timed_pair {F} (start s:state 64 F) scratch frame:code start=guest_table ->
reached Qz1e.entry_call start(release_call(strlit "scratch_release")(scratch_operand continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists entry rec,reached Qz1e.entry_call start finish_body entry /\clock s<=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell entry rec 48=panSem.Word scratch /\gas_cell entry rec 56=panSem.Word frame.
Proof.
intros C Site Values;destruct(continuation_pair_timed_snapshot _ _ _ _ C Site Values) as (rec & cap & sh & q & At & Before & K & X & Y).
destruct(finish_entry_at_read _ _ _ _ _ C At K) as (entry & R & Time & Cur & Mem).
exists entry,rec;split;[exact R|split;[lia|split;[exact Cur|unfold gas_cell in *;rewrite <-Mem;auto]]].
Qed.
End Qz325.

Module Qz326.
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
Definition finish_header(p:prog 64):=match p with Dec k sh e _=>rec_decl k sh e|_=>false end.
Definition outside_finish f:=negb(bool_decide(f=strlit "finish_child")).
Definition outside_driver:=excludes_site finish_header outside_finish.
Definition driver_body:=function_body guestFn_run_frames.








Local Opaque guestAst.
End Qz326.

Module Qz327.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Definition frame_driver_header(p:prog 64):=match p with
|Dec k _ _ (Seq (While _ (Dec d _ _ _)) _)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")
|_=>false end.
Definition driver_named(f:funname):=bool_decide(f=strlit "run_frames").
Definition invokes_driver(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>driver_named f|_=>false end.
Definition discard_named(f:funname)(p:prog 64):=match p with Call (Some(None,None)) name []=>bool_decide(name=f)|_=>false end.
Definition returns_child(p:prog 64):=match p with panLang.Return(Var Local k)=>bool_decide(k=strlit "child")|_=>false end.
Definition at_driver_tail(p:prog 64):=match p with Seq a b=>discard_named(strlit "run_frames")a &&returns_child b|_=>false end.
Definition at_start_tail(p:prog 64):=match p with Seq a b=>discard_named(strlit "frame_start")a &&at_driver_tail b|_=>false end.
Definition no_origin {A:Type}(_:A):=false.
Definition origins_checked mark parent call:=
forallb(declaration_origin mark call)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent mark parent)(fun _=>true))(functions guestAst)=true.
Example driver_origins_checked:origins_checked frame_driver_header no_origin driver_named /\
origins_checked invokes_driver at_driver_tail no_origin /\ origins_checked at_driver_tail at_start_tail no_origin.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma discard_named_exact f p:discard_named f p=true ->p=Call(Some(None,None))f[].
Proof.
unfold discard_named;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma returns_child_exact p:returns_child p=true ->p=panLang.Return(Var Local(strlit "child")).
Proof.
unfold returns_child;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma driver_tail_exact p:at_driver_tail p=true ->p=driver_tail.
Proof. destruct p;try discriminate;cbn [at_driver_tail];rewrite andb_true_iff;intros(A & B);rewrite(discard_named_exact _ _ A),(returns_child_exact _ B);reflexivity. Qed.
Lemma start_tail_exact p:at_start_tail p=true ->p=process_launch_tail.
Proof. destruct p;try discriminate;cbn [at_start_tail];rewrite andb_true_iff;intros(A & B);rewrite(discard_named_exact _ _ A),(driver_tail_exact _ B);reflexivity. Qed.
Local Opaque guestAst guest_table evaluate.
End Qz327.

Module Qz328.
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
Import Qz321 Qz2ea Qz17a Qz8c Qzd4 Qz5 Qz3.
Open Scope N_scope.
Definition snapshot_store:prog 64:=Store(gas_addr(strlit "cur_cont")24)(Var Local(strlit "snapshot")).
Example snapshot_cut_shape:snapshot_prefix=Seq Skip(DecCall(strlit "snapshot") One (strlit "state_snapshot") [] (Seq snapshot_store Skip)).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma snapshot_effect {F} (s t:state 64 F) rec:
code s=guest_table ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(snapshot_prefix,s)=(None,t) ->
globals t=globals s /\forall addr,addr<>(rec+n2w 24)%w ->memory t addr=memory s addr.
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP option.OPTION_BIND] in E.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_locals dec_clock globals] in E.
change (globals(dec_clock s)) with (globals s) in E.
destruct(FLOOKUP(globals s)(strlit "journal_n")) as [v|] eqn:V;[|discriminate E].
destruct(_<=?_) eqn:Size;[|discriminate E].
destruct(_ && _)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as [Shape _];apply bool_decide_spec in Shape;destruct v as [atom|fields|nm fields];try discriminate Shape.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn snapshot_store) in E.
cbn [snapshot_store evaluate_body] in E.
match type of E with context[eval ?u (gas_addr _ _)]=>rewrite(gas_address_eval u _ _ 24 Cur) in E end.
cbn [eval set_var set_locals locals] in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn [ValWord flatten] in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem) as [m|] eqn:Store end;[|discriminate E].
rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E;injection E as <-.
split;[reflexivity|intros addr Sep];apply(misses_words_sound addr (rec+n2w 24)%w [atom] (memaddrs s) (memory s) m);[split;[exact Sep|exact I]|exact Store].
Qed.

Import Qz1c6 Qz4a Qzfc Qz2e9 Qze0 Qz1da Qz55.
End Qz328.

Module Qz329.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qzef Qze1 Qz1.
Definition snapshot_before_start:prog 64:=Seq snapshot_store process_launch_tail.
Definition root_snapshot_bind:prog 64:=DecCall(strlit "snapshot")One(strlit "state_snapshot")[]snapshot_before_start.
Example root_prepare_tail_shape:prepared=Seq panLang.Skip root_snapshot_bind.
Proof. reflexivity. Qed.
Definition is_snapshot_address(e:exp 64):=match e with Op Add [Var Global k;Const w]=>bool_decide(k=strlit "cur_cont") &&bool_decide(w=n2w 24)|_=>false end.
Definition is_snapshot_var(e:exp 64):=match e with Var Local k=>bool_decide(k=strlit "snapshot")|_=>false end.
Definition is_snapshot_store(p:prog 64):=match p with panLang.Store a e=>is_snapshot_address a &&is_snapshot_var e|_=>false end.
Definition before_start_mark(p:prog 64):=match p with Seq a b=>is_snapshot_store a &&at_start_tail b|_=>false end.
Definition snapshot_bind_mark(p:prog 64):=match p with DecCall k One f [] b=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&before_start_mark b|_=>false end.
Definition prepared_mark(p:prog 64):=match p with Seq panLang.Skip b=>snapshot_bind_mark b|_=>false end.
Example snapshot_origins:origins_checked at_start_tail before_start_mark no_origin /\
origins_checked before_start_mark snapshot_bind_mark no_origin /\origins_checked snapshot_bind_mark prepared_mark no_origin.
Proof. vm_compute;repeat split;reflexivity. Qed.
Ltac solve_mark_match H:=repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
Lemma snapshot_store_exact p:is_snapshot_store p=true ->p=snapshot_store.
Proof.
destruct p;try discriminate;cbn [is_snapshot_store];rewrite andb_true_iff;intros(A & B).
unfold is_snapshot_address in A;solve_mark_match A;apply andb_true_iff in A as(K & W);apply bool_decide_spec in K,W;subst.
unfold is_snapshot_var in B;solve_mark_match B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma before_start_exact p:before_start_mark p=true ->p=snapshot_before_start.
Proof. destruct p;try discriminate;cbn [before_start_mark];rewrite andb_true_iff;intros(A & B);rewrite(snapshot_store_exact _ A),(start_tail_exact _ B);reflexivity. Qed.
Lemma snapshot_bind_exact p:snapshot_bind_mark p=true ->p=root_snapshot_bind.
Proof.
intro H;unfold snapshot_bind_mark in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K & N) & B).
apply bool_decide_spec in K,N;subst;rewrite(before_start_exact _ B);reflexivity.
Qed.
Lemma prepared_exact p:prepared_mark p=true ->p=prepared.
Proof. intro H;unfold prepared_mark in H;solve_mark_match H;rewrite(snapshot_bind_exact _ H);reflexivity. Qed.
Local Opaque guest_table guestAst evaluate.
End Qz329.

Module Qz32a.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e.

Import Qz31f.
Section catalogue.
Variable selected:prog 64->bool.
Fixpoint collect_sites(p:prog 64):list(prog 64):=
(if selected p then [p] else []) ++match p with
|Seq a b|If _ a b=>collect_sites a++collect_sites b
|While _ a|Dec _ _ _ a|DecCall _ _ _ _ a|Call(Some(_,Some(_,(_,a))))_ _=>collect_sites a
|_=>[] end.
Definition collect_decl(d:funname*(list(varname*shape)*(prog 64*shape))):=collect_sites(fst(snd(snd d))).
Definition guest_sites root:=collect_sites root++List.flat_map collect_decl (functions guestAst).
Lemma callable_sites fs f args p rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(args,(p,rt)) ->
forall q,List.In q(collect_sites p) ->List.In q(List.flat_map collect_decl fs).
Proof.
intros D q I;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as[v|] eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply in_flat_map;exists(f,(args,(p,rt)));split;assumption.
Qed.
Lemma guest_called_sites f args p rt:FLOOKUP guest_table f=Some(args,(p,rt)) ->
forall q,List.In q(collect_sites p) ->List.In q(List.flat_map collect_decl (functions guestAst)).
Proof. exact(callable_sites (functions guestAst) f args p rt). Qed.
Local Opaque guestAst guest_table.
Lemma called_sites {F} root(s:state 64 F) f xs p ls rt:
code s=guest_table ->entry_call s f xs p ls rt ->
forall q,List.In q(collect_sites p) ->List.In q(guest_sites root).
Proof.
intros C (vs & _ & L & _) q I;unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as[[params [b sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];apply in_or_app;right;exact(guest_called_sites _ _ _ _ D q I).
Qed.
Lemma reached_sites {F} root(start s:state 64 F) p:code start=guest_table ->reached root start p s ->
forall q,List.In q(collect_sites p) ->List.In q(guest_sites root).
Proof.
intros Code R;induction R as[|a u b v At IH Edge].
- intros;apply in_or_app;auto.
- pose proof(path_code _ _ Code _ _ At) as Cu;destruct Edge;intros q0 I.
all:try solve[eapply called_sites;[exact Cu|eassumption|exact I]].
all:try solve[exact(IH q0 I)].
all:apply IH;cbn [collect_sites];apply in_or_app;right;try assumption.
all:try solve[apply in_or_app;auto].
destruct(negb _) in I;apply in_or_app;auto.
Qed.
Theorem reached_selected {F} root(start s:state 64 F) p:code start=guest_table ->reached root start p s ->
selected p=true ->List.In p(guest_sites root).
Proof.
intros C R S;apply(reached_sites root start s p C R);destruct p;cbn [collect_sites];apply in_or_app;left;rewrite S;left;reflexivity.
Qed.
End catalogue.
End Qz32a.

Module Qz32b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Definition after_open_site:=Seq preparation prepared.
Definition root_open_cont:=Seq panLang.Skip after_open_site.
Definition preparation_parent(p:prog 64):=match p with Seq _ b=>prepared_mark b|_=>false end.
Definition open_cont_mark(p:prog 64):=match p with Seq panLang.Skip b=>preparation_parent b|_=>false end.
Definition sole_parent(mark:prog 64->bool)(parent:prog 64):=
origins_checked mark(immediate_mark mark)no_origin /\
guest_sites(immediate_mark mark) Qz1e.entry_call=[parent] /\
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)Qz1e.entry_call=true /\ mark Qz1e.entry_call=false.
Example preparation_origins:sole_parent prepared_mark after_open_site /\sole_parent preparation_parent root_open_cont /\sole_parent open_cont_mark root_open.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma recover_sole_parent {F} mark parent(start s:state 64 F) q:
sole_parent mark parent ->code start=guest_table ->reached Qz1e.entry_call start q s ->mark q=true ->
exists x,reached Qz1e.entry_call start parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & Initial & Off) C At M.
destruct(reached_incoming mark _ _ D P Qz1e.entry_call start s q C Initial Off At M)
as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C R Matched) as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Theorem reached_preparation_operand_origin {F}(start s:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start prepared s ->exists x u en z ret,
reached Qz1e.entry_call start root_open x /\
reached Qz1e.entry_call start (function_body guestFn_frame_open) en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
has_word en(strlit "kind")(n2w 0) /\ (exists msg,has_word en(strlit "msg")msg /\has_word x(strlit "msg")msg) /\memory_globals en=memory_globals x /\ memory_globals u=memory_globals z /\
reached Qz1e.entry_call start after_open_site u /\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A & B & D).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl) as(u & Ready & Step);unfold after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End Qz32b.

Module Qz32c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz1 Qz63 Qz314 Qz316 Qz323 Qz2e0.
Open Scope N_scope.
Local Opaque evaluate.

Definition restore_pair tag :=
Seq (release_call (strlit "scratch_release") (scratch_operand tag))
(release_call (strlit "frame_mem_release") (frame_operand tag)).

Theorem completed_pair_arenas {F} tag (s t:state 64 F) :
code s=guest_table -> guest_arenas s ->
(forall scratch frame, eval s (scratch_operand tag)=Some(ValWord scratch) ->
eval s (frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->
evaluate (restore_pair tag,s)=(None,t) -> guest_arenas t.
Proof.
intros Code (hp & fp & sp & (Heap & Fp & Sp) & Order) Marks Run.
unfold restore_pair in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate (release_call (strlit "scratch_release") (scratch_operand tag),s)) as [[r|] u] eqn:First;[discriminate|].
destruct (release_call_effect _ _ _ _ _ scratch_release_decl Code First) as (scratch & ReadS & Scratch & Memory & Locals).
destruct (release_call_effect _ _ _ _ _ frame_release_decl (eq_trans (evaluate_code_invariant _ _ _ _ First) Code) Run)
as (frame & ReadF & Frame & _ & _).
destruct (evaluate_invariants _ _ _ _ First) as (Domain & _ & _ & _ & _ & Structs & _).
rewrite (read_pair_before tag s u Locals Memory Domain Structs) in ReadF.
destruct (Marks _ _ ReadS ReadF) as (End & Align & Safe).
exists hp,frame,scratch;split.
- unfold arena_pointers;rewrite Frame,Scratch,!FLOOKUP_UPDATE;auto.
- unfold ordered_arenas,safe_frame_mark in *;tauto.
Qed.
End Qz32c.

Module Qz32d.
Import Base Classical.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import Ast.
Import Qz316 Qz314 Qz32c.

Definition following_pair tag (p:prog 64):bool :=
match p with
|Call (Some (None,None)) f [x] =>
bool_decide(f=strlit "frame_mem_release") && operand_eq x (frame_operand tag)
|_=>false
end.

Lemma following_pair_sound tag p :
following_pair tag p=true ->p=release_call (strlit "frame_mem_release") (frame_operand tag).
Proof.
destruct p;cbn [following_pair];try discriminate.
destruct o as [[dest handler]|];try discriminate;destruct dest,handler;try discriminate.
destruct l as [|x [|y xs]];try discriminate.
intros H;apply Bool.andb_true_iff in H as [Name Operand].
apply bool_decide_spec in Name;apply operand_identical in Operand;subst;reflexivity.
Qed.

Definition pair_tag a b :=
match preceding_pair a with
|Some tag=>if following_pair tag b then Some tag else None
|None=>None
end.

Lemma pair_tag_sound a b tag:pair_tag a b=Some tag ->Seq a b=restore_pair tag.
Proof.
unfold pair_tag;destruct (preceding_pair a) as [kind|] eqn:First;[|discriminate].
destruct (following_pair kind b) eqn:Second;[|discriminate].
intro E;injection E as <-;rewrite (preceding_checked _ _ First), (following_pair_sound _ _ Second);reflexivity.
Qed.

Definition only_lexical_release f (args:list(exp 64)) :=
if bool_decide(f=strlit "frame_mem_release") then false
else if bool_decide(f=strlit "scratch_release") then
match args with [Var Local key]=>bool_decide(key=strlit "mark")|_=>false end
else true.

Fixpoint complete_pairs (p:prog 64):bool :=
match p with
|Seq a (Seq b tail as rest)=>
match pair_tag a b with Some _=>complete_pairs tail|None=>complete_pairs a && complete_pairs rest end
|Seq a b=>
match pair_tag a b with Some _=>true|None=>complete_pairs a && complete_pairs b end
|While _ b|Dec _ _ _ b=>complete_pairs b
|If _ a b=>complete_pairs a && complete_pairs b
|DecCall _ _ f args b=>only_lexical_release f args && complete_pairs b
|Call (Some (_,Some (_,(_,h)))) f args=>only_lexical_release f args && complete_pairs h
|Call _ f args=>only_lexical_release f args
|_=>true
end.

Example guest_release_pairs_complete :
forallb (fun d=>complete_pairs (fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz32d.

Module Qz32e.
Import Base.
Import finite_map alist.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qz32d.
Local Opaque guestAst.

Lemma complete_pairs_callee {F} (s:state 64 F) f args body ls sh:
code s=guest_table ->Qz81.entry_call s f args body ls sh ->complete_pairs body=true.
Proof.
intros Code (values & Args & Entry & Clock).
unfold lookup_code in Entry;rewrite Code in Entry.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Entry;[injection Entry as <- _ _|discriminate].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in Decl.
rewrite FLOOKUP_FUPDATE_LIST in Decl.
destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate].
injection Decl as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found.
pose proof guest_release_pairs_complete as Checked.
apply forallb_forall with (x:=(f,(ps,(q,rt)))) in Checked;[exact Checked|exact Found].
Qed.
End Qz32e.

Module Qz32f.
Import Base.
Import panLang.
Import panSem.
Import Qz5 Qz81 Qz32d Qz32e.

Inductive pair_prefix : prog 64 -> Prop :=
|pair_at_end a b tag:pair_tag a b=Some tag ->pair_prefix(Seq a b)
|pair_before_tail a b tail tag:pair_tag a b=Some tag ->pair_prefix(Seq a(Seq b tail)).

Lemma complete_children {F} p (s:state 64 F) q u:
code s=guest_table ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->complete_pairs q=true.
Proof.
intros C P Prefix Child;destruct Child;try solve[eapply complete_pairs_callee;eassumption].
all: cbn [complete_pairs] in P;try exact P.
all: try solve[apply Bool.andb_true_iff in P;tauto].
all: try match goal with |- complete_pairs ?q=true =>
lazymatch type of P with context[match ?b with Seq _ _=>_ | _=>_ end] => destruct b end;
cbn [complete_pairs] in P;
repeat match type of P with context[match pair_tag ?a ?b with _=>_ end] =>
destruct(pair_tag a b) eqn:Tag;[exfalso;apply Prefix;first[eapply pair_at_end;exact Tag|eapply pair_before_tail;exact Tag]|] end;
apply Bool.andb_true_iff in P;tauto end.
all: try solve[destruct(negb _);apply Bool.andb_true_iff in P;tauto].
Qed.
End Qz32f.

Module Qz330.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qze1 Qz32d Qz32f Qz32c Qz316 Qz314.
Local Opaque evaluate.

Definition scratch_restore tag:=release_call (strlit "scratch_release") (scratch_operand tag).
Definition frame_restore tag:=release_call (strlit "frame_mem_release") (frame_operand tag).

Lemma paired_prefix_forms p : pair_prefix p ->
exists tag, p=Seq (scratch_restore tag) (frame_restore tag) \/
exists tail,p=Seq (scratch_restore tag) (Seq (frame_restore tag) tail).
Proof.
intros [a b tag Match|a b tail tag Match];exists tag;pose proof(pair_tag_sound _ _ _ Match) as E.
- left;exact E.
- right;exists tail;unfold restore_pair in E;injection E as -> ->;reflexivity.
Qed.

Lemma release_child_is_body {F} f arg (s u:state 64 F) q :
child_run (release_call f arg) s q u ->
exists ls sh,Qz81.entry_call s f [arg] q ls sh.
Proof. intro Edge;inversion Edge;subst;eexists; eexists;eassumption. Qed.

Lemma seq_child_cases {F} a b (s u:state 64 F) q :
child_run (Seq a b) s q u -> (q=a /\ u=s) \/ (q=b /\ evaluate(a,s)=(None,u)).
Proof. intro Edge;inversion Edge;subst;auto. Qed.

Lemma pair_tag_canonical tag:
pair_tag (scratch_restore tag) (frame_restore tag)=Some tag.
Proof. destruct tag;reflexivity. Qed.
End Qz330.

Module Qz331.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz32b Qz31f Qz32a Qz5 Qz1e Qz330 Qz316.

Definition system_scratch_site p:=match preceding_pair p with Some system_pair=>true|_=>false end.
Definition system_frame_pair_site:=immediate_mark system_scratch_site.
Definition system_copy_parent_site:=immediate_mark system_frame_pair_site.
Definition system_frame_pair:=List.hd panLang.Skip (guest_sites system_frame_pair_site Qz1e.entry_call).
Definition system_copy_then_pair:=List.hd panLang.Skip (guest_sites system_copy_parent_site Qz1e.entry_call).
Definition system_return_copy:=match system_copy_then_pair with Seq p _=>p|_=>panLang.Skip end.
Example system_pair_ancestry:
sole_parent system_scratch_site system_frame_pair /\
sole_parent system_frame_pair_site system_copy_then_pair.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example system_copy_pair_shape:
system_copy_then_pair=Seq system_return_copy system_frame_pair.
Proof. reflexivity. Qed.
End Qz331.

Module Qz332.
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


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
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
End Qz332.

Module Qz333.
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


Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31e Qz332 Qz31b.
Section Property.
Variable property:option(panSem.v 64)->Prop.
Definition pointer_property {F}(s:state 64 F):=property(FLOOKUP(globals s)(strlit "heap_ptr")).
Definition pointer_post {F} lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->pointer_property s ->pointer_property t.
Definition pointer_children {F} lower p (s:state 64 F):=forall q u,child_run p s q u ->pointer_post lower q u.
Lemma same_pointer_property {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
pointer_property s ->pointer_property t.
Proof. unfold pointer_property;intros ->;trivial. Qed.
Lemma pointer_destination {F} kind k v (s:state 64 F):destination_ok(strlit "heap_ptr")(Some(kind,k))=true ->
pointer_property s ->pointer_property(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn [destination_ok];intro Ne;apply bool_decide_spec in Ne.
apply same_pointer_property;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate guest_table pointer_property.
Theorem pointer_call_post {F} lower kind f args (s:state 64 F):
writes_other_heap(Call kind f args)=true ->pointer_children lower (Call kind f args)s ->
pointer_post lower (Call kind f args)s.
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
apply pointer_destination;[unfold writes_other_heap in Q;change((true && (destination_ok (strlit "heap_ptr")(Some(k,key)) && match h with Some(_,(_,b0))=>writes_other_heap b0|None=>true end))%bool=true) in Q;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem pointer_binding_post {F} lower key shape f args q (s:state 64 F):
pointer_children lower (DecCall key shape f args q)s ->pointer_post lower (DecCall key shape f args q)s.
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
Local Opaque guest_table evaluate.
Lemma elementary_pointer_post {F} lower p (s:state 64 F):
code s=guest_table ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->pointer_post lower p s.
Proof. intros C Q r t E _ _;apply same_pointer_property;exact(run_keeps_key _ _ (no_callees_checked _) (p,s) C Q _ _ E). Qed.
Theorem pointer_step_post {F} lower p (s:state 64 F):
code s=guest_table ->writes_other_heap p=true ->pointer_children lower p s ->pointer_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_pointer_post;[exact C|exact Q]|apply pointer_call_post;assumption|apply pointer_binding_post;exact Children].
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

End Property.
End Qz333.

Module Qz334.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz18 Qz63 Qz75.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz76.
Import finite_map.
Import string.
Section Invariant.
Variable holds:fmap mlstring (panSem.v 64)->Prop.
Hypothesis unrelated:forall gs key v,safe_destination Global key=true ->holds gs ->holds(gs |+ (key,v)).
Definition credit_effect {F} p := forall (s t:state 64 F) r,mapped s -> holds(globals s) ->
evaluate(p,s)=(r,t) -> successful r -> holds(globals t).
Definition credit_call_effect {F} f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 F) v,mapped s -> holds(globals s) -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> holds(globals t).
Definition credit_env {F} allow := forall f,allow f=true -> @credit_call_effect F f.
Lemma write_safe_credit {F} k key v (s:state 64 F) :
safe_destination k key=true -> holds(globals s) -> holds(globals(set_kvar k key v s)).
Proof. destruct k;[auto|apply unrelated]. Qed.
Lemma inert_credit {F} p : inert_primitive p=true -> @credit_effect F p.
Proof.
destruct p;cbn [inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
unfold sh_mem_load in E;
repeat first [solve [injection E as <- <-;exact A]|
solve [injection E as <- <-;exact (write_safe_credit _ _ _ s H A)]|
match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.

Lemma while_credit {F} g b : @credit_effect F b -> @credit_effect F (While g b).
Proof.
intros P s;remember (clock s) as fuel eqn:K;revert s K;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (bool_decide _);[injection E as <- <-;exact A|].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as Le;cbn [dec_clock clock set_clock] in Le.
destruct o as [exit|];[destruct exit|];try solve [injection E as <- <-;eapply (P (dec_clock s) _ _ M A B);exact Ok || exact I];try solve [injection E as <- <-;contradiction].
all: exact (IH (clock u) ltac:(lia) u eq_refl t r (mapped_preserved _ _ _ _ B M) (P (dec_clock s) _ _ M A B I) E Ok).
Qed.

Lemma credit_check_sound {F} allow : @credit_env F allow -> forall p,arena_check allow p=true -> @credit_effect F p.
Proof.
intros Env p;induction p;cbn [arena_check];try apply inert_credit;try apply IHp;try (intros Check;apply while_credit,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact (IHp Check u0 _ _ M A B Ok) end.
- apply Bool.andb_true_iff in Check as [CL CR];destruct (evaluate(p1,st)) as [[r1|] u] eqn:B;[injection E as <- <-;exact (IHp1 CL _ _ _ M A B Ok)|].
exact (IHp2 CR _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 CL _ _ _ M A B I) E Ok).
- apply Bool.andb_true_iff in Check as [CL CR];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 CL _ _ _ M A E Ok)|exact (IHp2 CR _ _ _ M A E Ok)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as [[[[kind key]|] [handler|]]|];try destruct handler as [tag [slot handler]];cbn [inert_primitive] in Check;try discriminate Check.
all: try apply Bool.andb_true_iff in Check as [Check Safe].
all: destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|exact (write_safe_credit _ _ _ (set_locals (locals st) u) Safe Post)].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Lemma extend_credit_env {F} allow f : @credit_env F allow -> @credit_env F (add_arena_routine allow f).
Proof.
intros Env;unfold add_arena_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (arena_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (credit_check_sound allow Env body Check st t _ M A Run I) end.
Qed.
End Invariant.
End Qz334.

Module Qz335.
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
Definition allocator_only f:=bool_decide(f=strlit "alloc").
Definition fill_helpers:=map strlit ["_node_needs_rlp";"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";
"rlp_bytes_encoded_len";"rlp_value_encoded_len";"_node_rlp_begin";"mpt_fail";"node_ref_len";"rlp_list_header_len";
"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";"memcpy";"rlp_encode_bytes";"memzero";"keccak_f1600";
"keccak_absorb_block";"keccak256";"node_hash_cached";"node_write_ref";"_node_rlp_finish"].
Definition fill_credit_table:=fold_left add_arena_routine fill_helpers allocator_only.
End Qz335.

Module Qz336.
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




Definition fill_push_arm:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If _ p _)))))=>p|_=>panLang.Skip end.
Definition fill_pop_arm:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If _ _ p)))))=>p|_=>panLang.Skip end.
Definition fill_decision:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If e _ _)))))=>e|_=>Const(n2w 0) end.
Definition fill_push_tail:=match fill_push_arm with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example fill_push_code:fill_push_arm=DecCall(strlit "cf")One(strlit "scratch_alloc")[Const(n2w 48)]fill_push_tail.
Proof. reflexivity. Qed.
End Qz336.

Module Qz337.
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
Lemma normal_reached_decl {F} root (start:state 64 F) k sh e p (s t:state 64 F):
reached root start (Dec k sh e p) s -> evaluate(Dec k sh e p,s)=(None,t) ->
exists v last,eval s e=Some v /\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(None,last) /\t=leave_local s last k.
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as [v|] eqn:V in E;[|discriminate E].
destruct(bool_decide _) eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(p,_)) as [r last] eqn:R in E;injection E as -> <-.
exists v,last;split;[exact V|split;[eapply reached_child;[exact Site|apply dec_run;assumption]|auto]].
Qed.
Definition reached_delete_call {F} root (start s t:state 64 F) rv:=exists (args:list (panSem.v 64)) ls sh (entry last:state 64 F),
reached root start (function_body guestFn_htab_del) entry /\ lookup_code (code s) (strlit "htab_del") args=Some(function_body guestFn_htab_del,(ls,sh)) /\
state_frame entry=state_frame s /\ locals entry=ls /\
evaluate(function_body guestFn_htab_del,entry)=(Some(panSem.Return rv),last) /\ state_frame t=state_frame last /\ (forall tab,has_word s (strlit "t") tab -> has_word entry (strlit "t") tab).
Lemma actual_reached_deletion {F} root (start s t:state 64 F):reached root start truncate_body s ->code s=guest_table ->
evaluate(truncate_body,s)=(None,t) ->
locals t=locals s /\ exists rv,reached_delete_call root start s t rv /\ (rv<>ValWord(n2w 1) -> t=set_clock (clock t) s).
Proof.
intros Site C E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site E) as (pos & u & _ & R1 & Tail & ->).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ R1 Tail) as (leaf & z & _ & R2 & Call & ->).
lazymatch type of Call with evaluate(_,?q)=_=>set (arg_state:=q) in * end.
rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [args|] eqn:A in Call;try discriminate Call.
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in Call;try discriminate Call.
assert (Fn:FLOOKUP guest_table (strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One))) by (vm_compute;reflexivity).
assert (Code:code arg_state=guest_table) by exact C.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct (clock arg_state=?0) eqn:Clock in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context [evaluate(?p,?st)]=>set (entry:=st) in *;destruct (evaluate(p,entry)) as [[r|] last] eqn:B in Call end;try discriminate Call.
destruct r;try discriminate Call;destruct (negb _) in Call;try discriminate Call;injection Call as <-.
lazymatch goal with |- locals ?t=locals s /\ _=>set (finish:=t) end.
assert (Loc:locals finish=locals s).
{ unfold finish;apply undo_binding with (v:=pos);apply undo_binding with (v:=leaf);reflexivity. }
split;[exact Loc|exists v;split].
- exists args,(locals entry),One,entry,last;split;[eapply reached_child;[exact R2|eapply called_run with (rt:=One);exists args;split;[exact A|split;[exact L|apply N.eqb_neq;exact Clock]]]|];repeat split;try exact B;try reflexivity;try exact L.
intros tab H;cbn [extra.OPT_MMAP] in A.
assert (Ta:FLOOKUP (locals arg_state) (strlit "t")=Some(ValWord tab)).
{ unfold arg_state;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact H. }
change (FLOOKUP (locals arg_state) (strlit "t")) with (eval arg_state (Var Local (strlit "t"))) in Ta.
rewrite Ta in A;cbn [option.OPTION_BIND Basics.compose] in A.
lazymatch type of A with context [eval arg_state ?k]=>destruct (eval arg_state k) eqn:Key in A end;[|discriminate A].
cbn [option.OPTION_BIND Basics.compose] in A;injection A as <-;reflexivity.
- intro Miss;apply recover_clock;[exact Loc|exact (unsuccessful_deletion_preserves_frame entry last v C B Miss)].
Qed.
End Qz337.

Module Qz338.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Qz68 Qz9a Qz99 Qza5 Qz67 Qza6 Qza9 Qz63 Qz4e Qz4f Qza3 Qz3.
Local Opaque guest_table evaluate.
Lemma returning_mpt_guard_false {F} g args tail (s t:state 64 F) out:
code s=guest_table ->
evaluate(Seq (If g (panLang.Call (Some(None,None)) (strlit "mpt_fail") args) panLang.Skip) tail,s)=(Some(panSem.Return out),t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate E;destruct(bool_decide(w=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;subst w;reflexivity.
- cbn [negb] in E;destruct(evaluate(panLang.Call _ _ _,s)) as [[r|] u] eqn:R;[injection E as -> ->|];exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C R I).
Qed.
Theorem extension_record_slice {F} (s t:state 64 F) hp fp sp arr p n np nl flag out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "n")n ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\memory t(q+n2w 64)%w=panSem.Word np /\memory t(q+n2w 72)%w=panSem.Word nl /\0<w2n nl.
Proof.
intros C Ptr Ord A P Narg Cn E.
pose proof(returning_mpt_guard_false _ _ _ s t out C E) as Guard.
cbn [eval] in Guard;rewrite Cn in Guard;cbn [ValWord word_cmp] in Guard.
assert(Pos:0<w2n nl).
{ destruct(N.eq_dec (w2n nl) 0) as [Zero|Pos];[|lia].
assert(Z:nl=n2w 0) by(rewrite <-Zero;apply eq_sym,n2w_w2n).
subst nl;cbn in Guard;discriminate. }
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall (z u:state 64 F) q,let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\(memory u(q+n2w 64)%w=panSem.Word np /\memory u(q+n2w 72)%w=panSem.Word nl) /\
(forall a,outside_allocation q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Trace:store_trace entry q (built_record q) (extension_writes arr p n np nl) (frame_init(strlit "rec"))).
{ apply(extension_trace entry q arr p n np nl flag);unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(store_trace_sound _ _ _ _ _ _ _ _ eq_refl Trace Run) as (Val & _ & Mem).
split;[exact Val|split].
- split;[rewrite Mem,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor]|rewrite Mem,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor]].
- intros a Away;rewrite Mem;apply written_outside;[repeat constructor|exact Fit|exact Away]. }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out (fun u q=>memory u(q+n2w 64)%w=panSem.Word np /\ memory u(q+n2w 72)%w=panSem.Word nl)
C Ptr Ord Ready E) as (q & u & Val & Mem & Cell & _);exists q;rewrite Mem;tauto.
Qed.
End Qz338.

Module Qz339.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz95 Qz96 Qz4f Qz99.
Import Qz6a Qz69 Qz73 Qz9a Qz9b Qz42 Qz5c Qz1c Qz41.
Import asm.
Import lemmas.
Import Qz9e Qz4f Qz99.
Import Parameters.
Import Qz9f Qz9a.
Import Qza3 Qza1 Qza5 Qz4e Qz68 Qza8 Qz93.
Import Qza9 Qzaa Qza4 Qza6 Qz338.
Definition record_slice {F} (t:state 64 F) out :=
forall q,out=built_record q -> memory t(q+n2w 8)%w=Word(n2w 1) ->
exists nib len,memory t(q+n2w 64)%w=Word nib /\ memory t(q+n2w 72)%w=Word len /\ 0<w2n len.
Lemma branch_record_frame {F} (s t:state 64 F) hp fp sp br arr p n out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n br+176<=w2n hp -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros C Ptr O Room B A P Narg E.
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec2") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ memory u (q+n2w 8)%w=Word(n2w 2) /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (Args:has_word entry (strlit "rec2") q /\ has_word entry (strlit "br") br /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as (Q & Br & Arr & Src & Len).
destruct (initialized_branch_record entry u q br arr p n out Q Br Arr Src Len Fit Run) as (Val & _ & Fields & High).
split;[exact Val|split;[exact (proj1(proj2 Fields))|exact High]]. }
destruct (scratch_record_footprint (strlit "rec2") s t hp fp sp out (fun u q=>memory u (q+n2w 8)%w=Word(n2w 2)) C Ptr O Ready E) as (q & u & Val & Mem & Node & High).
split;[exact High|intros r R Kind];rewrite Val in R;injection R as <-;rewrite Mem,Node in Kind;discriminate.
Qed.

Theorem branch_node_frame {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert (D:FLOOKUP guest_table (strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set (input:=st) in * end.
assert (Al:alignment.aligned 3 hp) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 O)))))).
pose proof (branch_fresh input z hp _ (proj1 M) (proj1 Ptr) (proj1 (proj2 O)) Al Run) as Fresh.
destruct (fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh) as (Pt & Ot).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & Low & Order & _);lia).
destruct Fresh as (-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Fields:has_word entry (strlit "br") hp /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as (B & Arr & Src & Len).
assert (C:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
destruct(branch_record_frame entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame) as (High & Slice).
split;[|exact Slice];intros a Above;change(memory u a=memory s a);rewrite High by exact Above;apply Other;right;clear -Above Room Limit Floor;lia.
Qed.

Lemma extension_record_frame {F} (s t:state 64 F) hp fp sp arr p n np nl flag out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) -> unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros C Ptr O A P Narg Cn E.
destruct(extension_record_slice s t hp fp sp arr p n np nl flag out C Ptr O A P Narg Cn E) as (r & V & Nib & Len & Pos).
split;[|intros x X Kind;rewrite V in X;injection X as <-;exists np,nl;auto].
apply after_mpt_guard in E;[|exact C].
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ True /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (R:record_ready entry u q out ExtensionFrame).
{ apply (initialized_extension_record entry u q arr p n np nl flag out);try assumption;
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as (Val & _ & _ & High);auto. }
destruct (scratch_record_footprint _ s t hp fp sp out (fun _ _=>True) C Ptr O Ready E) as (q & u & Val & Mem & _ & High).
exact High.
Qed.


Theorem pair_node_frame {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros M Ptr O A P Narg E.
destruct (decode_pair_prefix s t hp fp sp arr p n out M Ptr O A P Narg E)
as (u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Src & Size & Cn & G & Mem & Finish).
assert(After:unchanged_above u final (w2n sp) -> record_slice final out ->
unchanged_above s t (w2n sp) /\ record_slice t out).
{ intros H Slice;split;[intros a Lo;rewrite Mem,H,High by exact Lo;reflexivity|unfold record_slice in *;rewrite Mem;exact Slice]. }
destruct (pair_arms u final out Finish) as [Leaf|Ext].
- destruct (decode_leaf_node u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf) as (Val & Room & Pt & Ot & Kept).
apply After;[exact Kept|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(extension_record_frame u final next fp sp arr p n path len (ValWord flag) out (proj1 Mu) Pu Ou Au Src Size Cn Ext) as [H S];auto.
Qed.


Theorem list_node_frame {F} (s t:state 64 F) hp fp sp p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros M Ptr O P Narg E.
destruct (decode_list_dispatch s t hp fp sp out M Ptr O E) as (count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert (Pe:has_word entry (strlit "p") p) by (unfold has_word;rewrite Local by discriminate;exact P).
assert (Ne:has_word entry (strlit "n") n) by (unfold has_word;rewrite Local by discriminate;exact Narg).
destruct Paths as [(-> & Pair)|(-> & Branch)];destruct Frame as (_ & Alloc & Ord & _ & High).
- destruct(pair_node_frame entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair) as [Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold record_slice in *;rewrite Mem;exact Slice].
- destruct(branch_node_frame entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch) as [Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold record_slice in *;rewrite Mem;exact Slice].
Qed.
End Qz339.

Module Qz33a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qz339 Qzab.
Theorem decode_step_slice {F} (s t:state 64 F) hp fp sp p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn__decode_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it0 & u & It & R1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ R1) as (e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_caught_rlp _ _ _ _ entry v _ (proj1 M) R2) as (args & block & ls & rt & val & z & Args & L & Run & Tail).
assert (Fr:framed s (set_locals ls (dec_clock entry)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (full_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set (body_entry:=st) in * end.
destruct (before_list _ _ body_entry v out (proj1 Mz) Tail) as [(Val & ->)|List].
- split;[exact High|intros q Eq;rewrite Val in Eq;discriminate].
- assert (Src:has_word body_entry (strlit "p") p /\ has_word body_entry (strlit "n") n).
{ unfold body_entry,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(list_node_frame body_entry v hp fp sp p n out Mz Pz Oz (proj1 Src) (proj2 Src) List) as (Kept & Slice).
split;[intros a Lo;change(memory v a=memory s a);rewrite Kept by exact Lo;apply High,Lo|exact Slice].
Qed.

Corollary decode_call_slice {F} args pc ls rt (s t:state 64 F) hp fp sp out :
lookup_code guest_table (strlit "_decode_step") args=Some(pc,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
assert (D:FLOOKUP guest_table (strlit "_decode_step")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_step,Comb [One;One]))) by (vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? db ? rest DB R1];subst;clear R.
inversion R1 as [|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as [|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as [[p]| | ],n as [[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply (decode_step_slice _ _ hp fp sp p n out) in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- has_word _ ?key ?w => change (FLOOKUP (FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord w)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz33a.

Module Qz33b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qz66 Qza7.
Definition saved_slice (mem:word64->word_lab 64) (rec nib len:word64) :=
mem(rec+n2w 64)%w=Word nib /\ mem(rec+n2w 72)%w=Word len.
End Qz33b.

Module Qz33c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz8c Qz5c Qzae Qz8b Qz97 Qzaf.
Lemma occupancy_frame {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
unchanged_above s t (w2n root+88).
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
intros a Above;apply Other;intros ->;destruct Chain as (_ & _ & High & _);rewrite frame_slot_offset in Above by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;intros a Above;reflexivity.
Qed.

Lemma advance_cursor_frame {F} (s t:state 64 F) root lo hi slot fs :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
intros a Above;change (memory v a=memory s a);apply Other;intros ->;destruct Chain as (_ & _ & High & _);rewrite frame_slot_offset in Above by lia;lia.
Qed.

Lemma last_cursor_frame {F} (s t:state 64 F) hp fp sp hi br root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(advance_branch,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].

pose proof Chain as Live;destruct Chain as (_ & Low & Hi & Fields & prev & Link & Ch).
destruct (last_slot_footprint start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test) as (_ & High).
intros a Above;apply High;lia.
Qed.
End Qz33c.

Module Qz33d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz63 Qz74 Qz70 Qz75 Qz8e Qz4d Qz67 Qz1.
Open Scope N_scope.
Import Qz8f Qz55 Qz56 Qz62.
Local Opaque guest_table evaluate.

Import Qz90 Qz6b Qz47 Qz94 Qz8b Qz60 Qz65 Qz4a Qz3e Qz40 Qz48.

Import Qz1c Qz51 Qz50 Qz93 Qz95 Qz64 Qz68.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4f Qz92 Qz98.
Import Qza8 Qz99 Qz91.

Import Qzad.
Import Qz8c Qz5c Qzae Qz8b Qz97 Qzaf.
Import Qzb0.
Import Qz33c Qz33b.
Lemma branch_updates_frame {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_frame u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as Middle.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
assert(End:unchanged_above v t (w2n root+88)).
{ destruct(N.ltb_spec slot 15) as [Small|Last].
- exact(advance_cursor_frame v t root (w2n sp) hi slot fs Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor).
- assert(slot=15) by lia;subst slot;apply(last_cursor_frame v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+ eapply mapped_preserved;[exact Occ|eapply mapped_preserved;[exact Child|exact M]].
+ unfold arena_pointers;rewrite Gv,G;exact P. }
intros a Above;rewrite End,Middle by exact Above;apply High;destruct Chain as (_ & Low & _);lia.
Qed.
Lemma resume_branch_frame {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w slot)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w slot) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).

exact(branch_updates_frame entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem branch_iteration_frame {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof (resume_branch_frame z u hp fp sp hi br root rv slot fs (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run) as Resume.
intros a At;change(memory u a=memory s a);rewrite Resume by exact At;apply Above;destruct Chain as (_ & Low & _);lia.
Qed.
End Qz33d.

Module Qz33e.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qza7 Qz8a Qz42 Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Lemma install_write_address {F} (s t:state 64 F) tag q top :
FLOOKUP(locals s)(strlit "d")=Some(panSem.RStruct[tag;ValWord q]) ->
has_word s top_key top ->
evaluate(install_witness,s)=(None,t) -> memory t q=Word top /\ forall a,a<>q -> memory t a=memory s a.
Proof.
intros D Top E.
destruct(seq_done _ _ _ _ E) as (u & Link & Tail).
assert(Addr:eval s (Op Add [pushed_pointer;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D;change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(stored_word s u _ (Var Local top_key) q top Addr Top Link) as (_ & Stored & Other).
destruct(seq_done _ _ _ _ Tail) as (v & AssignTop & Rest).
destruct(seq_done _ _ _ _ Rest) as (z & Choose & Mode).
destruct(assignment_state _ _ _ _ AssignTop) as (p & _ & ->).
destruct(assignment_state _ _ _ _ Mode) as (m & _ & ->).
assert(Keep:memory z=memory u).
{ rewrite evaluate_eqn in Choose;cbn [evaluate_body] in Choose.
destruct(eval _ _) as [[[w]| | ]|] in Choose;try discriminate Choose.
destruct(negb _) in Choose;destruct(assignment_state _ _ _ _ Choose) as (v & _ & ->);reflexivity. }
cbn [set_var set_locals memory];rewrite Keep;split;[exact Stored|exact Other].
Qed.

Theorem decode_iteration_slice {F} (s t:state 64 F) hp fp sp root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 1) ->
witness_chain (memory s) (w2n sp) scratchEnd root fs -> branch_owners (memory s) root fs (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) ->
unchanged_above s t (w2n sp) /\
((has_word t empty_mode (n2w 0) /\ has_word t top_key root) \/ exists q,has_word t top_key q /\ has_word t empty_mode (n2w 2) /\ memory t q=Word root /\ w2n q+88<=w2n sp /\
(memory t(q+n2w 8)%w=Word(n2w 1) -> exists nib len,saved_slice (memory t) q nib len /\ 0<w2n len)).
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite (enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
destruct(decode_call_slice _ _ _ _ (dec_clock s) z hp fp sp val L M Ptr O Run) as [High Slice].
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Child:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] ->
unchanged_above s (leave_local s u (strlit "d")) (w2n sp) /\ (has_word (leave_local s u (strlit "d")) empty_mode (n2w 0) /\ has_word (leave_local s u (strlit "d")) top_key root)).
{ intros child V;rewrite V in D;rewrite(child_decode_tail entry u child D Tail).
split;[exact High|split];apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|discriminate|unfold has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top]. }
destruct Post as [(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]].
- destruct(Child (n2w 0) V);auto.
- destruct(Child child V);auto.
- rewrite V in D;pose proof(record_decode_tail entry u q D Tail) as Install.
pose proof(install_write_address entry u (ValWord(n2w 1)) q root D T Install) as [Stored Keep].
assert(Lim:w2n sp<=scratchEnd) by (destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install)
as (_ & Top' & Mode' & _).
split.
+ intros a Lo;change(memory u a=memory s a);rewrite Keep by(intro Eq;subst;lia);apply High,Lo.
+ right;exists q;split;[apply leave_word;[discriminate|exact Top']|split;[apply leave_word;[discriminate|exact Mode']|]].
split;[exact Stored|split;[exact Room|]].
assert(Away:forall i,0<i<88 -> (q+n2w i)%w<>q).
{ intros i B Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt sp);lia);lia. }
intros K;change(memory u(q+n2w 8)%w=Word(n2w 1)) in K;rewrite Keep in K by(apply Away;lia).
destruct(Slice q V K) as (nib & len & Nib & Len & Pos).
exists nib,len;split;[|exact Pos];change(saved_slice (memory u) q nib len);unfold saved_slice;rewrite !Keep by(apply Away;lia);auto.
Qed.
End Qz33e.

Module Qz33f.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c Qza8.
Import Qzab Qz66 Qz65 Qz60 Qz40 Qz1c Qz64 Qza7 Qz8a Qz42 Qz68.
Import Qz339 Qz33a Qzac Qz33b.
Import Qz33d Qzb2 Qz33e.
Definition positive_slice (mem:word64->word_lab 64) root :=
mem(root+n2w 8)%w=Word(n2w 1) -> exists nib len,saved_slice mem root nib len /\ 0<w2n len.
Inductive sliced_stack (mem:word64->word_lab 64) : word64 -> Prop :=
| sliced_empty : sliced_stack mem (n2w 0)
| sliced_push root prev : root<>n2w 0 -> mem root=Word prev -> positive_slice mem root ->
sliced_stack mem prev -> sliced_stack mem root.
End Qz33f.
