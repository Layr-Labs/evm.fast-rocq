From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0024 ProofBatch0004 ProofBatch0015 ProofBatch0025 ProofBatch0019 ProofBatch0009 ProofBatch0006 ProofBatch0018 ProofBatch0022 ProofBatch0005 ProofBatch0023 ProofBatch0001 ProofBatch0003 ProofBatch0011 ProofBatch0016 ProofBatch0007 ProofBatch0008 ProofBatch0012 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module QiQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QcJx Qih QY.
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
destruct(Qfn.addition_inputs s _ _ _ A) as (p & delta & P & D & Sum).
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
End QiQ.

Module Q0s.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi QaB QY.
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
QJ.entry_call s f args b ls sh ->checked unseen b=true.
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
Let root:=QG.entry_call.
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
reached QG.entry_call start(release_call(strlit "scratch_release")(scratch_operand continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists rec capture sh q,reached QG.entry_call start(Dec second_key sh(rec_field 56)q)capture /\
clock s<=clock capture /\has_word capture(strlit "rec")rec /\gas_cell capture rec 48=panSem.Word scratch /\gas_cell capture rec 56=panSem.Word frame.
Proof.
intros C Site (M & Fm);destruct(reached_phase start _ s C Site) as (phase & Q & Ob);destruct phase;try discriminate Q.
destruct Ob as (rec & a & b & u & sh & q & At & K & X & Y & Time & Ma & Fb);unfold has_word in M,Fm,Ma,Fb.
change(FLOOKUP(locals s)first_key=Some(ValWord scratch)) in M;change(FLOOKUP(locals s)second_key=Some(ValWord frame)) in Fm.
rewrite M in Ma;injection Ma as <-;rewrite Fm in Fb;injection Fb as <-;exists rec,u,sh,q;auto 7.
Qed.
End Q0s.

Module Qc1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ QEi QaB QY.
Import Q0s Qbn Qao.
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
QJ.entry_call s f args b ls sh ->checked_at(initial_phase f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_table_member (functions guestAst) f ps q rt D finish_only_source).
Qed.
Local Opaque guest_table.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|finish_entry=>reached root start finish_body s
|record_bound=>exists entry rec,reached root start finish_body entry /\memory s=memory entry /\clock s=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\has_word s(strlit "rec")rec end.
Lemma callee_observation (s:state 64 F) f args b ls sh:code s=guest_table ->QJ.entry_call s f args b ls sh ->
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
code start=guest_table ->reached QG.entry_call start (Dec second_key sh(rec_field 56)q)capture ->
has_word capture(strlit "rec")rec ->exists entry,reached QG.entry_call start finish_body entry /\
clock capture=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\memory capture=memory entry.
Proof.
intros C At K;destruct(reached_phase start _ _ C At) as (mode & Q & Obs);cbn [checked_at] in Q;apply andb_true_iff in Q as (OK & _).
destruct mode;try discriminate OK;destruct Obs as (entry & r & R & Mem & Time & Cur & W).
unfold has_word in W,K;rewrite K in W;injection W as <-;exists entry;auto.
Qed.
Theorem finish_entry_timed_pair {F} (start s:state 64 F) scratch frame:code start=guest_table ->
reached QG.entry_call start(release_call(strlit "scratch_release")(scratch_operand continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists entry rec,reached QG.entry_call start finish_body entry /\clock s<=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell entry rec 48=panSem.Word scratch /\gas_cell entry rec 56=panSem.Word frame.
Proof.
intros C Site Values;destruct(continuation_pair_timed_snapshot _ _ _ _ C Site Values) as (rec & cap & sh & q & At & Before & K & X & Y).
destruct(finish_entry_at_read _ _ _ _ _ C At K) as (entry & R & Time & Cur & Mem).
exists entry,rec;split;[exact R|split;[lia|split;[exact Cur|unfold gas_cell in *;rewrite <-Mem;auto]]].
Qed.
End Qc1.

Module QeW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ QEi QaB QY.
Import Q0s Qbn Qao.
Import Qc1 Qaj.
Import Qay.
Definition finish_header(p:prog 64):=match p with Dec k sh e _=>rec_decl k sh e|_=>false end.
Definition outside_finish f:=negb(bool_decide(f=strlit "finish_child")).
Definition outside_driver:=excludes_site finish_header outside_finish.
Definition driver_body:=function_body guestFn_run_frames.








Local Opaque guestAst.
End QeW.

Module Qck.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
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
End Qck.

Module QgN.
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
Import Qco QeP QbG Qaj QY QN QT.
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

Import QaA QZ Qbu Qb7 QaL QaS Qag.
End QgN.

Module QgG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qbn Qaf QU.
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
End QgG.

Module QaV.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qay Qan.

Import QbX.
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
End QaV.

Module Qg7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import string.
Import mlstring.
Import QOo QrA QbTW QN QT Qjt.
Import Ast.

Import QRr QaB QaM.
Import QZ0 QcJg.
Import QfG Qcs QbgS QZ.
Lemma ordinary_while {F} g b:(forall (s t:state 64 F) r,evaluate(b,s)=(r,t) ->ordinary_exit r) ->
forall (s t:state 64 F) r,evaluate(While g b,s)=(r,t) ->ordinary_exit r.
Proof.
intros Body s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try solve[injection E as <- _;exact Logic.I].
destruct(negb _) in E;[|injection E as <- _;exact Logic.I];destruct(clock s=?0) eqn:Clock;[injection E as <- _;exact Logic.I|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(b,dec_clock s)) as [[o|] u] eqn:Step.
- pose proof(Body _ _ _ Step) as Flow;destruct o;try contradiction;injection E as <- _;exact Logic.I.
- pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [dec_clock set_clock clock] in Used;exact(IH(clock u) ltac:(lia) u eq_refl t r E).
Qed.
Fixpoint ordinary_or_raise (p:prog 64) : bool :=
match p with While _ q | Dec _ _ _ q | DecCall _ _ _ _ q=>ordinary_or_raise q
| Seq x y | If _ x y=>ordinary_or_raise x && ordinary_or_raise y
| panLang.Call (Some(_,None)) _ _|panLang.Skip|Raise _ _=>true
| _=>ordinary_code p end.
Lemma ordinary_or_raise_sound {F} p : ordinary_or_raise p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> ordinary_exit r.
Proof.
induction p;cbn [ordinary_or_raise];intros H st t r E;try solve [exact (ordinary_code_sound _ H _ _ _ E)|discriminate H].
all: try solve [eapply (ordinary_while _ _ (IHp H));exact E].
all: rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- _;exact I.
- destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- _;exact I].
destruct (evaluate(p,_)) as [o u] eqn:R;injection E as <- _;exact (IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as [A B];destruct (evaluate(p1,st)) as [[o|] u] eqn:L;[injection E as <- <-;exact (IHp1 A _ _ _ L)|exact (IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as [A B];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- _;exact I].
destruct (negb _);[exact (IHp1 A _ _ _ E)|exact (IHp2 B _ _ _ E)].
- destruct o as [[dst [[tag [key h]]|]]|];try discriminate H.
destruct (extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|injection E as <- _;exact I].
destruct (clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] u];[destruct res|];try solve [injection E as <- _;exact I].
destruct (negb _);[injection E as <- _;exact I|];destruct dst as [[kind key]|];[destruct (is_valid_value _ _ _ _)|];injection E as <- _;exact I.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|injection E as <- _;exact I].
destruct (clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] u];[destruct res|];try solve [injection E as <- _;exact I].
destruct (_ && _)%bool;[|injection E as <- _;exact I];destruct (evaluate(p,_)) as [o z] eqn:B;injection E as <- _;exact (IHp H _ _ _ B).
- destruct(FLOOKUP _ _),(eval st e);try solve [injection E as <- _;exact Logic.I];destruct(_ && _)%bool;injection E as <- _;exact Logic.I.
Qed.
Definition list_count_expr:exp 64:=RField 1 (Var Local(strlit "lst")).
Definition list_guard:=Cmp Lower (Var Local(strlit "i")) list_count_expr.


Local Opaque evaluate.
Definition descriptor_table_rank {F} name key (s:state 64 F):=1+match eval s (table_address name key) with
|Some(Val(Word w))=>arena_rank w 16|_=>0 end.
Lemma completed_descriptor_table {F} name key b (s t:state 64 F) i count:
framed name b=true ->nested_stride key b=Some 1 ->ordinary_or_raise b=true ->
@inside_table F name key b ->mapped s ->has_word s key i ->
eval s (RField 1 (Var Local name))=Some(ValWord count) ->evaluate(While (Cmp asm.Lower (Var Local key)(RField 1(Var Local name))) b,s)=(None,t) ->
w2n count<=w2n i+(descriptor_table_rank name key s).
Proof.
intros Frame Inc Fall Inside;remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s t i -> M I Count E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert(G:eval s (Cmp asm.Lower (Var Local key)(RField 1(Var Local name)))=Some(ValWord(if w2n i <? w2n count then n2w 1 else n2w 0))).
{ cbn [eval];rewrite I;fold(eval s (RField 1 (Var Local name)));rewrite Count;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite G in E;destruct(N.ltb_spec (w2n i)(w2n count)) as [Lt|Done];[|lia].
destruct(clock s=?0) eqn:Zero;[discriminate E|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,dec_clock s)) as [o u] eqn:Step.
pose proof(ordinary_or_raise_sound _ Fall _ _ _ Step) as Ordinary.
destruct o as [res|];[destruct res;try contradiction;discriminate E|].
destruct(Inside (dec_clock s) u M Step) as (w & Addr & Room).
destruct(table_address_parts (dec_clock s) _ _ _ _ I Addr) as (p & Base & ->).
pose proof(nested_stride_sound _ _ _ Inc (dec_clock s) i I) as Next;rewrite Step in Next.
pose proof(table_base_preserved _ _ _ _ _ Frame Step Logic.I) as Same.
assert(Cu:eval u (RField 1 (Var Local name))=Some(ValWord count)) by
(cbn [eval] in Count |- *;rewrite(framed_sound _ _ Frame _ _ _ Step Logic.I);exact Count).
pose proof(evaluate_clock _ _ _ _ Step) as Used;cbn [clock dec_clock set_clock] in Used.
pose proof(IH (clock u) ltac:(lia) u t (i+n2w 1)%w eq_refl (mapped_preserved _ _ _ _ Step M) Next Cu E) as Rest.
assert(Delta:(descriptor_table_rank name key u)<(descriptor_table_rank name key s)).
{ unfold descriptor_table_rank;rewrite(table_address_at u _ _ _ _ ltac:(rewrite Same;exact Base) Next),indexed_addr_advance.
unfold dec_clock in Addr;rewrite eval_set_clock in Addr;rewrite Addr;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact Room]. }
rewrite frame_slot_offset in Rest by (pose proof(w2n_lt count);lia);lia.
Qed.



Import QaL Qao Qa5 QJ Qaa Qbs QaT Qda QaA Qgb Qau.




Definition decoder_return:prog 64:=panLang.Return(panLang.RStruct[Var Local(strlit "recs");list_count_expr]).
End Qg7.

Module QnC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qg7 Qlx.
Definition result_offset (key:mlstring) (e:exp 64):option(word 64):=match e with
|Op Add [Var Local name;Const w]=>if bool_decide(name=key) then Some w else None | _=>None end.
Definition single_word (e:exp 64):=match e with Const _|Op _ _|panLang.Shift _ _ _|panLang.Load One _=>true|_=>false end.
Definition typed_word (keys:list mlstring)(e:exp 64):=match e with Var Local k=>existsb(fun n=>bool_decide(n=k))keys|_=>single_word e end.
Definition word_locals {F} keys (s:state 64 F):=forall k,List.In k keys ->exists w,has_word s k w.
Fixpoint local_slot_check key offsets (keys:list mlstring) (p:prog 64):bool:=match p with
|panLang.Skip|panLang.Return _=>true
|Dec k _ e q=>bool_decide(k<>key)&&typed_word keys e&&local_slot_check key offsets (k::keys) q
|Assign Local k e=>bool_decide(k<>key)&&typed_word keys e
|Store a v=>match result_offset key a with Some w=>existsb(fun i=>bool_decide(w=n2w i))offsets && typed_word keys v |None=>false end
|While _ b=>ordinary_or_raise b && local_slot_check key offsets keys b
|If _ a b|Seq a b=>local_slot_check key offsets keys a && local_slot_check key offsets keys b
|_=>false end.
Definition writes_local_slots key offsets:=local_slot_check key offsets [].
Lemma single_word_value {F} (s:state 64 F) e v:single_word e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn [single_word];try discriminate.
- intros _ [= <-];eauto.
- destruct s0;try discriminate;intros _ V;exact(scalar_load_word s _ _ V).
- intros _ V;eapply op_returns_word;exact V.
- intros _ V;exact(scalar_rhs_value (panLang.Shift s0 e1 e2) s v eq_refl V).
Qed.
Lemma typed_word_value {F} keys (s:state 64 F) e v:word_locals keys s ->typed_word keys e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;destruct e;try (apply single_word_value);destruct v0;[|apply single_word_value].
cbn [typed_word];intros H V;apply existsb_exists in H as (k & I & Eq);apply bool_decide_spec in Eq;subst.
destruct(Env _ I) as (w & P);change(FLOOKUP(locals s)m=Some v) in V;unfold has_word in P;exists w;congruence.
Qed.
Lemma word_locals_bind {F} keys (s:state 64 F) k w:word_locals keys s ->word_locals(k::keys)(set_var k (ValWord w)s).
Proof.
intros Env x [<-|I];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;eauto.
Qed.
Lemma word_locals_leave {F} keys (s t:state 64 F) k:word_locals keys s ->word_locals(k::keys)t ->word_locals keys (leave_local s t k).
Proof.
intros Before After x I;destruct(decide(k=x)) as [->|D].
- destruct(Before x I) as (w & W);exists w;unfold has_word,leave_local;cbn [set_locals locals];unfold res_var;rewrite W,FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(After x (or_intror I)) as (w & W);exists w;eapply leave_word;eassumption.
Qed.
Lemma result_offset_value {F} (s:state 64 F) key ptr a w:
result_offset key a=Some w ->has_word s key ptr ->eval s a=Some(ValWord(ptr+w)%w).
Proof.
intros A P;unfold result_offset in A.
repeat first [discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>
destruct(bool_decide Q) eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A] end|
match type of A with context[match ?x with _=>_ end]=>destruct x end].
injection A as ->;exact(increment_eval s key ptr w P).
Qed.
Definition finishes {a} (r:option(result a)):=r=None \/exists v,r=Some(panSem.Return v).
Lemma local_slot_check_sound {F} key offsets p:forall keys,
local_slot_check key offsets keys p=true ->forall (s t:state 64 F) r ptr addr,
has_word s key ptr ->word_locals keys s ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->
finishes r ->evaluate(p,s)=(r,t) ->(r=None ->has_word t key ptr /\word_locals keys t) /\ memory t addr=memory s addr.
Proof.
induction p;cbn [local_slot_check];intros keys Check;try discriminate Check;intros s0 t r ptr addr P Env Sep OK Run.
- rewrite evaluate_eqn in Run;injection Run as <- <-;auto.
- apply Bool.andb_true_iff in Check as (Both & Q);apply Bool.andb_true_iff in Both as (Key & Sc);apply bool_decide_spec in Key.
destruct OK as [->|(value & ->)].
+ destruct(normal_decl _ _ _ _ _ _ Run) as (val & u & V & E & ->).
destruct(typed_word_value _ _ _ _ Env Sc V) as (w & ->).
assert(K:has_word(set_var m (ValWord w) s0)key ptr) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(IHp _ Q _ _ _ _ _ K (word_locals_bind _ _ _ _ Env) Sep (or_introl eq_refl) E) as (B & Mem);destruct(B eq_refl) as (Ptr & En).
split;[intro;split;[apply leave_word;assumption|apply word_locals_leave;assumption]|exact Mem].
+ destruct(returned_decl _ _ _ _ _ _ _ Run) as (val & u & V & E & ->).
destruct(typed_word_value _ _ _ _ Env Sc V) as (w & ->).
assert(K:has_word(set_var m (ValWord w) s0)key ptr) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(IHp _ Q _ _ _ _ _ K (word_locals_bind _ _ _ _ Env) Sep (or_intror(ex_intro _ _ eq_refl)) E) as (_ & Mem);split;[discriminate|exact Mem].
- destruct v;try discriminate Check;apply Bool.andb_true_iff in Check as (Key & Sc);apply bool_decide_spec in Key.
destruct OK as [->|(value & ->)];[|pose proof(ordinary_code_sound (Assign Local m e) eq_refl _ _ _ Run);contradiction].
destruct(assignment_state _ _ _ _ Run) as (val & V & ->);destruct(typed_word_value _ _ _ _ Env Sc V) as (w & ->).
split;[intro;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P|intros x I;apply(word_locals_bind _ _ m w Env x (or_intror I))]|reflexivity].
- destruct(result_offset key e) as [w|] eqn:D;try discriminate Check;apply Bool.andb_true_iff in Check as (I & Scalar).
apply existsb_exists in I as (i & In & Q);apply bool_decide_spec in Q;subst w.
destruct OK as [->|(value & ->)];[|pose proof(ordinary_code_sound (Store e e0) eq_refl _ _ _ Run);contradiction].
destruct(stored_value _ _ _ _ Run) as (val & V);destruct(typed_word_value _ _ _ _ Env Scalar V) as (value & ->).
destruct(stored_word _ _ _ _ _ _ (result_offset_value _ _ _ _ _ D P) V Run) as (_ & _ & Keep).
split;[intro;unfold word_locals,has_word in *;rewrite(proj1(store_keeps_bindings _ _ _ _ Run));auto|apply Keep,Sep,In].
- apply Bool.andb_true_iff in Check as (A & B);rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s0)) as [[value|] u] eqn:L.
+ injection Run as <- <-;exact(IHp1 _ A _ _ _ _ _ P Env Sep OK L).
+ destruct(IHp1 _ A _ _ _ _ _ P Env Sep (or_introl eq_refl) L) as (U & Mem);destruct(U eq_refl) as (Up & Ue).
destruct(IHp2 _ B _ _ _ _ _ Up Ue Sep OK Run) as (Ptr & Cell);split;[exact Ptr|congruence].
- apply Bool.andb_true_iff in Check as (A & B);rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s0 e) as [[[w]| |]|];try solve[injection Run as <- <-;auto].
destruct(negb _);[exact(IHp1 _ A _ _ _ _ _ P Env Sep OK Run)|exact(IHp2 _ B _ _ _ _ _ P Env Sep OK Run)].
- apply Bool.andb_true_iff in Check as (Flow & Ch).
remember(clock s0) as ticks eqn:Rank;revert s0 t P Env Run Rank.
induction ticks as [ticks IH] using (well_founded_induction N.lt_wf_0).
intros s0 t P Env Run ->;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s0 e) as [[[w]| |]|];try solve[injection Run as <- <-;split;[discriminate|reflexivity]].
destruct(negb _) in Run;[|injection Run as <- <-;auto].
destruct(clock s0=?0) eqn:Cl;[injection Run as <- <-;split;[discriminate|reflexivity]|apply N.eqb_neq in Cl].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s0)) as [[res|] u] eqn:Body.
+ pose proof(ordinary_or_raise_sound p Flow _ _ _ Body) as Exit.
destruct res;try contradiction;injection Run as <- <-;destruct OK as [Bad|[rv Bad]];discriminate Bad.
+ destruct(IHp keys Ch (dec_clock s0) u None ptr addr P Env Sep (or_introl eq_refl) Body) as (B & Mem).
destruct(B eq_refl) as (Pu & En);pose proof(evaluate_clock _ _ _ _ Body) as Used;cbn [clock set_clock dec_clock] in Used.
destruct(IH (clock u) ltac:(lia) u t Pu En Run eq_refl) as (K & M);split;[exact K|exact(eq_trans M Mem)].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s0 e);[destruct(_<=?_)|];injection Run as <- <-;split;auto;discriminate.
Qed.
Lemma local_slots_sound {F} key offsets p:
writes_local_slots key offsets p=true ->forall (s t:state 64 F) r ptr addr,
has_word s key ptr ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->
finishes r ->evaluate(p,s)=(r,t) ->(r=None ->has_word t key ptr) /\ memory t addr=memory s addr.
Proof.
intros Q s t r ptr addr P Sep OK Run.
destruct(local_slot_check_sound key offsets p [] Q s t r ptr addr P ltac:(intros x []) Sep OK Run) as (B & Mem).
split;[intro E;exact(proj1(B E))|exact Mem].
Qed.
End QnC.

Module Qkk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QnC Qag Qat Qau Qa5 Qcy.
Definition frame_results:=match function_body guestFn_process_message_call with
|Seq _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Seq _ q))))=>q|_=>panLang.Skip end.
Definition result_copies:list(N*N):=[(0,64);(32,160);(40,120);(48,128);(56,72);(64,184)].
Fixpoint skip_copies n (p:prog 64):=match n,p with S k,Seq _ q=>skip_copies k q|_,_=>p end.
Definition after_copies:=skip_copies 6 frame_results.
Definition result_suffix:=match after_copies with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition result_load i:=panLang.Load One (increment(strlit "frame")(n2w i)).
Fixpoint copy_fields (rows:list(N*N))(q:prog 64):=match rows with
|[]=>q |(dst,src)::tl=>Seq(Store(increment(strlit "out")(n2w dst))(result_load src))(copy_fields tl q) end.
Example result_shape:frame_results=copy_fields result_copies after_copies /\
after_copies=DecCall(strlit "fsg") One (strlit "frame_state_gas_used")[Var Local(strlit "frame")] result_suffix /\
writes_local_slots(strlit "out")[72;16;24;8;80;88]result_suffix=true.
Proof. vm_compute;auto. Qed.

Lemma known_result_load {F} (s:state 64 F) frame i v w:
has_word s (strlit "frame") frame ->gas_cell s frame i=panSem.Word w ->
eval s (result_load i)=Some v ->v=ValWord w.
Proof.
intros P Cell;unfold result_load;cbn [eval];rewrite(increment_eval s _ _ _ P);
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold gas_cell in Cell;rewrite Cell;intros [= <-];reflexivity|discriminate].
Qed.




Import Qao QaL QJ Qac.
End Qkk.

Module QSu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QnC Qag Qat Qau Qa5 Qcy.
Import Qkk Qih.
Definition mark_output_tail:=copy_fields [(80,208);(88,224)] (panLang.Return(Var Local(strlit "out"))).


Lemma copy_snapshot_cell {F} (s t:state 64 F) di si tail out frame value ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->gas_cell s frame si=panSem.Word value ->
evaluate(copy_fields [(di,si)]tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\gas_cell u out di=panSem.Word value /\
forall addr,addr<>(out+n2w di)%w ->memory u addr=memory s addr.
Proof.
intros O Frame Cell R;destruct(return_after_store _ _ _ _ _ _ R) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & Read);pose proof(known_result_load s frame si v value Frame Cell Read) as ->.
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ out (n2w di) O) Read Store) as (_ & V & Keep).
exists u;exact(conj Tail(conj(proj1(store_keeps_bindings _ _ _ _ Store))(conj V Keep))).
Qed.
Theorem publish_output_marks {F} (s t:state 64 F) out frame scratch saved ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(mark_output_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out /\gas_cell t out 80=panSem.Word scratch /\
exists published,gas_cell t out 88=panSem.Word published /\safe_frame_mark scratch published.
Proof.
intros O Frame S Fm Align Safe Run.
destruct(copy_snapshot_cell s t 80 208 _ out frame scratch ret O Frame S Run) as (u & Tail & L & SS & Keep).
assert(U:has_word u(strlit "out")out) by(unfold has_word;rewrite L;exact O).
assert(B:has_word u(strlit "frame")frame) by(unfold has_word;rewrite L;exact Frame).
assert(V:exists word,gas_cell u frame 224=panSem.Word word /\safe_frame_mark scratch word).
{ destruct(decide((frame+n2w 224)%w=(out+n2w 80)%w)) as [E|D].
- exists scratch;split;[unfold gas_cell;rewrite E;exact SS|].
destruct Safe as (Lo & Hi & _);unfold safe_frame_mark;repeat split;try assumption;lia.
- exists saved;unfold gas_cell;rewrite Keep by exact D;auto. }
destruct V as (word & Cell & Valid).
destruct(copy_snapshot_cell u t 88 224 _ out frame word ret U B Cell Tail) as (last & End & Loc & Mem & Rest).
change(evaluate(panLang.Return(Var Local(strlit "out")),last)=(Some(panSem.Return ret),t)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Loc,U in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|split;[|exists word;exact(conj Mem Valid)]];change(memory last(out+n2w 80)%w=panSem.Word scratch).
rewrite Rest;[exact SS|intro Eq;pose proof(proj1(offset_equal out 80 88 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))Eq);discriminate].
Qed.
End QSu.

Module QSC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qag Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSu QnC QaM.
Definition before_output_marks:=match result_suffix with Seq a(Seq b _) =>Seq a b|_=>panLang.Skip end.
Example mark_prefix_checked:all_returns(fun _=>false)before_output_marks=true /\writes_local_slots(strlit "out")[72;16;24;8]before_output_marks=true /\
framed(strlit "frame")before_output_marks=true /\framed(strlit "out")before_output_marks=true.
Proof. vm_compute;auto. Qed.
Lemma output_mark_path {F} (s t:state 64 F) ret:evaluate(result_suffix,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(before_output_marks,s)=(None,u) /\ evaluate(mark_output_tail,u)=(Some(panSem.Return ret),t).
Proof.
destruct mark_prefix_checked as (Flow & _);unfold before_output_marks in Flow.
lazymatch eval hnf in result_suffix with Seq ?a(Seq ?b ?q)=>
change(all_returns(fun _=>false)(Seq a b)=true) in Flow;cbn [all_returns] in Flow;apply andb_true_iff in Flow as [Fa Fb];
intro E;change(evaluate(Seq a(Seq b mark_output_tail),s)=(Some(panSem.Return ret),t)) in E;
destruct(seq_return_after a _ s t ret (all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) a Fa) E) as (v & A & Last);
destruct(seq_return_after b _ v t ret (all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) b Fb) Last) as (u & B & Tail);
exists u;split;[change(evaluate(Seq a b,s)=(None,u));rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B|exact Tail] end.
Qed.
Lemma suffix_output_marks {F} (s t:state 64 F) out frame scratch saved ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(result_suffix,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out /\gas_cell t out 80=panSem.Word scratch /\
exists published,gas_cell t out 88=panSem.Word published /\safe_frame_mark scratch published.
Proof.
intros O Fm V M Sep Align Order Run;destruct(output_mark_path _ _ _ Run) as (u & Prefix & End).
destruct mark_prefix_checked as (_ & Foot & Frame & Out).
assert(Keep:forall i,List.In i[208;224] ->gas_cell u frame i=gas_cell s frame i).
{ intros i In;exact(proj2(local_slots_sound _ _ _ Foot s u None out _ O (fun j J=>Sep i j In J) (or_introl eq_refl) Prefix)). }
apply(publish_output_marks u t out frame scratch saved ret).
- unfold has_word;rewrite(framed_sound _ _ Out _ _ _ Prefix I);exact O.
- unfold has_word;rewrite(framed_sound _ _ Frame _ _ _ Prefix I);exact Fm.
- rewrite Keep by (left;reflexivity);exact V.
- rewrite Keep by (right;left;reflexivity);exact M.
- exact Align.
- exact Order.
- exact End.
Qed.
End QSC.

Module Qbh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QnC Qag Qat Qau Qa5 Qcy.
Import extra.
Import option.
Import Qfn Qkk QaS QaL Qem Qa5 QJ Qao QaF QaO QgT Qbu QG1 Qer Qaa QQ.
Definition message_wrapper:=function_body guestFn_process_message_call.
Definition route_mark (p:prog 64):=match p with Seq(If _ _ _) _=>true|_=>false end.
Definition route_site:=match prefix_target route_mark [] message_wrapper with Some q=>q|_=>panLang.Skip end.
Definition route_guard:=match route_site with Seq(If g _ _) _=>g|_=>Const(n2w 0) end.
Definition create_branch:=match route_site with Seq(If _ p _) _=>p|_=>panLang.Skip end.
Definition process_call:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_message")[Var Local(strlit "msg")].
Example wrapper_route:prefix_target route_mark [] message_wrapper=Some route_site /\
route_site=Seq(If route_guard create_branch process_call)frame_results.
Proof. split;reflexivity. Qed.

Lemma result_pointers {F} (s t:state 64 F) rv:evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
exists out frame,has_word s (strlit "out")out /\has_word s (strlit "frame")frame.
Proof.
intros Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & W & _).
rewrite evaluate_eqn in W;cbn [evaluate_body] in W.
lazymatch type of W with context[eval s ?a]=>change a with (increment(strlit "out")(n2w 0)) in W end.
destruct(eval s (increment(strlit "out")(n2w 0))) as [[[a]| |]|] eqn:A;try discriminate W.
change(eval s (Op Add [Var Local(strlit "out");Const(n2w 0)])=Some(ValWord a)) in A.
destruct(Qfn.addition_inputs _ _ _ _ A) as (out & _ & O & _).
lazymatch type of W with context[eval s ?e]=>change e with (result_load 64) in W end.
destruct(eval s (result_load 64)) eqn:V;[|discriminate W].
unfold result_load in V;cbn [eval] in V;destruct(eval s (increment(strlit "frame")(n2w 64))) as [[[f]| |]|] eqn:Fr;try discriminate V.
destruct(Qfn.addition_inputs _ _ _ _ Fr) as (frame & _ & Fm & _).
exists out,frame;auto.
Qed.






Import ProtectedGlobal QaW.
Lemma prefix_global_binding {F} key allow (Env:@global_env key F allow) mark target (u:state 64 F) p s:
caller_path mark target u p s ->code s=guest_table ->globals_check key allow (before_mark mark p)=true ->
FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intro Path;induction Path as [Hit|k sh e q s v Off V Shape Path IH|a b s mid Off Run Path IH|k sh f args q s pc ls rt v mid Off Call Run Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn [before_mark] in Check;rewrite Off in Check;exact(IH C Check).
- cbn [before_mark] in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as (A & B).
rewrite(IH (eq_trans(evaluate_code_invariant _ _ _ _ Run) C) B);exact(globals_check_sound key _ Env _ A s mid None C Run).
- cbn [before_mark] in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as (A & B).
destruct Call as (vs & _ & Look & _);rewrite C in Look.
assert(Cm:code mid=guest_table) by (rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
rewrite(IH Cm B);exact(Env f A vs pc ls rt Look (set_locals ls(dec_clock s)) mid _ C Run).
Qed.


Local Opaque frame_results.



Import Qbs QQf QdG QgF.
Definition wrapper_prefix:=before_mark route_mark message_wrapper.
Definition alloc_quote:=guest_quote statement_steps 3 (function_body guestFn_alloc).
Definition wrapper_callees name:=if bool_decide(name=strlit "alloc") then alloc_quote else None.
Definition prefix_cap:=match scan_site_quote wrapper_callees wrapper_prefix with Some k=>k|None=>0 end.
Example prefix_price:scan_site_quote wrapper_callees wrapper_prefix=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
End Qbh.

Module QuB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSu QnC QaM.
Import QSC Qao Qag Qcc.
Definition output_marks {F} (s:state 64 F) out scratch ret:=
ret=ValWord out /\gas_cell s out 80=panSem.Word scratch /\exists published,gas_cell s out 88=panSem.Word published /\safe_frame_mark scratch published.
Lemma after_result_mark_copies {F} (s t:state 64 F) out frame scratch saved ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(after_copies,s)=(Some(panSem.Return ret),t) ->output_marks t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe E;rewrite(proj1(proj2 result_shape)) in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & value & mid & u & _ & Look & Body & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look) as ->.
assert(M:memory mid=memory s).
{ pose proof(@read_only_sound F (fun _=>false) ltac:(intros f H;discriminate H) (function_body guestFn_frame_state_gas_used) eq_refl
(set_locals ls(dec_clock s)) mid _ C Body) as MG;exact(f_equal fst MG). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(U:has_word entry(strlit "out")out /\has_word entry(strlit "frame")frame)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;assumption).
assert(Cell:forall i,gas_cell entry frame i=gas_cell s frame i) by(intro i;unfold gas_cell;change(memory mid (frame+n2w i)%w=memory s (frame+n2w i)%w);rewrite M;reflexivity).
exact(suffix_output_marks entry u out frame scratch saved ret (proj1 U)(proj2 U) (eq_trans(Cell _)S)(eq_trans(Cell _)A) Sep Align Safe Tail).
Qed.
Lemma copies_leave_marks {F} rows q (s t:state 64 F) out ret:has_word s(strlit "out")out ->
evaluate(copy_fields rows q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(q,u)=(Some(panSem.Return ret),t) /\code u=code s /\locals u=locals s /\
forall a,(forall d i,List.In(d,i)rows ->a<>(out+n2w d)%w) ->memory u a=memory s a.
Proof.
revert s;induction rows as [|[d i] rows IH];intros s O Run.
- exists s;repeat split;auto.
- destruct(return_after_store _ _ _ _ _ _ Run) as (mid & W & T).
destruct(stored_value _ _ _ _ W) as (x & Read);destruct(scalar_load_word s _ x Read) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ out (n2w d) O) Read W) as (_ & _ & Keep).
pose proof(proj1(store_keeps_bindings _ _ _ _ W)) as L.
assert(Out:has_word mid(strlit "out")out) by(unfold has_word;rewrite L;exact O).
destruct(IH mid Out T) as (u & Q & C & Loc & Other).
exists u;split;[exact Q|split;[exact(eq_trans C(evaluate_code_invariant _ _ _ _ W))|split;[exact(eq_trans Loc L)|]]].
intros addr Away;rewrite Other;[apply Keep;exact(Away d i (or_introl eq_refl))|intros j n In;exact(Away j n(or_intror In))].
Qed.
Theorem completed_message_marks {F} (s t:state 64 F) out frame scratch saved ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(frame_results,s)=(Some(panSem.Return ret),t) ->output_marks t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe R;rewrite(proj1 result_shape) in R.
destruct(copies_leave_marks _ _ _ _ _ _ O R) as (u & Tail & Cu & Lu & Kept).
assert(Keep:forall i,List.In i[208;224] ->gas_cell u frame i=gas_cell s frame i).
{ intros i I;apply Kept;intros d a In;apply(Sep _ _ I).
cbn [result_copies List.In] in In;repeat destruct In as [E|In];try contradiction;injection E as <- <-;lia. }
apply(after_result_mark_copies u t out frame scratch saved ret (eq_trans Cu C));try (unfold has_word;rewrite Lu;assumption).
- rewrite Keep by (left;reflexivity);exact S.
- rewrite Keep by (right;left;reflexivity);exact A.
- intros i j I J;apply(Sep i j I);cbn [List.In] in J;lia.
- exact Align.
- exact Safe.
- exact Tail.
Qed.
End QuB.

Module QwI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSu QnC QaM.
Import QSC Qao Qag Qcc.
Import Qbh QbL QZ.
Definition collision_stores:=match create_branch with DecCall _ _ _ _ (Seq(If _ p _) _)=>p|_=>Skip end.
Fixpoint write_output (rows:list(N*exp 64)) :prog 64:=match rows with
|[]=>panLang.Return(Var Local(strlit "out"))
|(d,e)::rest=>Seq(Store(increment(strlit "out")(n2w d))e)(write_output rest) end.
Definition collision_rows:list(N*exp 64):=[
(32,Const(n2w 12));(56,panLang.Load One(increment(strlit "msg")(n2w 48)));
(64,panLang.Load One(increment(strlit "msg")(n2w 40)));(40,Var Global(strlit "evm_empty"))].
Example collision_writes:collision_stores=write_output collision_rows.
Proof. reflexivity. Qed.
Lemma output_scalar_writes {F} rows (s t:state 64 F) base ret:
has_word s(strlit "out")base ->empty_word s ->
(forall d e,List.In(d,e)rows ->scalar_field [] e) ->
evaluate(write_output rows,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base /\forall a,(forall d e,List.In(d,e)rows ->a<>(base+n2w d)%w) ->memory t a=memory s a.
Proof.
revert s;induction rows as [|[d e] rest IH];intros s Out Empty Fields Run.
- cbn [write_output] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Out in Run;destruct(_<=?_) in Run;[injection Run as <- <-;auto|discriminate].
- destruct(return_after_store _ _ _ _ _ _ Run) as (mid & W & Tail).
destruct(stored_value _ _ _ _ W) as (v & V).
destruct(scalar_field_value [] s e v ltac:(intros k H;contradiction) Empty (Fields d e(or_introl eq_refl)) V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w d) Out) V W) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ W) as (L & G).
destruct(IH mid ltac:(unfold has_word;rewrite L;exact Out) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(intros j x H;apply(Fields j x(or_intror H))) Tail) as (Ret & Keep).
split;[exact Ret|intros a Away;rewrite Keep;[apply Other;exact(Away d e(or_introl eq_refl))|intros j x H;exact(Away j x(or_intror H))]].
Qed.
Theorem collision_output_marks {F} (s t:state 64 F) base ret :
has_word s(strlit "out")base ->empty_word s ->w2n base+96<=dimword 64 ->
evaluate(collision_stores,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base /\forall i,List.In i[80;88] ->gas_cell t base i=gas_cell s base i.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e H;cbn [collision_rows List.In] in H;repeat destruct H as [E|H];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes _ _ _ _ _ Out Empty Flds Run) as (Ret & Keep).
split;[exact Ret|intros i I;apply Keep;intros d e D Eq].
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn [collision_rows List.In] in D;repeat destruct D as [E|D];try contradiction;injection E as <- <-;auto. }
apply(f_equal w2n) in Eq;cbn [List.In] in I;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End QwI.

Module Qc8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QnC Qag Qat Qau Qa5 Qcy.
Import extra.
Import option.
Import Qfn Qkk QaS QaL Qem Qa5 QJ Qao QaF QaO QgT Qbu QG1 Qer Qaa QQ.
Import QaM Qgb Qbh QaT Qat Qae Qaq Qax QZ.
Import Parameters.
Fixpoint returns_local (key:mlstring) (p:prog 64):bool:=match p with
|panLang.Return(Var Local k)=>bool_decide(k=key)
|Dec k _ _ b|DecCall k _ _ _ b=>bool_decide(k<>key)&&returns_local key b
|Seq p q=>framed key p &&returns_local key p &&returns_local key q
|If _ a b=>returns_local key a && returns_local key b
|_=>all_returns(fun _=>false)p end.
Lemma returns_local_sound {F} key p:returns_local key p=true ->forall (s t:state 64 F) ret out,
has_word s key out ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord out.
Proof.
induction p;cbn [returns_local];intro Q;intros st t ret out Ptr E;
try solve [exfalso;lazymatch type of E with evaluate(?p,_)=_=>exact(@all_returns_sound F (fun _=>false) (fun _=>False) ltac:(intros expr Impossible;discriminate Impossible) p Q st t ret E) end].
- apply Bool.andb_true_iff in Q as (D & B);apply bool_decide_spec in D.
destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & _ & Tail & _);eapply(IHp B);[|exact Tail].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Ptr.
- apply Bool.andb_true_iff in Q as (A & B);apply Bool.andb_true_iff in A as (K & A).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [[r|] u] eqn:Part;[injection E as -> ->;eapply(IHp1 A);eassumption|].
eapply(IHp2 B);[|exact E];unfold has_word;rewrite(framed_sound key p1 K st u None Part Logic.I);exact Ptr.
- apply Bool.andb_true_iff in Q as (A & B);rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply(IHp1 A)|eapply(IHp2 B)];eassumption.
- apply Bool.andb_true_iff in Q as (D & B);apply bool_decide_spec in D.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & x & z & u & _ & _ & _ & Tail & _);eapply(IHp B);[|exact Tail].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Ptr.
- destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Ptr in E;destruct(_<=?_) in E;[injection E as <- _;reflexivity|discriminate E].
Qed.

Definition allocated_result_body:=match message_wrapper with Seq _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example wrapper_allocation:message_wrapper=Seq panLang.Skip (DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)] allocated_result_body) /\
returns_local(strlit "out") allocated_result_body=true.
Proof. vm_compute;auto. Qed.
Theorem message_buffer_allocated {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(message_wrapper,s)=(Some(panSem.Return ret),t) ->
exists out,ret=ValWord out /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) /\
(w2n out<=scratchStart ->w2n out+96<=scratchStart).
Proof.
intros C Run;rewrite(proj1 wrapper_allocation) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & value & mid & u & Args & Look & Call & Tail & _).
change(Some [ValWord(n2w 96:word 64)]=Some vs) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry (strlit "n")(n2w 96)) by reflexivity.
destruct(heap_alloc_return entry mid (n2w 96) value C N Call) as (out & Heap & Room & Hi & -> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>assert(Ptr:has_word st (strlit "out")out) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) end.
pose proof(returns_local_sound _ _ (proj2 wrapper_allocation) _ _ _ out Ptr Tail) as Ret.
exists out;split;[exact Ret|split;[exact Heap|intro Low]].
specialize(Room Low);change(w2n out+96<=w2n(heap_next out(n2w 96))) in Room;exact(N.le_trans _ _ _ Room Hi).
Qed.
End Qc8.

Module QeA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QnC Qag Qat Qau Qa5 Qcy.
Import extra.
Import option.
Import Qfn Qkk QaS QaL Qem Qa5 QJ Qao QaF QaO QgT Qbu QG1 Qer Qaa QQ.
Import QaM Qgb Qbh QaT Qat Qae Qaq Qax QZ.
Import Parameters.
Import Qc8.
Definition keeps_return {F} key (p:prog 64):=forall (s t:state 64 F) r w,has_word s key w ->
evaluate(p,s)=(r,t) ->match r with None=>has_word t key w|Some(panSem.Return v)=>v=ValWord w|_=>True end.

Lemma catch_keeps_return {F} key tag name h f args:key<>name ->@keeps_return F key h ->
@keeps_return F key (Call(Some(None,Some(tag,(name,h))))f args).
Proof.
intros D IH s t r w P E;destruct r as [res|];[destruct res;try exact Logic.I|].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all:destruct(extra.OPT_MMAP _ _);[|discriminate E].
all:destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E].
all:destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(pc,_)) as [[out|] z] eqn:B;[destruct out|];try discriminate E.
all:try solve[destruct(negb _) in E;try discriminate E;injection E as <-;exact P].
all:destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
all:lazymatch type of E with evaluate(_,?st)=(?r,_)=>apply(IH st t r w);[|exact E] end;
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P.
Qed.
Fixpoint checked_return depth key (p:prog 64):bool:=
if returns_local key p && framed key p then true else
match depth with O=>false|S d=>match p with
|Seq a b|If _ a b=>checked_return d key a && checked_return d key b
|Dec k _ _ q|DecCall k _ _ _ q=>bool_decide(key<>k)&&checked_return d key q
|Call(Some(None,Some(_,(k,q)))) _ _=>bool_decide(key<>k)&&checked_return d key q
|_=>false end end.
Lemma checked_return_sound {F} depth key p:checked_return depth key p=true ->@keeps_return F key p.
Proof.
revert p;induction depth as [|d IH];intros p;cbn [checked_return];destruct(returns_local key p && framed key p)%bool eqn:Fast.
1,3:intros _ st t r w P Run;apply Bool.andb_true_iff in Fast as (A & B);destruct r as [res|];[destruct res;try exact Logic.I;eapply returns_local_sound;eassumption|unfold has_word;rewrite(framed_sound _ _ B _ _ _ Run Logic.I);exact P].
- discriminate.
- destruct p;try discriminate.
+ intros Q;apply Bool.andb_true_iff in Q as (D & Q);apply bool_decide_spec in D.
intros st t r w P Run;destruct r as [res|];[destruct res;try exact Logic.I|].
* destruct(returned_decl _ _ _ _ _ _ _ Run) as (newval & u & _ & R & _);eapply(IH _ Q _ _ (Some(panSem.Return _)) w);[|exact R].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
* destruct(normal_decl _ _ _ _ _ _ Run) as (newval & u & _ & R & ->);apply leave_word;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
+ intros Q;apply Bool.andb_true_iff in Q as (A & B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [[o|] u] eqn:L;[injection Run as <- <-;exact(IH _ A _ _ _ _ P L)|exact(IH _ B _ _ _ _ (IH _ A _ _ None _ P L) Run)].
+ intros Q;apply Bool.andb_true_iff in Q as (A & B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e) as [[[b]| |]|];try solve[injection Run as <- <-;exact Logic.I].
destruct(negb _);[exact(IH _ A _ _ _ _ P Run)|exact(IH _ B _ _ _ _ P Run)].
+ destruct o as [[[dst|][[tag [name h]]|]]|];try discriminate;intro Q;apply Bool.andb_true_iff in Q as (D & Q);apply catch_keeps_return;[apply bool_decide_spec in D;exact D|apply IH,Q].
+ intro Q;apply Bool.andb_true_iff in Q as (D & Q);apply bool_decide_spec in D;intros st t r w P Run.
destruct r as [res|];[destruct res;try exact Logic.I|].
* destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & newval & z & u & _ & _ & _ & R & _);eapply(IH _ Q _ _ (Some(panSem.Return _)) w);[|exact R].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
* destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & newval & z & u & _ & _ & _ & R & ->);apply leave_word;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
Qed.

Definition opened_child_tail:=match function_body guestFn_frame_open with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition process_child_tail:=match process_body with Seq _ (Seq _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ q))))=>q|_=>panLang.Skip end.
Example child_return_checks:checked_return 12 (strlit "child") opened_child_tail=true /\checked_return 12 (strlit "child") process_child_tail=true.
Proof. vm_compute;auto. Qed.
Definition frame_arena {F} (s:state 64 F):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\w2n fp<=w2n sp /\w2n sp<=scratchEnd.
Lemma open_returns_record {F} (s t:state 64 F) ret:
code s=guest_table ->frame_arena s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists frame,ret=ValWord frame /\frame_record frame.
Proof.
intros C (fp & sp & Fp & Sp & Low & Order & High) E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & z & _ & Bind & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & rt & v & mid & u & _ & Look & Call & Tail & _).
assert(D:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(mapped_body st _ _ _ _ _ _ _ _ C D Look) as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
destruct(frame_new_record en mid fp sp v C Fp Sp Low Order High Call) as (frame & -> & Record & _).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(checked_return_sound 12 (strlit "child") opened_child_tail
(proj1 child_return_checks) st u (Some(panSem.Return ret)) frame ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) end.
Qed.

Theorem process_returns_record {F} (s t:state 64 F) ret:code s=guest_table ->frame_arena s ->
evaluate(process_body,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame /\frame_record frame.
Proof.
intros C Arena E;cbv [process_body function_body guestFn_process_message body] in E;lazymatch type of E with evaluate(Seq ?p _,_) = _=>set(gate:=p) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(gate,s)) as [[r|] a] eqn:Guard.
{ injection E as -> ->;exfalso;exact(@all_returns_sound F (fun _=>false) (fun _=>False) ltac:(intros expr Bad;discriminate Bad) gate eq_refl s t ret Guard). }
unfold gate in Guard;rename E into Next.
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard.
lazymatch type of Guard with context[eval s ?g]=>destruct(eval s g) as [[[w]| |]|] eqn:Test;try discriminate Guard end.
destruct(negb _) in Guard.
{ rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;repeat match type of Guard with context [match ?x with _=>_ end]=>destruct x eqn:? in Guard end;discriminate Guard. }
rewrite(evaluate_eqn panLang.Skip) in Guard;injection Guard as <-.
rewrite evaluate_eqn in Next;cbn [evaluate_body] in Next;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Next.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (pv & z & _ & B & _).
destruct(returned_decl _ _ _ _ _ _ _ B) as (cv & z' & _ & Bind & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & rt & v & mid & u & _ & Look & Call & Tail & _).
assert(D:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by (vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(mapped_body st _ _ _ _ _ _ _ _ C D Look) as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
destruct(open_returns_record en mid v C Arena Call) as (frame & -> & Record).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(checked_return_sound 12 (strlit "child") process_child_tail
(proj2 child_return_checks) st u (Some(panSem.Return ret)) frame ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) end.
Qed.
End QeA.

Module Qcv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSu QnC QaM.
Import QSC Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwI QbL Qcs.
Import QeA Qbn Qaq.
Definition child_binding (name:mlstring)(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "child" /\f=name)|_=>false end.
Definition creation_body:=function_body guestFn_process_create_message.
Definition lookup_child name root:=match prefix_target(child_binding name)[] root with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition creation_child_tail:=lookup_child(strlit "process_message") creation_body.
Example creation_child_site:prefix_target(child_binding(strlit "process_message"))[]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.
Example creation_returns_child:checked_return 12(strlit "child") creation_child_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma returning_bind_shape {F} key fn es q (s t:state 64 F) ret vs pc ls rt v z:
evaluate(DecCall key One fn es q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=One.
Proof.
intros E A L B;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,B in E;destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as (X & Y);apply bool_decide_spec in X,Y;auto.
Qed.
Lemma bind_tail_memory {F} k sh fn args q (s t:state 64 F) ret vs b ls rt val mid last:
evaluate(DecCall k sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(q,set_var k val(set_locals(locals s)mid))=(Some(panSem.Return ret),last) ->memory t=memory last.
Proof.
intros E A L B Q;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs2 & b2 & l2 & r2 & v2 & m2 & u & A2 & L2 & B2 & Q2 & ->).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-;rewrite Q in Q2;injection Q2 as <-;reflexivity.
Qed.
Theorem message_child_origin {F} root (start s t:state 64 F) p name args ps callee tail ret:
code s=guest_table ->reached root start p s ->
prefix_target(child_binding name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP guest_table name=Some(ps,(callee,One)) ->checked_return 12(strlit "child") tail=true ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists child entry mid body_start last,ret=ValWord child /\reached root start callee entry /\
evaluate(callee,entry)=(Some(panSem.Return(ValWord child)),mid) /\reached root start tail body_start /\
memory body_start=memory mid /\evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C Site Prefix D Check Run;destruct(checked_prefix_path _ _ _ _ Prefix _ _ _ _ _ Site Run) as (b & end_ & P & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E) as (post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E) as (vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
assert(Cb:code b=guest_table) by (rewrite(reached_code _ _ _ _ At),<-(reached_code _ _ _ _ Site);exact C).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb D L) as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body)) as (child & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(body_start:=st) in * end.
pose proof(checked_return_sound 12(strlit "child") tail Check body_start last (Some(panSem.Return ret)) child ltac:(unfold body_start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Exec) as Eq.
exists child,(set_locals ls(dec_clock b)),mid,body_start,last;split;[exact Eq|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Exec|]]]]]].
pose proof(f_equal fst Data) as M;change(memory t=memory end_) in M;rewrite M.
exact(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
End Qcv.

Module Qbm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgG QaV QeP Qbn Qcy QaL Qag.
Definition after_open_site:=Seq preparation prepared.
Definition root_open_cont:=Seq panLang.Skip after_open_site.
Definition preparation_parent(p:prog 64):=match p with Seq _ b=>prepared_mark b|_=>false end.
Definition open_cont_mark(p:prog 64):=match p with Seq panLang.Skip b=>preparation_parent b|_=>false end.
Definition sole_parent(mark:prog 64->bool)(parent:prog 64):=
origins_checked mark(immediate_mark mark)no_origin /\
guest_sites(immediate_mark mark) QG.entry_call=[parent] /\
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)QG.entry_call=true /\ mark QG.entry_call=false.
Example preparation_origins:sole_parent prepared_mark after_open_site /\sole_parent preparation_parent root_open_cont /\sole_parent open_cont_mark root_open.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma recover_sole_parent {F} mark parent(start s:state 64 F) q:
sole_parent mark parent ->code start=guest_table ->reached QG.entry_call start q s ->mark q=true ->
exists x,reached QG.entry_call start parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & Initial & Off) C At M.
destruct(reached_incoming mark _ _ D P QG.entry_call start s q C Initial Off At M)
as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C R Matched) as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Theorem reached_preparation_operand_origin {F}(start s:state 64 F):code start=guest_table ->
reached QG.entry_call start prepared s ->exists x u en z ret,
reached QG.entry_call start root_open x /\
reached QG.entry_call start (function_body guestFn_frame_open) en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
has_word en(strlit "kind")(n2w 0) /\ (exists msg,has_word en(strlit "msg")msg /\has_word x(strlit "msg")msg) /\memory_globals en=memory_globals x /\ memory_globals u=memory_globals z /\
reached QG.entry_call start after_open_site u /\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A & B & D).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl) as(u & Ready & Step);unfold after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End Qbm.

Module QkN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgG QaV QeP Qbn Qcy QaL Qag.
Import Qbm.
Definition parent_cont_bind:=Dec(strlit "parent_cont") One (Var Global(strlit "cur_cont")) root_open.
Definition parent_bind:=Dec(strlit "parent") One (Var Global(strlit "ev")) parent_cont_bind.
Definition guarded_open:=Seq panLang.Skip parent_bind.
Definition depth_guard:=Cmp asm.Lower (Const(n2w 1024))(panLang.Load One(Op asm.Add [loc "msg";Const(n2w 128)])).
Definition depth_guard_command:=If depth_guard (Raise(strlit "EvmErr")(Const(n2w 7))) panLang.Skip.
Definition root_open_header(p:prog 64):=match p with DecCall _ _ f [_;Const w] _=>bool_decide(f=strlit "frame_open") &&bool_decide(w=n2w 0)|_=>false end.
Definition cont_header(p:prog 64):=match p with Dec _ _ _ b=>root_open_header b|_=>false end.
Definition parent_header(p:prog 64):=match p with Dec _ _ _ b=>cont_header b|_=>false end.
Definition guard_header(p:prog 64):=match p with Seq panLang.Skip b=>parent_header b|_=>false end.
Example root_parent_chain:
sole_parent root_open_header parent_cont_bind /\sole_parent cont_header parent_bind /\
sole_parent parent_header guarded_open /\sole_parent guard_header process_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque root_open.
Lemma depth_guard_state {F}(s t:state 64 F):evaluate(depth_guard_command,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [depth_guard_command evaluate_body];destruct(eval s depth_guard) as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn [evaluate_body eval];intro E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v in E end;congruence.
Qed.
End QkN.

Module QcU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgG QaV QeP Qbn Qcy QaL Qag.
Import Qcv QkN Qcp Qa5.
Definition invokes_name fn (p:prog 64):=match p with Call _ f _ | DecCall _ _ f _ _=>bool_decide(f=fn)|_=>false end.
Definition message_named fn (f:funname):=bool_decide(f=fn).
Definition process_header(p:prog 64):=match p with Seq(If (Cmp asm.Lower (Const w) _) (Raise _ _) _) (Seq panLang.Skip (Dec k _ _ _))=>
bool_decide(w=n2w 1024) &&bool_decide(k=strlit "parent")|_=>false end.
Definition creation_header(p:prog 64):=match p with DecCall k _ f [] (Dec d _ _ (Seq (Call _ g _) _))=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&bool_decide(d=strlit "target") &&bool_decide(g=strlit "destroy_storage")|_=>false end.
Definition route_header(p:prog 64):=match p with Seq panLang.Skip (DecCall k _ f [Const n] (Seq (Call _ g _) (Dec d _ _ _)))=>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) &&bool_decide(g=strlit "memzero") &&bool_decide(d=strlit "frame")|_=>false end.
Definition plain_route f:=Call(Some(Some(Local,strlit "frame"),None))f[loc "msg"].
Definition create_route:=DecCall(strlit "child")One(strlit "process_message")[loc "msg"]creation_child_tail.
Definition system_route:=match prefix_target process_message_binding [] (function_body guestFn_process_unchecked_system_transaction) with Some q=>q|None=>panLang.Skip end.
Definition route_sites fn:=guest_sites(invokes_name fn) QG.entry_call.
Definition caller_catalogue mark fn body (arg:mlstring) (sites:list(prog 64)):=
origins_checked mark no_origin (message_named fn) /\mark body=true /\mark QG.entry_call=false /\
excludes_site(disallowed_parent mark no_origin)(fun _=>true) QG.entry_call=true /\
FLOOKUP guest_table fn=Some([(strlit "msg",One)],(body,One)) /\route_sites fn=sites /\
List.Forall(fun site=>calls_here site fn [Var Local arg])sites.
Example process_callers:caller_catalogue process_header (strlit "process_message") process_body (strlit "msg") [create_route;plain_route(strlit "process_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example creation_callers:caller_catalogue creation_header (strlit "process_create_message") creation_body (strlit "msg") [plain_route(strlit "process_create_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example route_callers:caller_catalogue route_header (strlit "process_message_call") (function_body guestFn_process_message_call) (strlit "m") [system_route;invoke_message].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Local Opaque guest_table guestAst.
End QcU.

Module Qa0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgG QaV QeP Qbn Qcy QaL Qag.
Import Qbm.
Inductive lexical_edge:=seq_first|seq_second|conditional_yes|conditional_no|declaration_tail|binding_tail.
Definition descend (d:lexical_edge)(p:prog 64):option(prog 64):=match d,p with
|seq_first,Seq a _|seq_second,Seq _ a|conditional_yes,If _ a _|conditional_no,If _ _ a
|declaration_tail,Dec _ _ _ a|binding_tail,DecCall _ _ _ _ a=>Some a|_,_=>None end.
Fixpoint path_mark (ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):=match ds with
|[]=>mark p|d::rest=>match descend d p with Some q=>path_mark rest mark q|None=>false end end.
Fixpoint unique_route (ds:list lexical_edge)(mark:prog 64->bool)(p goal:prog 64):Prop:=match ds with
|[]=>p=goal /\mark goal=true
|d::rest=>match descend d p with Some q=>sole_parent (path_mark rest mark) p /\unique_route rest mark q goal|None=>False end end.
Fixpoint follows_route {F} (ds:list lexical_edge)(p:prog 64)(entry:state 64 F)(q:prog 64)(last:state 64 F):Prop:=match ds with
|[]=>p=q /\ entry=last
|d::rest=>exists b u,descend d p=Some b /\child_run p entry b u /\follows_route rest b u q last end.
Lemma unique_mark ds mark p goal:unique_route ds mark p goal ->path_mark ds mark p=true.
Proof.
revert p;induction ds as[|d rest IH];intros p H;cbn [unique_route path_mark] in *;[destruct H as[-> M];exact M|].
destruct(descend d p);[apply IH;exact(proj2 H)|contradiction].
Qed.
Theorem recover_route {F} ds mark body goal(start last:state 64 F):
unique_route ds mark body goal ->code start=guest_table ->reached QG.entry_call start goal last ->
exists entry,reached QG.entry_call start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn [unique_route] in H;destruct(descend d p) as[b|] eqn:Child;[|contradiction].
destruct H as(Parents & Tail).
destruct(IH b Tail C R) as(u & At & Steps).
destruct(recover_sole_parent _ _ _ _ _ Parents C At (unique_mark _ _ _ _ Tail)) as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
End Qa0.

Module QbD.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import QiW QY QcY QeP.
Definition cell_nat {F} (s:state 64 F) (p:word 64) off:=
match gas_cell s p off with panSem.Word w=>w2n w end.
Definition runnable_bit {F} (s:state 64 F) ev rec:=
if ((cell_nat s rec 32 =? 0) && negb(cell_nat s ev 104 =? 0))%bool then 1 else 0.
Definition frame_weight {F} (s:state 64 F) (f:word 64*word 64):=
cell_nat s (fst f) 64+cell_nat s (fst f) 192+1+runnable_bit s (fst f) (snd f).
Definition chain_weight {F} (s:state 64 F) fs:=fold_right (fun f n=>frame_weight s f+n) 0 fs.
Inductive spill_chain {F} (s:state 64 F):word 64->word 64->list(word 64*word 64)->Prop:=
| spill_root ev rec:gas_cell s rec 16=panSem.Word(n2w 0) ->spill_chain s ev rec [(ev,rec)]
| spill_child ev rec parent prev kind msg tail: kind<>n2w 0 ->frame_link s rec parent prev kind msg ->
spill_chain s parent prev tail ->spill_chain s ev rec ((ev,rec)::tail).
Definition gas_potential {F} (s:state 64 F) n:=exists ev rec chain,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
spill_chain s ev rec chain /\ n=chain_weight s chain.
Lemma chain_determined {F} (s:state 64 F) ev rec xs:spill_chain s ev rec xs ->
forall ys,spill_chain s ev rec ys ->xs=ys.
Proof.
intro A;induction A;intros ys B;inversion B;subst;unfold frame_link in *;try congruence.
all: repeat match goal with H:_ /\ _ |- _=>destruct H end;try congruence.
f_equal;eapply IHA;repeat match goal with H:memory s _=_, K:memory s _=_ |- _=>rewrite H in K;injection K as <- end.
match goal with H:spill_chain s ?p ?v ?tail |- spill_chain s ?p2 ?v2 ?tail =>replace p2 with p by congruence;replace v2 with v by congruence;exact H end.
Qed.
Lemma potential_determined {F} (s:state 64 F) x y:gas_potential s x ->gas_potential s y ->x=y.
Proof.
intros (a & b & fs & A & B & C & ->) (p & q & gs & P & Q & D & ->).
rewrite A in P;injection P as <-;rewrite B in Q;injection Q as <-;rewrite(chain_determined s _ _ fs C gs D);reflexivity.
Qed.


Lemma potential_positive {F} (s:state 64 F) n:gas_potential s n ->0<n.
Proof.
intros (ev & rec & fs & _ & _ & H & ->);inversion H;subst;
cbn [chain_weight List.fold_right];unfold frame_weight;lia.
Qed.
End QbD.

Module Qfe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgG QaV QeP Qbn Qcy QaL Qag.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Definition selects_frame f (p:prog 64):=match p with Call(Some(Some(Local,k),None))g _=>bool_decide(k=strlit "frame")&&bool_decide(g=f)|_=>false end.
Definition selects_child(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit "child")&&bool_decide(g=strlit "process_message")|_=>false end.
Definition to_dispatch:=[seq_second;binding_tail;seq_second;declaration_tail;seq_first].
Definition to_ordinary:=to_dispatch++[conditional_no].
Definition to_create:=to_dispatch++[conditional_yes;binding_tail;seq_second].
Definition to_child:=[binding_tail;declaration_tail;seq_second;seq_second;seq_second].
Definition route_body:=function_body guestFn_process_message_call.
Example ordinary_route_checked:unique_route to_ordinary (selects_frame(strlit "process_message")) route_body (plain_route(strlit "process_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_route_checked:unique_route to_create (selects_frame(strlit "process_create_message")) route_body (plain_route(strlit "process_create_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example child_route_checked:unique_route to_child selects_child creation_body create_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qfe.

Module Qbbw.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC QaC.
Definition clear_store byte k:prog 64:=if byte:bool then StoreByte(copy_address k)(panLang.Const(n2w 0)) else Store(copy_address k)(panLang.Const(n2w 0)).
Inductive clear_block (d:N):prog 64->Prop:=
| clear_advance:clear_block d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| clear_write byte k tail:k<d -> clear_block d tail -> clear_block d (Seq(clear_store byte k) tail).
Lemma clear_block_writes {F} d p:clear_block d p -> forall (s t:state 64 F) dst x size,
has_word s (strlit "dst") dst -> has_word s (strlit "i") (n2w x) -> x+d<=size ->
w2n dst+size<=dimword 64 -> evaluate(p,s)=(None,t) -> unchanged_around_bytes s t (w2n dst) size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct (assignment_state _ _ _ _ E) as (? & _ & ->);intros a R;reflexivity.
- destruct (seq_done _ _ _ _ E) as (u & Put & Tail).
pose proof (copy_address_eval s dst x k D X) as A.
assert (Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by (rewrite frame_slot_offset by lia;lia).
assert (Post:locals u=locals s /\ unchanged_around_bytes s u (w2n dst) size).
{ destruct byte;cbn [clear_store] in Put.
- destruct (byte_write_range _ _ _ _ _ _ _ A Inside Put) as (L & _ & O);auto.
- split;[exact(proj1(store_keeps_bindings _ _ _ _ Put))|intros a R].
destruct(stored_word _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) A eq_refl Put) as (_ & _ & Other);apply Other;intros ->;lia. }
destruct Post as (L & O);assert (Du:has_word u (strlit "dst") dst) by (unfold has_word;rewrite L;exact D).
assert (Xu:has_word u (strlit "i") (n2w x)) by (unfold has_word;rewrite L;exact X).
intros a Range;rewrite (IHclear_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_clear_block:=first [apply clear_advance|
lazymatch goal with |-clear_block _ (Seq (StoreByte (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (clear_write _ true k)
| |-clear_block _ (Seq (StoreByte _ _) _)=>apply (clear_write _ true 0)
| |-clear_block _ (Seq (Store (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (clear_write _ false k)
| |-clear_block _ (Seq (Store _ _) _)=>apply (clear_write _ false 0) end;[lia|check_clear_block]].
Lemma clear_loop_segment {F} dst size full d p :
clear_block d p -> store_body p=true -> counter_effect (strlit "i") p=Some d ->
counter_effect (strlit "dst") p=Some 0 -> counter_effect (strlit "n") p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+size<=dimword 64 ->
@copy_segment F dst size (While (chunk_guard (strlit "i") (strlit "n") d full) p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t (x & Bound & Cur & D).
remember (size-x) as rem;revert x Heqrem s t Bound Cur D.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite (chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct (N.leb_spec (x+d) size) as [Go|Done].
2:{ injection E as <-;split;[exists x;auto|intros a R;reflexivity]. }
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof (stores_finish p (dec_clock s) Ordinary) as R;rewrite B in R;destruct r;contradiction || discriminate E. }
destruct Cur as [I Narg];pose proof (clear_block_writes d p Shape (dec_clock s) u dst x size D I Go Cap B) as Mem.
pose proof (counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
pose proof (counter_effect_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B in D';cbn [effect_post] in D';rewrite (proj1 WORD_ADD_0) in D'.
pose proof (counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B in N';cbn [effect_post] in N';rewrite (proj1 WORD_ADD_0) in N'.
destruct (IH (size-(x+d)) ltac:(lia) (x+d) eq_refl u t Go (conj I' N') D' E) as (C & M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Lemma cleared_range {F} (s t:state 64 F) dst size ret :
has_word s (strlit "dst") dst -> has_word s (strlit "n") (n2w size) ->
size+32<dimword 64 -> w2n dst+size<=dimword 64 ->
evaluate(function_body guestFn_memzero,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n dst) size.
Proof.
intros D Len Fit Room E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Run & ->).
set (start:=set_var (strlit "i") (ValWord(n2w 0)) s) in Run.
assert (C:copy_cursor start dst size) by (exists 0;split;[lia|];unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (unchanged_around_bytes start last (w2n dst) size).
eapply (copy_prefix_tail dst size);[| |exact C|exact Run].
2:{ apply copy_prefix_tail;[|apply copy_prefix_tail;[|intros st en v _ R;rewrite (return_zero_state _ _ _ R);intros a H;reflexivity]].
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (clear_loop_segment dst size true 8)|apply (clear_loop_segment dst size false 1)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room]. }
apply copy_prefix_if,copy_prefix_seq.
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (clear_loop_segment dst size true 32)|apply (clear_loop_segment dst size true 8)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End Qbbw.

Module Qlo.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC QaC.
Import Qbbw Qdj QcP Qha Qfi.
Import Qac.
Lemma memzero_keeps_globals {F}:@Qha.global_frame F (function_body guestFn_memzero).
Proof. apply global_frame_decl;repeat first[apply global_frame_seq|apply global_frame_if|apply (@while_preserves_observation F _ globals)|apply elementary_globals;reflexivity]. Qed.
Definition dynamic_clear dst len:prog 64:=Call(Some(None,None))(strlit "memzero")[dst;len].
Lemma dynamic_clear_range {F} (s t:state 64 F) dst len base size:
code s=guest_table ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n base+size<=dimword 64 ->evaluate(dynamic_clear dst len,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n base) size.
Proof.
intros C D N Fit Room E;rewrite evaluate_eqn in E;cbn [dynamic_clear evaluate_body extra.OPT_MMAP] in E;rewrite D,N in E.
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite C,memzero_lookup_region in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_memzero,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as <-].
split;[reflexivity|split].
- exact(memzero_keeps_globals entry u _ C R).
- exact(cleared_range entry u base size _ eq_refl eq_refl Fit Room R).
Qed.
End Qlo.

Module QB1.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QaU Qbf Qec Qac QbO QaF QaB.
Local Opaque guest_table evaluate.
Lemma charge_return_domain {F} (s t:state 64 F) ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Ev E;destruct(classical_dec(memaddrs s(ev+n2w 64)%w)) as [Dom|Bad];[exact Dom|].
assert(G:eval s(gas_load(strlit "ev")64)=None).
{ unfold gas_load;cbn [eval];rewrite(gas_address_eval s _ _ _ Ev);cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold function_body in E;cbn [guestFn_charge_gas body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;match type of E with context [eval s ?x]=>change x with (gas_load(strlit "ev")64) in E end;rewrite G in E;discriminate.
Qed.
Theorem returned_jump_domain {F} (s t:state 64 F) ev j:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
event_step(dec_clock s)t(opcode_returned(n2w 91)j) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Code Ev (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(dispatch_route_sound _ _ _ jumpdest_route en Op) as (_ & Route & _);rewrite Route in Run.
destruct(nullary_leaf_returns _ _ en z rv Code jumpdest_lookup Run) as (r & u & Body & _).
unfold function_body in Body;cbn [guestFn_op_jumpdest body] in Body.
destruct(literal_call_then_return _ _ _ _ _ _ (set_locals FEMPTY (dec_clock en)) _ _ Code (proj1 jumpdest_lookups) Body) as (v & mid & Debit & _).
exact(charge_return_domain _ mid ev v (Ev:FLOOKUP(globals(set_locals (one_arg "amount") (dec_clock(set_locals FEMPTY(dec_clock en)))))(strlit "ev")=Some(ValWord ev)) Debit).
Qed.
End QB1.

Module QjF.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import QiW QeP.
Import QbD Qff QcY QY.
Definition record_offsets:list N:=[0;8;16;32;40].
Definition gas_offsets:list N:=[64;104;192].
Definition protected_offsets (p:word 64) (offsets:list N) (P:word 64->Prop):=
forall i,List.In i offsets ->P (p+n2w i)%w.
Definition frame_footprint (f:word 64*word 64) (P:word 64->Prop):=
protected_offsets(fst f) gas_offsets P /\ protected_offsets(snd f) record_offsets P.
Definition chain_footprint fs P:=forall f,List.In f fs ->frame_footprint f P.
Lemma weight_footprint {F} (s t:state 64 F) f P:frame_footprint f P ->
(forall a,P a ->memory t a=memory s a) ->frame_weight t f=frame_weight s f.
Proof.
intros [E C] Safe;unfold frame_weight,runnable_bit,cell_nat,gas_cell.
repeat rewrite Safe by(first [apply E|apply C];cbv [gas_offsets record_offsets List.In];tauto);reflexivity.
Qed.
Lemma total_footprint {F} (s t:state 64 F) fs P:chain_footprint fs P ->
(forall a,P a ->memory t a=memory s a) ->chain_weight t fs=chain_weight s fs.
Proof.
induction fs as [|f fs IH];intros Cells Safe;[reflexivity|].
change(frame_weight t f+chain_weight t fs=frame_weight s f+chain_weight s fs).
rewrite(weight_footprint s t f P (Cells f (or_introl eq_refl)) Safe);f_equal.
apply IH;[intros p I;exact(Cells p (or_intror I))|exact Safe].
Qed.
Lemma transport_spill_chain {F} (s t:state 64 F) ev rec fs P:
spill_chain s ev rec fs ->
(forall f,List.In f fs ->protected_offsets (snd f) record_offsets P) ->
(forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold gas_cell in *;rewrite Safe;[assumption|exact(Fields (ev,rec)(or_introl eq_refl) 16 ltac:(cbv [record_offsets List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f (or_intror I))|exact Safe]].
unfold frame_link,gas_cell in *;specialize(Fields (ev,rec) (or_introl eq_refl));cbn [snd] in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite (proj1 WORD_ADD_0) in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv [record_offsets List.In];tauto);assumption.
Qed.
End QjF.

Module QvS.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QaU Qac QbO QaF QaB.
Import QB1 Qqz QiW Qbf Qec QJ QQ QeP.
Import QcY QpO Qc0.
Definition inside_frame_effect {F} (s t:state 64 F) (ev:word 64):=
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\
(forall addr,outside_live_frame ev addr ->memory t addr=memory s addr).


Theorem stop_frame_effect {F} (s t:state 64 F) ev k:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->
event_step(dec_clock s)t(opcode_returned(n2w 0) k) ->inside_frame_effect s t ev.
Proof.
intros C Ev Room E;destruct(stop_event_cells s t k ev C Ev E) as (G & Safe).
split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|]].
intros addr Out;apply Safe;intros i [<-|[<-|[]]];apply separated_live_slot;try assumption;reflexivity.
Qed.
Theorem jump_frame_effect {F} (s t:state 64 F) ev k:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->
event_step(dec_clock s)t(opcode_returned(n2w 91) k) ->inside_frame_effect s t ev.
Proof.
intros C Ev Room E;pose proof(returned_jump_domain s t ev k C Ev E) as Dom.
destruct E as (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(gas_cell s ev 64) as [reg] eqn:R.
destruct(jump_dispatch_footprint en z ev reg rv k C Op Ev (frame_slot_read en ev 64 reg Ev Dom R) Run Work)
as (after & New & Debit & Cap & Active & Pointer & Writes).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
pose proof(f_equal (@globals 64 F) End) as G;change(globals t=globals z) in G.
split;[rewrite G,Active,Ev;reflexivity|split;[rewrite G;exact Pointer|]].
intros addr Out;rewrite M;apply Writes;intros i [<-|[<-|[<-|[]]]];apply separated_live_slot;try assumption;reflexivity.
Qed.
End QvS.

Module QvT.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QaU Qac QbO QaF QaB.
Import QB1 Qqz QiW Qbf Qec QJ QQ QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QjF QvS.
Definition separated_chain (ev rec:word 64) tail:=protected_offsets rec record_offsets (outside_live_frame ev) /\
chain_footprint tail (outside_live_frame ev).
Lemma active_chain_effect {F} (s t:state 64 F) ev rec tail:
spill_chain s ev rec ((ev,rec)::tail) -> separated_chain ev rec tail ->
inside_frame_effect s t ev ->
spill_chain t ev rec ((ev,rec)::tail) /\chain_weight t tail=chain_weight s tail.
Proof.
intros Chain [Head Rest] (_ & _ & Safe);split.
- apply(transport_spill_chain s t ev rec _ (outside_live_frame ev) Chain);[|exact Safe].
intros f [<-|I];[exact Head|exact(proj2(Rest f I))].
- exact(total_footprint s t tail _ Rest Safe).
Qed.
Lemma jump_unchanged_slot ev i:(i=104 \/i=192) ->outside_jump ev (ev+n2w i)%w.
Proof.
intros D;destruct D as [->| ->];intros j [<-|[<-|[<-|[]]]] Eq;
lazymatch type of Eq with (ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(offset_equal ev a b ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) Eq);discriminate end.
Qed.
Theorem jump_spill_debit {F} (s t:state 64 F) ev rec tail k:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->
spill_chain s ev rec ((ev,rec)::tail) ->separated_chain ev rec tail ->
event_step(dec_clock s)t(opcode_returned(n2w 91) k) ->
exists n,gas_potential t n /\ n+1=chain_weight s ((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Step;pose proof(returned_jump_domain s t ev k C Ev Step) as Dom.
pose proof(jump_frame_effect s t ev k C Ev Room Step) as Eff.
destruct(active_chain_effect s t ev rec tail Chain Sep Eff) as (Next & Equal).
destruct Eff as (G & K & Safe).
destruct Step as (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state (before_selection (dec_clock s)) pc) (w2w(n2w 91:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 91)) by reflexivity.
destruct(gas_cell s ev 64) as [reg] eqn:R.
destruct(jump_dispatch_footprint en z ev reg rv k C Op Ev (frame_slot_read en ev 64 reg Ev Dom R) Run Work)
as (after & New & Debit & Cap & Active & Pointer & Writes).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
exists(chain_weight t ((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite G,K;auto.
- change(frame_weight t (ev,rec)+chain_weight t tail+1=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Equal;unfold frame_weight,runnable_bit,cell_nat;cbn [fst snd];unfold gas_cell in *.
rewrite(Safe _ (proj1 Sep 32 ltac:(cbv [record_offsets List.In];tauto))).
rewrite M,New,R.
rewrite(Writes _ (jump_unchanged_slot ev 192 (or_intror eq_refl))),(Writes _ (jump_unchanged_slot ev 104 (or_introl eq_refl))).
change(memory en) with (memory s);lia.
Qed.
End QvT.

Module QBj.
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
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QaU Qac QbO QaF QaB.
Import QB1 Qqz QiW Qbf Qec QJ QQ QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QjF QvS.
Import QvT.
Lemma stop_clears_running {F} (s t:state 64 F) ev j:
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
event_step(dec_clock s)t(opcode_returned(n2w 0)j) ->cell_nat t ev 104=0.
Proof.
intros C Ev (pc & z & rv & _ & _ & Work & Run & End).
set(en:=dispatch_entry (frame_call_state(before_selection(dec_clock s))pc)(w2w(n2w 0:word 8))) in Run,Work.
assert(Op:has_word en (strlit "op")(n2w 0)) by reflexivity.
destruct(dispatched_stop_halts en z ev rv j C Op Ev Run Work) as (_ & Zero & _).
pose proof(f_equal (@memory 64 F) End) as M;change(memory t=memory z) in M.
unfold cell_nat,gas_cell;rewrite M,Zero;reflexivity.
Qed.
Lemma stop_unchanged_slot ev i:(i=64 \/i=192) ->outside_stop ev (ev+n2w i)%w.
Proof.
intros D;destruct D as [->| ->];intros j [<-|[<-|[]]] Eq;
lazymatch type of Eq with (ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(offset_equal ev a b ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) Eq);discriminate end.
Qed.
Theorem stop_spill_debit {F} (s t:state 64 F) ev rec tail k:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->
spill_chain s ev rec ((ev,rec)::tail) ->separated_chain ev rec tail ->runnable_bit s ev rec=1 ->
event_step(dec_clock s)t(opcode_returned(n2w 0) k) ->
exists n,gas_potential t n /\ n+1=chain_weight s ((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Ready Step;pose proof(stop_frame_effect s t ev k C Ev Room Step) as Eff.
destruct(active_chain_effect s t ev rec tail Chain Sep Eff) as (Next & Equal).
destruct(stop_event_cells s t k ev C Ev Step) as (Glob & Keep).
pose proof(stop_clears_running s t ev k C Ev Step) as Halt.
assert(Off:runnable_bit t ev rec=0) by(unfold runnable_bit;rewrite Halt;destruct(_=?_);reflexivity).
exists(chain_weight t ((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite Glob;auto.
- change(frame_weight t (ev,rec)+chain_weight t tail+1=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Equal;unfold frame_weight;cbn [fst snd];rewrite Ready,Off;unfold cell_nat,gas_cell.
rewrite(Keep _ (stop_unchanged_slot ev 64 (or_introl eq_refl))),(Keep _ (stop_unchanged_slot ev 192 (or_intror eq_refl)));lia.
Qed.
End QBj.
