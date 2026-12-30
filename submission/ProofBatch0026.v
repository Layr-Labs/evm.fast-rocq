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

Module QcSS.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Local Opaque guestAst.


Local Opaque Yi evaluate.
Section Pairs.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.






End Pairs.
End QcSS.

Module QjZ.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QcSS Qjm QY.
Lemma Ykuz {F} tag(s t:state 64 F):locals t=locals s ->memory t=memory s ->memaddrs t=memaddrs s ->
structs t=structs s ->eval t(YajJ tag)=eval s(YajJ tag).
Proof. intros L M D S;destruct tag;cbn[YajJ eval lookup_kvar OPT_MMAP];rewrite L,?M,?D,?S;reflexivity. Qed.
Definition pair_words {F} tag(s:state 64 F)scratch frame:Prop:=match tag with
|system_pair=>Ya s(strlit "system_mark")scratch /\exists p,Ya s(strlit "out")p /\Yj s p 88=panSem.Word frame
|transaction_pair=>Ya s(strlit "tx_frame_mark")scratch /\exists p,Ya s(strlit "out")p /\Yj s p 88=panSem.Word frame
|continuation_pair=>Ya s(strlit "child_mark")scratch /\Ya s(strlit "child_mem_mark")frame
|child_pair=>exists p,Ya s(strlit "child")p /\Yj s p 208=panSem.Word scratch /\Yj s p 224=panSem.Word frame end.
Lemma YJb {F} (s:state 64 F)k off w:
eval s(panLang.Load One(Op Add[Var Local k;panLang.Const(n2w off)]))=Some(ValWord w) ->
exists p,Ya s k p /\Yj s p off=panSem.Word w.
Proof.
intro E;destruct(YarT _ _ _ E)as(addr & A & _ & Cell).
destruct(Qfb.YDM s _ _ _ A)as(p & delta & P & D & Sum).
change(Some(ValWord(n2w off))=Some(ValWord delta))in D;injection D as <-;injection Sum as ->.
exists p;exact(conj P Cell).
Qed.
Lemma YdK1 {F} tag(s:state 64 F)scratch frame:
eval s(Yabx tag)=Some(ValWord scratch) ->eval s(YajJ tag)=Some(ValWord frame) ->pair_words tag s scratch frame.
Proof.
destruct tag;intros S Fm.
- split;[exact S|exact(YJb s _ _ _ Fm)].
- split;[exact S|exact(YJb s _ _ _ Fm)].
- exact(conj S Fm).
- destruct(YJb s _ _ _ S)as(p & P & S0);destruct(YJb s _ _ _ Fm)as(q & Q & F0).
unfold Ya in P,Q;rewrite P in Q;injection Q as <-;exists p;auto.
Qed.
Local Opaque Yi guestAst evaluate.
End QjZ.

Module Q7Q.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Definition YbeN:=strlit "child_mark".
Definition YaZX:=strlit "child_mem_mark".
Definition Yc4n i:=panLang.Load One(Op Add[Var Local(strlit "rec");panLang.Const(n2w i)]):exp 64.
Inductive phase:=unseen|YbrI|pair_read.
Definition read_step(key:mlstring)sh e name offset:=match sh with One=>bool_decide(key=name) && YbKT e(Yc4n offset)|_=>false end.
Definition YeSP k:=bool_decide(k<>YbeN /\ k<>YaZX).
Definition YdqK phase k sh e:=if read_step k sh e YbeN 48 then YbrI else match phase with
|YbrI=>if read_step k sh e YaZX 56 then pair_read else unseen
|pair_read=>if YeSP k then pair_read else unseen|unseen=>unseen end.
Definition Ye6r phase p:=match phase with pair_read=>if Yf3 YbeN p && Yf3 YaZX p then pair_read else unseen|_=>unseen end.
Definition legal phase f(args:list(exp 64)):=match args with[Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=YbeN)then match phase with pair_read=>true|_=>false end else true|_=>true end.
Fixpoint checked phase(p:prog 64):=match p with
|Dec k sh e q=>checked(YdqK phase k sh e)q
|If _ a b=>checked unseen a &&checked unseen b
|Seq a b=>checked phase a &&checked(Ye6r phase a)b
|While _ q=>checked unseen q
|DecCall _ _ f args q=>legal phase f args &&checked unseen q
|panLang.Call(Some(_,Some(_,(_,q))))f args=>legal phase f args &&checked unseen q
|panLang.Call _ f args=>legal phase f args
|_=>true end.
Definition check_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=checked unseen(fst(snd(snd d))).
Example continuation_sources_checked:forallb check_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma check_callee {F} (s:state 64 F)f args b ls sh:code s=Yi ->
QJ.entry_call s f args b ls sh ->checked unseen b=true.
Proof.
intros C(vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof continuation_sources_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|YbrI=>exists rec w,Ya s(strlit "rec")rec /\Ya s YbeN w /\Yj s rec 48=panSem.Word w
|pair_read=>exists rec w v capture sh q,reached root start(Dec YaZX sh(Yc4n 56)q)capture /\
Ya capture(strlit "rec")rec /\Yj capture rec 48=panSem.Word w /\Yj capture rec 56=panSem.Word v /\clock s<=clock capture /\
Ya s YbeN w /\Ya s YaZX v end.
Lemma Yge3(s u:state 64 F):clock u<=clock s ->
FLOOKUP(locals u)YbeN=FLOOKUP(locals s)YbeN ->FLOOKUP(locals u)YaZX=FLOOKUP(locals s)YaZX ->
observed pair_read s ->observed pair_read u.
Proof. intros Time A B(r & w & v & c & sh & q & R & K & X & Y & Earlier & W & V);exists r,w,v,c,sh,q;unfold Ya in *;rewrite A,B;repeat split;try assumption;lia. Qed.
Lemma YgMR k sh e name off:read_step k sh e name off=true ->k=name /\sh=One /\e=Yc4n off.
Proof. destruct sh;try discriminate;intros H;apply andb_true_iff in H as(K & E);apply bool_decide_spec in K;apply YcZJ in E;auto. Qed.
Lemma YjQS mode k sh e q(s:state 64 F)v:reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->
observed mode s ->observed(YdqK mode k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold YdqK;destruct(read_step k sh e YbeN 48)eqn:A.
- destruct(YgMR _ _ _ _ _ A)as(-> & -> & ->);destruct(Ye4 v(eq_sym Sh))as(w & ->).
destruct(YJb _ _ _ _ V)as(rec & K & Cell);exists rec,w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
- destruct mode;[exact I| |].
+ destruct(read_step k sh e YaZX 56)eqn:B;[|exact I];destruct(YgMR _ _ _ _ _ B)as(-> & -> & ->).
destruct(Ye4 v(eq_sym Sh))as(w & ->);destruct(YJb _ _ _ _ V)as(rec & K & Cell).
destruct Old as(r & sm & K2 & M & S);unfold Ya in K2;rewrite K in K2;injection K2 as <-.
exists rec,sm,w,s,One,q;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;reflexivity.
+ destruct(YeSP k)eqn:N;[unfold YeSP in N;apply bool_decide_spec in N|exact I].
apply(Yge3 s _);try exact Old;try apply N.le_refl;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Theorem reached_phase p s:code start=Yi ->reached root start p s ->exists phase,checked phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(mode & Q & Seen);pose proof(YN _ _ C _ _ Site)as Code;destruct H;cbn[checked]in Q.
+ exists(YdqK mode x sh e);split;[exact Q|eapply YjQS;eassumption].
+ exists mode;apply andb_true_iff in Q;tauto.
+ exists(Ye6r mode p);apply andb_true_iff in Q;split;[tauto|].
destruct mode;try exact I;unfold Ye6r;destruct(_ && _)%bool eqn:Keep;[apply andb_true_iff in Keep as(K & Fm)|exact I].
apply(Yge3 s u);[exact(evaluate_clock _ _ _ _ H)|exact(Ylc _ _ K _ _ _ H I)|exact(Ylc _ _ Fm _ _ _ H I)|exact Seen].
+ exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
Qed.
End Observed.
Theorem Yh8A {F} (start s:state 64 F)scratch frame:code start=Yi ->
reached QG.entry_call start(Y0g(strlit "scratch_release")(Yabx continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists rec capture sh q,reached QG.entry_call start(Dec YaZX sh(Yc4n 56)q)capture /\
clock s<=clock capture /\Ya capture(strlit "rec")rec /\Yj capture rec 48=panSem.Word scratch /\Yj capture rec 56=panSem.Word frame.
Proof.
intros C Site(M & Fm);destruct(reached_phase start _ s C Site)as(phase & Q & Ob);destruct phase;try discriminate Q.
destruct Ob as(rec & a & b & u & sh & q & At & K & X & Y & Time & Ma & Fb);unfold Ya in M,Fm,Ma,Fb.
change(FLOOKUP(locals s)YbeN=Some(ValWord scratch))in M;change(FLOOKUP(locals s)YaZX=Some(ValWord frame))in Fm.
rewrite M in Ma;injection Ma as <-;rewrite Fm in Fb;injection Fb as <-;exists rec,u,sh,q;auto 7.
Qed.
End Q7Q.

Module Qcz.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QaC QY.
Import Q7Q QbD Qam.
Definition finish_body:=Yh guestFn_finish_child.
Inductive phase:=unseen|finish_entry|record_bound.
Definition Yb1b f:=if bool_decide(f=strlit "finish_child")then finish_entry else unseen.
Definition Ycx1 k sh(e:exp 64):=match sh,e with One,Var Global g=>bool_decide(k=strlit "rec" /\g=strlit "cur_cont")|_,_=>false end.
Definition advance phase k sh e:=match phase with
|finish_entry=>if Ycx1 k sh e then record_bound else unseen
|record_bound=>if bool_decide(k<>strlit "rec")then record_bound else unseen|unseen=>unseen end.
Definition inspected k(_:shape)e:=read_step k One e YaZX 56.
Fixpoint checked_at phase(p:prog 64):=match p with
|Dec k sh e q=>(if inspected k sh e then match phase with record_bound=>true|_=>false end else true) &&checked_at(advance phase k sh e)q
|Seq a b|If _ a b=>checked_at unseen a &&checked_at unseen b
|While _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q))))_ _=>checked_at unseen q
|_=>true end.
Definition YfCb(d:funname*(list(varname*shape)*(prog 64*shape))):=checked_at(Yb1b(fst d))(fst(snd(snd d))).
Example finish_only_source:forallb YfCb(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example finish_decl:FLOOKUP Yi(strlit "finish_child")=Some([],(finish_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi evaluate finish_body.
Lemma Yh0B rows f ps b rt:
FLOOKUP(FUPDATE_LIST FEMPTY rows)f=Some(ps,(b,rt)) ->
forallb YfCb rows=true ->checked_at(Yb1b f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _))Check _ Found).
Qed.
Local Transparent Yi.
Lemma Yfzy {F} (s:state 64 F)f args b ls sh:code s=Yi ->
QJ.entry_call s f args b ls sh ->checked_at(Yb1b f)b=true.
Proof.
intros C(vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(Yh0B(functions guestAst)f ps q rt D finish_only_source).
Qed.
Local Opaque Yi.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|finish_entry=>reached root start finish_body s
|record_bound=>exists entry rec,reached root start finish_body entry /\memory s=memory entry /\clock s=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\Ya s(strlit "rec")rec end.
Lemma YfzA(s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->
reached root start b(set_locals ls(dec_clock s)) ->observed(Yb1b f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & _ & L & _)Site;unfold Yb1b;destruct(bool_decide _)eqn:Is;[apply bool_decide_spec in Is;subst f|exact I].
pose proof(Yai _ _ _ _ _ _ _ _ _ C finish_decl L)as ->;exact Site.
Qed.
Lemma Ykx9 k sh e:Ycx1 k sh e=true ->k=strlit "rec" /\sh=One /\e=Var Global(strlit "cur_cont").
Proof. unfold Ycx1;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H;intuition congruence. Qed.
Lemma YhyQ phase k sh e(s:state 64 F)v:eval s e=Some v ->sh=shape_of v ->observed phase s ->observed(advance phase k sh e)(set_var k v s).
Proof.
intros V Sh Old;destruct phase;[exact I| |].
- cbn[advance];destruct(Ycx1 k sh e)eqn:R;[|exact I];destruct(Ykx9 _ _ _ R)as(-> & -> & ->);destruct(Ye4 v(eq_sym Sh))as(w & ->).
exists s,w;split;[exact Old|split;[reflexivity|split;[reflexivity|split;[exact V|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn[advance];destruct(bool_decide _)eqn:K;[apply bool_decide_spec in K|exact I];destruct Old as(entry & rec & At & Mem & Time & Cur & W).
exists entry,rec;split;[exact At|split;[exact Mem|split;[exact Time|split;[exact Cur|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
Qed.
Theorem reached_phase p s:code start=Yi ->reached root start p s ->exists phase,checked_at phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(mode & Q & Obs);pose proof(YN _ _ C _ _ Site)as Code;pose proof(reached_child _ _ _ _ _ _ Site H)as At;destruct H;cbn[checked_at]in Q.
+ exists(advance mode x sh e);apply andb_true_iff in Q;split;[tauto|eapply YhyQ;eassumption].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+ exists(Yb1b f);exact(conj(Yfzy _ _ _ _ _ _ Code H)(YfzA _ _ _ _ _ _ Code H At)).
+ exists(Yb1b f);exact(conj(Yfzy _ _ _ _ _ _ Code H)(YfzA _ _ _ _ _ _ Code H At)).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
Qed.
End Reach.
Theorem YiKT {F} (start capture:state 64 F)rec sh q:
code start=Yi ->reached QG.entry_call start(Dec YaZX sh(Yc4n 56)q)capture ->
Ya capture(strlit "rec")rec ->exists entry,reached QG.entry_call start finish_body entry /\
clock capture=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\memory capture=memory entry.
Proof.
intros C At K;destruct(reached_phase start _ _ C At)as(mode & Q & Obs);cbn[checked_at]in Q;apply andb_true_iff in Q as(OK & _).
destruct mode;try discriminate OK;destruct Obs as(entry & r & R & Mem & Time & Cur & W).
unfold Ya in W,K;rewrite K in W;injection W as <-;exists entry;auto.
Qed.
Theorem YiKU {F} (start s:state 64 F)scratch frame:code start=Yi ->
reached QG.entry_call start(Y0g(strlit "scratch_release")(Yabx continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists entry rec,reached QG.entry_call start finish_body entry /\clock s<=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\
Yj entry rec 48=panSem.Word scratch /\Yj entry rec 56=panSem.Word frame.
Proof.
intros C Site Values;destruct(Yh8A _ _ _ _ C Site Values)as(rec & cap & sh & q & At & Before & K & X & Y).
destruct(YiKT _ _ _ _ _ C At K)as(entry & R & Time & Cur & Mem).
exists entry,rec;split;[exact R|split;[lia|split;[exact Cur|unfold Yj in *;rewrite <-Mem;auto]]].
Qed.
End Qcz.

Module Qeh.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QaC QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Definition finish_header(p:prog 64):=match p with Dec k sh e _=>Ycx1 k sh e|_=>false end.
Definition YjYR f:=negb(bool_decide(f=strlit "finish_child")).
Definition outside_driver:=excludes_site finish_header YjYR.
Definition Yavm:=Yh guestFn_run_frames.








Local Opaque guestAst.
End Qeh.

Module QcR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Definition YiPJ(p:prog 64):=match p with
|Dec k _ _(Seq(While _(Dec d _ _ _))_)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")
|_=>false end.
Definition YclA(f:funname):=bool_decide(f=strlit "run_frames").
Definition YcUO(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>YclA f|_=>false end.
Definition Yavg(f:funname)(p:prog 64):=match p with Call(Some(None,None))name[]=>bool_decide(name=f)|_=>false end.
Definition Ye2d(p:prog 64):=match p with panLang.Return(Var Local k)=>bool_decide(k=strlit "child")|_=>false end.
Definition YcHV(p:prog 64):=match p with Seq a b=>Yavg(strlit "run_frames")a &&Ye2d b|_=>false end.
Definition Yae8(p:prog 64):=match p with Seq a b=>Yavg(strlit "frame_start")a &&YcHV b|_=>false end.
Definition Yl2 {A:Type}(_:A):=false.
Definition YAm mark parent call:=
forallb(YqF mark call)(functions guestAst)=true /\
forallb(YaE(YhI mark parent)(fun _=>true))(functions guestAst)=true.
Example driver_origins_checked:YAm YiPJ Yl2 YclA /\
YAm YcUO YcHV Yl2 /\ YAm YcHV Yae8 Yl2.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YaNA f p:Yavg f p=true ->p=Call(Some(None,None))f[].
Proof.
unfold Yavg;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma YkR7 p:Ye2d p=true ->p=panLang.Return(Var Local(strlit "child")).
Proof.
unfold Ye2d;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma YcOZ p:YcHV p=true ->p=YDi.
Proof. destruct p;try discriminate;cbn[YcHV];rewrite andb_true_iff;intros(A & B);rewrite(YaNA _ _ A),(YkR7 _ B);reflexivity. Qed.
Lemma Ybzv p:Yae8 p=true ->p=Ycq.
Proof. destruct p;try discriminate;cbn[Yae8];rewrite andb_true_iff;intros(A & B);rewrite(YaNA _ _ A),(YcOZ _ B);reflexivity. Qed.
Local Opaque guestAst Yi evaluate.
End QcR.

Module QhL.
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
Import Qcl QfD QbU Qak QY QN QT.
Open Scope N_scope.
Definition Ytn:prog 64:=Store(Yfl(strlit "cur_cont")24)(Var Local(strlit "snapshot")).
Example snapshot_cut_shape:Ye9j=Seq Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot") [] (Seq Ytn Skip)).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YSD {F} (s t:state 64 F)rec:
code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Ye9j,s)=(None,t) ->
globals t=globals s /\forall addr,addr<>(rec+n2w 24)%w ->memory t addr=memory s addr.
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_locals dec_clock globals]in E.
change(globals(dec_clock s))with(globals s)in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[v|]eqn:V;[|discriminate E].
destruct(_<=?_)eqn:Size;[|discriminate E].
destruct(_ && _)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as[Shape _];apply bool_decide_spec in Shape;destruct v as[atom|fields|nm fields];try discriminate Shape.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Ytn)in E.
cbn[Ytn evaluate_body]in E.
match type of E with context[eval ?u(Yfl _ _)]=>rewrite(Ydy u _ _ 24 Cur)in E end.
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;injection E as <-.
split;[reflexivity|intros addr Sep];apply(YBi addr(rec+n2w 24)%w[atom] (memaddrs s) (memory s)m);[split;[exact Sep|exact I]|exact Store].
Qed.

Import QaB QZ Qbu Qci QaM QaQ Qag.
End QhL.

Module QhG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak QbD Qaf QU.
Definition YaK7:prog 64:=Seq Ytn Ycq.
Definition Yaec:prog 64:=DecCall(strlit "snapshot")One(strlit "state_snapshot")[]YaK7.
Example root_prepare_tail_shape:prepared=Seq panLang.Skip Yaec.
Proof. reflexivity. Qed.
Definition Ygdg(e:exp 64):=match e with Op Add[Var Global k;Const w]=>bool_decide(k=strlit "cur_cont") &&bool_decide(w=n2w 24)|_=>false end.
Definition Ygdh(e:exp 64):=match e with Var Local k=>bool_decide(k=strlit "snapshot")|_=>false end.
Definition YeB7(p:prog 64):=match p with panLang.Store a e=>Ygdg a &&Ygdh e|_=>false end.
Definition YcIN(p:prog 64):=match p with Seq a b=>YeB7 a &&Yae8 b|_=>false end.
Definition Yc92(p:prog 64):=match p with DecCall k One f[]b=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&YcIN b|_=>false end.
Definition Yabf(p:prog 64):=match p with Seq panLang.Skip b=>Yc92 b|_=>false end.
Example snapshot_origins:YAm Yae8 YcIN Yl2 /\
YAm YcIN Yc92 Yl2 /\YAm Yc92 Yabf Yl2.
Proof. vm_compute;repeat split;reflexivity. Qed.
Ltac solve_mark_match H:=repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
Lemma YlfI p:YeB7 p=true ->p=Ytn.
Proof.
destruct p;try discriminate;cbn[YeB7];rewrite andb_true_iff;intros(A & B).
unfold Ygdg in A;solve_mark_match A;apply andb_true_iff in A as(K & W);apply bool_decide_spec in K,W;subst.
unfold Ygdh in B;solve_mark_match B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma YbUx p:YcIN p=true ->p=YaK7.
Proof. destruct p;try discriminate;cbn[YcIN];rewrite andb_true_iff;intros(A & B);rewrite(YlfI _ A),(Ybzv _ B);reflexivity. Qed.
Lemma Ycbe p:Yc92 p=true ->p=Yaec.
Proof.
intro H;unfold Yc92 in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K & N) & B).
apply bool_decide_spec in K,N;subst;rewrite(YbUx _ B);reflexivity.
Qed.
Lemma YdM8 p:Yabf p=true ->p=prepared.
Proof. intro H;unfold Yabf in H;solve_mark_match H;rewrite(Ycbe _ H);reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
End QhG.

Module QaU.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax Qao.

Import Qch.
Section catalogue.
Variable selected:prog 64->bool.
Fixpoint collect_sites(p:prog 64):list(prog 64):=
(if selected p then[p]else[]) ++match p with
|Seq a b|If _ a b=>collect_sites a++collect_sites b
|While _ a|Dec _ _ _ a|DecCall _ _ _ _ a|Call(Some(_,Some(_,(_,a))))_ _=>collect_sites a
|_=>[]end.
Definition Ya23(d:funname*(list(varname*shape)*(prog 64*shape))):=collect_sites(fst(snd(snd d))).
Definition YeS root:=collect_sites root++List.flat_map Ya23(functions guestAst).
Lemma YhTT fs f args p rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(args,(p,rt)) ->
forall q,List.In q(collect_sites p) ->List.In q(List.flat_map Ya23 fs).
Proof.
intros D q I;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply in_flat_map;exists(f,(args,(p,rt)));split;assumption.
Qed.
Lemma Yf40 f args p rt:FLOOKUP Yi f=Some(args,(p,rt)) ->
forall q,List.In q(collect_sites p) ->List.In q(List.flat_map Ya23(functions guestAst)).
Proof. exact(YhTT(functions guestAst)f args p rt). Qed.
Local Opaque guestAst Yi.
Lemma YhUc {F} root(s:state 64 F)f xs p ls rt:
code s=Yi ->entry_call s f xs p ls rt ->
forall q,List.In q(collect_sites p) ->List.In q(YeS root).
Proof.
intros C(vs & _ & L & _)q I;unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[params[b sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];apply in_or_app;right;exact(Yf40 _ _ _ _ D q I).
Qed.
Lemma YktF {F} root(start s:state 64 F)p:code start=Yi ->reached root start p s ->
forall q,List.In q(collect_sites p) ->List.In q(YeS root).
Proof.
intros Code R;induction R as[|a u b v At IH Edge].
- intros;apply in_or_app;auto.
- pose proof(YN _ _ Code _ _ At)as Cu;destruct Edge;intros q0 I.
all:try solve[eapply YhUc;[exact Cu|eassumption|exact I]].
all:try solve[exact(IH q0 I)].
all:apply IH;cbn[collect_sites];apply in_or_app;right;try assumption.
all:try solve[apply in_or_app;auto].
destruct(negb _)in I;apply in_or_app;auto.
Qed.
Theorem Yc9 {F} root(start s:state 64 F)p:code start=Yi ->reached root start p s ->
selected p=true ->List.In p(YeS root).
Proof.
intros C R S;apply(YktF root start s p C R);destruct p;cbn[collect_sites];apply in_or_app;left;rewrite S;left;reflexivity.
Qed.
End catalogue.
End QaU.

Module Qh2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QRB QqF Qb1k QN QT QhQ.
Import Ast.

Import QWV QaC QaP.
Import Q6m QcSH.
Import Qf2 QcE QboB QZ.
Lemma Ybvo {F} g b:(forall(s t:state 64 F)r,evaluate(b,s)=(r,t) ->Yaw8 r) ->
forall(s t:state 64 F)r,evaluate(While g b,s)=(r,t) ->Yaw8 r.
Proof.
intros Body s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try solve[injection E as <- _;exact Logic.I].
destruct(negb _)in E;[|injection E as <- _;exact Logic.I];destruct(clock s=?0)eqn:Clock;[injection E as <- _;exact Logic.I|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(b,dec_clock s))as[[o|]u]eqn:Step.
- pose proof(Body _ _ _ Step)as Flow;destruct o;try contradiction;injection E as <- _;exact Logic.I.
- pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[dec_clock set_clock clock]in Used;exact(IH(clock u)ltac:(lia)u eq_refl t r E).
Qed.
Fixpoint ordinary_or_raise(p:prog 64) : bool :=
match p with While _ q | Dec _ _ _ q | DecCall _ _ _ _ q=>ordinary_or_raise q
| Seq x y | If _ x y=>ordinary_or_raise x && ordinary_or_raise y
| panLang.Call(Some(_,None))_ _|panLang.Skip|Raise _ _=>true
| _=>ordinary_code p end.
Lemma Ywh {F} p : ordinary_or_raise p=true -> forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> Yaw8 r.
Proof.
induction p;cbn[ordinary_or_raise];intros H st t r E;try solve[exact(Yaod _ H _ _ _ E)|discriminate H].
all: try solve[eapply(Ybvo _ _(IHp H));exact E].
all: rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as <- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
destruct(negb _);[injection E as <- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as <- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
destruct(_ && _)%bool;[|injection E as <- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- _;exact Logic.I];destruct(_ && _)%bool;injection E as <- _;exact Logic.I.
Qed.
Definition YPr:exp 64:=RField 1(Var Local(strlit "lst")).
Definition Ya5T:=Cmp Lower(Var Local(strlit "i"))YPr.


Local Opaque evaluate.
Definition YcOd {F} name key(s:state 64 F):=1+match eval s(Yv name key)with
|Some(Val(Word w))=>Ywx w 16|_=>0 end.
Lemma Yh7A {F} name key b(s t:state 64 F)i count:
framed name b=true ->nested_stride key b=Some 1 ->ordinary_or_raise b=true ->
@YbIz F name key b ->mapped s ->Ya s key i ->
eval s(RField 1(Var Local name))=Some(ValWord count) ->evaluate(While(Cmp asm.Lower(Var Local key)(RField 1(Var Local name)))b,s)=(None,t) ->
w2n count<=w2n i+(YcOd name key s).
Proof.
intros Frame Inc Fall Inside;remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i -> M I Count E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s(Cmp asm.Lower(Var Local key)(RField 1(Var Local name)))=Some(ValWord(if w2n i <? w2n count then n2w 1 else n2w 0))).
{ cbn[eval];rewrite I;fold(eval s(RField 1(Var Local name)));rewrite Count;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite G in E;destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Done];[|lia].
destruct(clock s=?0)eqn:Zero;[discriminate E|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,dec_clock s))as[o u]eqn:Step.
pose proof(Ywh _ Fall _ _ _ Step)as Ordinary.
destruct o as[res|];[destruct res;try contradiction;discriminate E|].
destruct(Inside(dec_clock s)u M Step)as(w & Addr & Room).
destruct(Yhga(dec_clock s)_ _ _ _ I Addr)as(p & Base & ->).
pose proof(YhS _ _ _ Inc(dec_clock s)i I)as Next;rewrite Step in Next.
pose proof(Yhge _ _ _ _ _ Frame Step Logic.I)as Same.
assert(Cu:eval u(RField 1(Var Local name))=Some(ValWord count))by
(cbn[eval]in Count |- *;rewrite(Ybl _ _ Frame _ _ _ Step Logic.I);exact Count).
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock dec_clock set_clock]in Used.
pose proof(IH(clock u)ltac:(lia)u t(i+n2w 1)%w eq_refl(YP _ _ _ _ Step M)Next Cu E)as Rest.
assert(Delta:(YcOd name key u)<(YcOd name key s)).
{ unfold YcOd;rewrite(Yd1i u _ _ _ _ ltac:(rewrite Same;exact Base)Next),Yans.
unfold dec_clock in Addr;rewrite eval_set_clock in Addr;rewrite Addr;cbn[ValWord];apply N.add_lt_mono_l,Y9M;[split;reflexivity || discriminate|exact Room]. }
rewrite Yq in Rest by(pose proof(w2n_lt count);lia);lia.
Qed.



Import QaM Qam Qa8 QJ Qaa Qbl QaX QdQ QaB Qhj Qav.




Definition Ya3C:prog 64:=panLang.Return(panLang.RStruct[Var Local(strlit "recs");YPr]).
End Qh2.

Module QqR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qh2 QnH.
Definition YdSx(key:mlstring) (e:exp 64):option(word 64):=match e with
|Op Add[Var Local name;Const w]=>if bool_decide(name=key)then Some w else None | _=>None end.
Definition Ye8e(e:exp 64):=match e with Const _|Op _ _|panLang.Shift _ _ _|panLang.Load One _=>true|_=>false end.
Definition YddG(keys:list mlstring)(e:exp 64):=match e with Var Local k=>existsb(fun n=>bool_decide(n=k))keys|_=>Ye8e e end.
Definition word_locals {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Fixpoint local_slot_check key offsets(keys:list mlstring) (p:prog 64):bool:=match p with
|panLang.Skip|panLang.Return _=>true
|Dec k _ e q=>bool_decide(k<>key)&&YddG keys e&&local_slot_check key offsets(k::keys)q
|Assign Local k e=>bool_decide(k<>key)&&YddG keys e
|Store a v=>match YdSx key a with Some w=>existsb(fun i=>bool_decide(w=n2w i))offsets && YddG keys v |None=>false end
|While _ b=>ordinary_or_raise b && local_slot_check key offsets keys b
|If _ a b|Seq a b=>local_slot_check key offsets keys a && local_slot_check key offsets keys b
|_=>false end.
Definition YaSS key offsets:=local_slot_check key offsets[].
Lemma Ye8f {F} (s:state 64 F)e v:Ye8e e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn[Ye8e];try discriminate.
- intros _[= <-];eauto.
- destruct s0;try discriminate;intros _ V;exact(Yhm s _ _ V).
- intros _ V;eapply Yxb;exact V.
- intros _ V;exact(YbyA(panLang.Shift s0 e1 e2)s v eq_refl V).
Qed.
Lemma Yd3i {F} keys(s:state 64 F)e v:word_locals keys s ->YddG keys e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;destruct e;try(apply Ye8f);destruct v0;[|apply Ye8f].
cbn[YddG];intros H V;apply existsb_exists in H as(k & I & Eq);apply bool_decide_spec in Eq;subst.
destruct(Env _ I)as(w & P);change(FLOOKUP(locals s)m=Some v)in V;unfold Ya in P;exists w;congruence.
Qed.
Lemma Ycd5 {F} keys(s:state 64 F)k w:word_locals keys s ->word_locals(k::keys)(set_var k(ValWord w)s).
Proof.
intros Env x[<-|I];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;eauto.
Qed.
Lemma YlQY {F} keys(s t:state 64 F)k:word_locals keys s ->word_locals(k::keys)t ->word_locals keys(YcP s t k).
Proof.
intros Before After x I;destruct(decide(k=x))as[->|D].
- destruct(Before x I)as(w & W);exists w;unfold Ya,YcP;cbn[set_locals locals];unfold res_var;rewrite W,FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(After x(or_intror I))as(w & W);exists w;eapply YcI;eassumption.
Qed.
Lemma YkLP {F} (s:state 64 F)key ptr a w:
YdSx key a=Some w ->Ya s key ptr ->eval s a=Some(ValWord(ptr+w)%w).
Proof.
intros A P;unfold YdSx in A.
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>
destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|
match type of A with context[match ?x with _=>_ end]=>destruct x end].
injection A as ->;exact(Ybc s key ptr w P).
Qed.
Definition finishes {a} (r:option(result a)):=r=None \/exists v,r=Some(panSem.Return v).
Lemma Yjww {F} key offsets p:forall keys,
local_slot_check key offsets keys p=true ->forall(s t:state 64 F)r ptr addr,
Ya s key ptr ->word_locals keys s ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->
finishes r ->evaluate(p,s)=(r,t) ->(r=None ->Ya t key ptr /\word_locals keys t) /\ memory t addr=memory s addr.
Proof.
induction p;cbn[local_slot_check];intros keys Check;try discriminate Check;intros s0 t r ptr addr P Env Sep OK Run.
- rewrite evaluate_eqn in Run;injection Run as <- <-;auto.
- apply Bool.andb_true_iff in Check as(Both & Q);apply Bool.andb_true_iff in Both as(Key & Sc);apply bool_decide_spec in Key.
destruct OK as[->|(value & ->)].
+ destruct(YdH _ _ _ _ _ _ Run)as(val & u & V & E & ->).
destruct(Yd3i _ _ _ _ Env Sc V)as(w & ->).
assert(K:Ya(set_var m(ValWord w)s0)key ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(IHp _ Q _ _ _ _ _ K(Ycd5 _ _ _ _ Env)Sep(or_introl eq_refl)E)as(B & Mem);destruct(B eq_refl)as(Ptr & En).
split;[intro;split;[apply YcI;assumption|apply YlQY;assumption]|exact Mem].
+ destruct(returned_decl _ _ _ _ _ _ _ Run)as(val & u & V & E & ->).
destruct(Yd3i _ _ _ _ Env Sc V)as(w & ->).
assert(K:Ya(set_var m(ValWord w)s0)key ptr)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(IHp _ Q _ _ _ _ _ K(Ycd5 _ _ _ _ Env)Sep(or_intror(ex_intro _ _ eq_refl))E)as(_ & Mem);split;[discriminate|exact Mem].
- destruct v;try discriminate Check;apply Bool.andb_true_iff in Check as(Key & Sc);apply bool_decide_spec in Key.
destruct OK as[->|(value & ->)];[|pose proof(Yaod(Assign Local m e)eq_refl _ _ _ Run);contradiction].
destruct(YcU _ _ _ _ Run)as(val & V & ->);destruct(Yd3i _ _ _ _ Env Sc V)as(w & ->).
split;[intro;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P|intros x I;apply(Ycd5 _ _ m w Env x(or_intror I))]|reflexivity].
- destruct(YdSx key e)as[w|]eqn:D;try discriminate Check;apply Bool.andb_true_iff in Check as(I & Scalar).
apply existsb_exists in I as(i & In & Q);apply bool_decide_spec in Q;subst w.
destruct OK as[->|(value & ->)];[|pose proof(Yaod(Store e e0)eq_refl _ _ _ Run);contradiction].
destruct(Yuk _ _ _ _ Run)as(val & V);destruct(Yd3i _ _ _ _ Env Scalar V)as(value & ->).
destruct(YbE _ _ _ _ _ _(YkLP _ _ _ _ _ D P)V Run)as(_ & _ & Keep).
split;[intro;unfold word_locals,Ya in *;rewrite(proj1(Ybi _ _ _ _ Run));auto|apply Keep,Sep,In].
- apply Bool.andb_true_iff in Check as(A & B);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s0))as[[value|]u]eqn:L.
+ injection Run as <- <-;exact(IHp1 _ A _ _ _ _ _ P Env Sep OK L).
+ destruct(IHp1 _ A _ _ _ _ _ P Env Sep(or_introl eq_refl)L)as(U & Mem);destruct(U eq_refl)as(Up & Ue).
destruct(IHp2 _ B _ _ _ _ _ Up Ue Sep OK Run)as(Ptr & Cell);split;[exact Ptr|congruence].
- apply Bool.andb_true_iff in Check as(A & B);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s0 e)as[[[w]| |]|];try solve[injection Run as <- <-;auto].
destruct(negb _);[exact(IHp1 _ A _ _ _ _ _ P Env Sep OK Run)|exact(IHp2 _ B _ _ _ _ _ P Env Sep OK Run)].
- apply Bool.andb_true_iff in Check as(Flow & Ch).
remember(clock s0)as ticks eqn:Rank;revert s0 t P Env Run Rank.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s0 t P Env Run ->;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s0 e)as[[[w]| |]|];try solve[injection Run as <- <-;split;[discriminate|reflexivity]].
destruct(negb _)in Run;[|injection Run as <- <-;auto].
destruct(clock s0=?0)eqn:Cl;[injection Run as <- <-;split;[discriminate|reflexivity]|apply N.eqb_neq in Cl].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s0))as[[res|]u]eqn:Body.
+ pose proof(Ywh p Flow _ _ _ Body)as Exit.
destruct res;try contradiction;injection Run as <- <-;destruct OK as[Bad|[rv Bad]];discriminate Bad.
+ destruct(IHp keys Ch(dec_clock s0)u None ptr addr P Env Sep(or_introl eq_refl)Body)as(B & Mem).
destruct(B eq_refl)as(Pu & En);pose proof(evaluate_clock _ _ _ _ Body)as Used;cbn[clock set_clock dec_clock]in Used.
destruct(IH(clock u)ltac:(lia)u t Pu En Run eq_refl)as(K & M);split;[exact K|exact(eq_trans M Mem)].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s0 e);[destruct(_<=?_)|];injection Run as <- <-;split;auto;discriminate.
Qed.
Lemma YaId {F} key offsets p:
YaSS key offsets p=true ->forall(s t:state 64 F)r ptr addr,
Ya s key ptr ->(forall i,List.In i offsets ->addr<>(ptr+n2w i)%w) ->
finishes r ->evaluate(p,s)=(r,t) ->(r=None ->Ya t key ptr) /\ memory t addr=memory s addr.
Proof.
intros Q s t r ptr addr P Sep OK Run.
destruct(Yjww key offsets p[]Q s t r ptr addr P ltac:(intros x[])Sep OK Run)as(B & Mem).
split;[intro E;exact(proj1(B E))|exact Mem].
Qed.
End QqR.

Module Ql8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QqR Qag Qat Qav Qa8 Qc2.
Definition Yku:=match Yh guestFn_process_message_call with
|Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition YbOp:list(N*N):=[(0,64);(32,160);(40,120);(48,128);(56,72);(64,184)].
Fixpoint skip_copies n(p:prog 64):=match n,p with S k,Seq _ q=>skip_copies k q|_,_=>p end.
Definition YcG9:=skip_copies 6 Yku.
Definition Ya8A:=match YcG9 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Ya8y i:=panLang.Load One(increment(strlit "frame")(n2w i)).
Fixpoint copy_fields(rows:list(N*N))(q:prog 64):=match rows with
|[]=>q |(dst,src)::tl=>Seq(Store(increment(strlit "out")(n2w dst))(Ya8y src))(copy_fields tl q)end.
Example result_shape:Yku=copy_fields YbOp YcG9 /\
YcG9=DecCall(strlit "fsg")One(strlit "frame_state_gas_used")[Var Local(strlit "frame")]Ya8A /\
YaSS(strlit "out")[72;16;24;8;80;88]Ya8A=true.
Proof. vm_compute;auto. Qed.

Lemma YeDK {F} (s:state 64 F)frame i v w:
Ya s(strlit "frame")frame ->Yj s frame i=panSem.Word w ->
eval s(Ya8y i)=Some v ->v=ValWord w.
Proof.
intros P Cell;unfold Ya8y;cbn[eval];rewrite(Ybc s _ _ _ P);
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold Yj in Cell;rewrite Cell;intros[= <-];reflexivity|discriminate].
Qed.




Import Qam QaM QJ Qac.
End Ql8.

Module QZx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QqR Qag Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Definition YeIt:=copy_fields[(80,208);(88,224)] (panLang.Return(Var Local(strlit "out"))).


Lemma YfHn {F} (s t:state 64 F)di si tail out frame value ret:
Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yj s frame si=panSem.Word value ->
evaluate(copy_fields[(di,si)]tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\Yj u out di=panSem.Word value /\
forall addr,addr<>(out+n2w di)%w ->memory u addr=memory s addr.
Proof.
intros O Frame Cell R;destruct(YcM _ _ _ _ _ _ R)as(u & Store & Tail).
destruct(Yuk _ _ _ _ Store)as(v & Read);pose proof(YeDK s frame si v value Frame Cell Read)as ->.
destruct(YbE _ _ _ _ _ _(Ybc s _ out(n2w di)O)Read Store)as(_ & V & Keep).
exists u;exact(conj Tail(conj(proj1(Ybi _ _ _ _ Store))(conj V Keep))).
Qed.
Theorem Ykkg {F} (s t:state 64 F)out frame scratch saved ret:
Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->
Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->YU8 scratch saved ->
evaluate(YeIt,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out /\Yj t out 80=panSem.Word scratch /\
exists published,Yj t out 88=panSem.Word published /\YU8 scratch published.
Proof.
intros O Frame S Fm Align Safe Run.
destruct(YfHn s t 80 208 _ out frame scratch ret O Frame S Run)as(u & Tail & L & SS & Keep).
assert(U:Ya u(strlit "out")out)by(unfold Ya;rewrite L;exact O).
assert(B:Ya u(strlit "frame")frame)by(unfold Ya;rewrite L;exact Frame).
assert(V:exists word,Yj u frame 224=panSem.Word word /\YU8 scratch word).
{ destruct(decide((frame+n2w 224)%w=(out+n2w 80)%w))as[E|D].
- exists scratch;split;[unfold Yj;rewrite E;exact SS|].
destruct Safe as(Lo & Hi & _);unfold YU8;repeat split;try assumption;lia.
- exists saved;unfold Yj;rewrite Keep by exact D;auto. }
destruct V as(word & Cell & Valid).
destruct(YfHn u t 88 224 _ out frame word ret U B Cell Tail)as(last & End & Loc & Mem & Rest).
change(evaluate(panLang.Return(Var Local(strlit "out")),last)=(Some(panSem.Return ret),t))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Loc,U in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
split;[reflexivity|split;[|exists word;exact(conj Mem Valid)]];change(memory last(out+n2w 80)%w=panSem.Word scratch).
rewrite Rest;[exact SS|intro Eq;pose proof(proj1(Ydg out 80 88 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate].
Qed.
End QZx.

Module QZJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qag Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Definition Ycgo:=match Ya8A with Seq a(Seq b _) =>Seq a b|_=>panLang.Skip end.
Example mark_prefix_checked:all_returns(fun _=>false)Ycgo=true /\YaSS(strlit "out")[72;16;24;8]Ycgo=true /\
framed(strlit "frame")Ycgo=true /\framed(strlit "out")Ycgo=true.
Proof. vm_compute;auto. Qed.
Lemma YjX0 {F} (s t:state 64 F)ret:evaluate(Ya8A,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(Ycgo,s)=(None,u) /\ evaluate(YeIt,u)=(Some(panSem.Return ret),t).
Proof.
destruct mark_prefix_checked as(Flow & _);unfold Ycgo in Flow.
lazymatch eval hnf in Ya8A with Seq ?a(Seq ?b ?q)=>
change(all_returns(fun _=>false)(Seq a b)=true)in Flow;cbn[all_returns]in Flow;apply andb_true_iff in Flow as[Fa Fb];
intro E;change(evaluate(Seq a(Seq b YeIt),s)=(Some(panSem.Return ret),t))in E;
destruct(Ydl a _ s t ret(YK8(fun _=>false)(fun _=>False)ltac:(intros;discriminate)a Fa)E)as(v & A & Last);
destruct(Ydl b _ v t ret(YK8(fun _=>false)(fun _=>False)ltac:(intros;discriminate)b Fb)Last)as(u & B & Tail);
exists u;split;[change(evaluate(Seq a b,s)=(None,u));rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B|exact Tail]end.
Qed.
Lemma YlqM {F} (s t:state 64 F)out frame scratch saved ret:
Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->
Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->YU8 scratch saved ->
evaluate(Ya8A,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out /\Yj t out 80=panSem.Word scratch /\
exists published,Yj t out 88=panSem.Word published /\YU8 scratch published.
Proof.
intros O Fm V M Sep Align Order Run;destruct(YjX0 _ _ _ Run)as(u & Prefix & End).
destruct mark_prefix_checked as(_ & Foot & Frame & Out).
assert(Keep:forall i,List.In i[208;224] ->Yj u frame i=Yj s frame i).
{ intros i In;exact(proj2(YaId _ _ _ Foot s u None out _ O(fun j J=>Sep i j In J) (or_introl eq_refl)Prefix)). }
apply(Ykkg u t out frame scratch saved ret).
- unfold Ya;rewrite(Ybl _ _ Out _ _ _ Prefix I);exact O.
- unfold Ya;rewrite(Ybl _ _ Frame _ _ _ Prefix I);exact Fm.
- rewrite Keep by(left;reflexivity);exact V.
- rewrite Keep by(right;left;reflexivity);exact M.
- exact Align.
- exact Order.
- exact End.
Qed.
End QZJ.

Module Qbt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QqR Qag Qat Qav Qa8 Qc2.
Import extra.
Import option.
Import Qfb Ql8 QaQ QaM Qe7 Qa8 QJ Qam Qay QaH QdG Qbu QG9 Qfe Qaa QQ.
Definition Ybe:=Yh guestFn_process_message_call.
Definition route_mark(p:prog 64):=match p with Seq(If _ _ _)_=>true|_=>false end.
Definition YdI:=match prefix_target route_mark[]Ybe with Some q=>q|_=>panLang.Skip end.
Definition YKa:=match YdI with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition create_branch:=match YdI with Seq(If _ p _)_=>p|_=>panLang.Skip end.
Definition YII:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_message")[Var Local(strlit "msg")].
Example Ytt:prefix_target route_mark[]Ybe=Some YdI /\
YdI=Seq(If YKa create_branch YII)Yku.
Proof. split;reflexivity. Qed.

Lemma YbxU {F} (s t:state 64 F)rv:evaluate(Yku,s)=(Some(panSem.Return rv),t) ->
exists out frame,Ya s(strlit "out")out /\Ya s(strlit "frame")frame.
Proof.
intros Run;destruct(YcM _ _ _ _ _ _ Run)as(u & W & _).
rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
lazymatch type of W with context[eval s ?a]=>change a with(increment(strlit "out")(n2w 0))in W end.
destruct(eval s(increment(strlit "out")(n2w 0)))as[[[a]| |]|]eqn:A;try discriminate W.
change(eval s(Op Add[Var Local(strlit "out");Const(n2w 0)])=Some(ValWord a))in A.
destruct(Qfb.YDM _ _ _ _ A)as(out & _ & O & _).
lazymatch type of W with context[eval s ?e]=>change e with(Ya8y 64)in W end.
destruct(eval s(Ya8y 64))eqn:V;[|discriminate W].
unfold Ya8y in V;cbn[eval]in V;destruct(eval s(increment(strlit "frame")(n2w 64)))as[[[f]| |]|]eqn:Fr;try discriminate V.
destruct(Qfb.YDM _ _ _ _ Fr)as(frame & _ & Fm & _).
exists out,frame;auto.
Qed.






Import ProtectedGlobal Qa2.
Lemma YeSs {F} key allow(Env:@global_env key F allow)mark target(u:state 64 F)p s:
caller_path mark target u p s ->code s=Yi ->globals_check key allow(before_mark mark p)=true ->
FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intro Path;induction Path as[Hit|k sh e q s v Off V Shape Path IH|a b s mid Off Run Path IH|k sh f args q s pc ls rt v mid Off Call Run Sh Rt Path IH];intros C Check.
- reflexivity.
- cbn[before_mark]in Check;rewrite Off in Check;exact(IH C Check).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(A & B).
rewrite(IH(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)B);exact(globals_check_sound key _ Env _ A s mid None C Run).
- cbn[before_mark]in Check;rewrite Off in Check;apply Bool.andb_true_iff in Check as(A & B).
destruct Call as(vs & _ & Look & _);rewrite C in Look.
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
rewrite(IH Cm B);exact(Env f A vs pc ls rt Look(set_locals ls(dec_clock s))mid _ C Run).
Qed.


Local Opaque Yku.



Import Qbl QHs Qb6 Qdn.
Definition Yhr6:=before_mark route_mark Ybe.
Definition YhAK:=Ybsd YI 3(Yh guestFn_alloc).
Definition wrapper_callees name:=if bool_decide(name=strlit "alloc")then YhAK else None.
Definition prefix_cap:=match scan_site_quote wrapper_callees Yhr6 with Some k=>k|None=>0 end.
Example prefix_price:scan_site_quote wrapper_callees Yhr6=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
End Qbt.

Module QyS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Definition YdJH {F} (s:state 64 F)out scratch ret:=
ret=ValWord out /\Yj s out 80=panSem.Word scratch /\exists published,Yj s out 88=panSem.Word published /\YU8 scratch published.
Lemma Yhzz {F} (s t:state 64 F)out frame scratch saved ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->
Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->YU8 scratch saved ->
evaluate(YcG9,s)=(Some(panSem.Return ret),t) ->YdJH t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe E;rewrite(proj1(proj2 result_shape))in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & value & mid & u & _ & Look & Body & Tail & ->).
assert(D:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(M:memory mid=memory s).
{ pose proof(@Yf6 F(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_frame_state_gas_used)eq_refl
(set_locals ls(dec_clock s))mid _ C Body)as MG;exact(f_equal fst MG). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(U:Ya entry(strlit "out")out /\Ya entry(strlit "frame")frame)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;assumption).
assert(Cell:forall i,Yj entry frame i=Yj s frame i)by(intro i;unfold Yj;change(memory mid(frame+n2w i)%w=memory s(frame+n2w i)%w);rewrite M;reflexivity).
exact(YlqM entry u out frame scratch saved ret(proj1 U)(proj2 U) (eq_trans(Cell _)S)(eq_trans(Cell _)A)Sep Align Safe Tail).
Qed.
Lemma YfG1 {F} rows q(s t:state 64 F)out ret:Ya s(strlit "out")out ->
evaluate(copy_fields rows q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(q,u)=(Some(panSem.Return ret),t) /\code u=code s /\locals u=locals s /\
forall a,(forall d i,List.In(d,i)rows ->a<>(out+n2w d)%w) ->memory u a=memory s a.
Proof.
revert s;induction rows as[|[d i]rows IH];intros s O Run.
- exists s;repeat split;auto.
- destruct(YcM _ _ _ _ _ _ Run)as(mid & W & T).
destruct(Yuk _ _ _ _ W)as(x & Read);destruct(Yhm s _ x Read)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ out(n2w d)O)Read W)as(_ & _ & Keep).
pose proof(proj1(Ybi _ _ _ _ W))as L.
assert(Out:Ya mid(strlit "out")out)by(unfold Ya;rewrite L;exact O).
destruct(IH mid Out T)as(u & Q & C & Loc & Other).
exists u;split;[exact Q|split;[exact(eq_trans C(evaluate_code_invariant _ _ _ _ W))|split;[exact(eq_trans Loc L)|]]].
intros addr Away;rewrite Other;[apply Keep;exact(Away d i(or_introl eq_refl))|intros j n In;exact(Away j n(or_intror In))].
Qed.
Theorem YfGa {F} (s t:state 64 F)out frame scratch saved ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->
Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->YU8 scratch saved ->
evaluate(Yku,s)=(Some(panSem.Return ret),t) ->YdJH t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe R;rewrite(proj1 result_shape)in R.
destruct(YfG1 _ _ _ _ _ _ O R)as(u & Tail & Cu & Lu & Kept).
assert(Keep:forall i,List.In i[208;224] ->Yj u frame i=Yj s frame i).
{ intros i I;apply Kept;intros d a In;apply(Sep _ _ I).
cbn[YbOp List.In]in In;repeat destruct In as[E|In];try contradiction;injection E as <- <-;lia. }
apply(Yhzz u t out frame scratch saved ret(eq_trans Cu C));try(unfold Ya;rewrite Lu;assumption).
- rewrite Keep by(left;reflexivity);exact S.
- rewrite Keep by(right;left;reflexivity);exact A.
- intros i j I J;apply(Sep i j I);cbn[List.In]in J;lia.
- exact Align.
- exact Safe.
- exact Tail.
Qed.
End QyS.

Module QBH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QbF QZ.
Definition Yua:=match create_branch with DecCall _ _ _ _(Seq(If _ p _)_)=>p|_=>Skip end.
Fixpoint write_output(rows:list(N*exp 64)) :prog 64:=match rows with
|[]=>panLang.Return(Var Local(strlit "out"))
|(d,e)::rest=>Seq(Store(increment(strlit "out")(n2w d))e)(write_output rest)end.
Definition YUi:list(N*exp 64):=[
(32,Const(n2w 12));(56,panLang.Load One(increment(strlit "msg")(n2w 48)));
(64,panLang.Load One(increment(strlit "msg")(n2w 40)));(40,Var Global(strlit "evm_empty"))].
Example collision_writes:Yua=write_output YUi.
Proof. reflexivity. Qed.
Lemma YbLn {F} rows(s t:state 64 F)base ret:
Ya s(strlit "out")base ->Ybd s ->
(forall d e,List.In(d,e)rows ->scalar_field[]e) ->
evaluate(write_output rows,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base /\forall a,(forall d e,List.In(d,e)rows ->a<>(base+n2w d)%w) ->memory t a=memory s a.
Proof.
revert s;induction rows as[|[d e]rest IH];intros s Out Empty Fields Run.
- cbn[write_output]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Out in Run;destruct(_<=?_)in Run;[injection Run as <- <-;auto|discriminate].
- destruct(YcM _ _ _ _ _ _ Run)as(mid & W & Tail).
destruct(Yuk _ _ _ _ W)as(v & V).
destruct(Ycah[]s e v ltac:(intros k H;contradiction)Empty(Fields d e(or_introl eq_refl))V)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ _(n2w d)Out)V W)as(_ & _ & Other).
destruct(Ybi _ _ _ _ W)as(L & G).
destruct(IH mid ltac:(unfold Ya;rewrite L;exact Out)ltac:(unfold Ybd;rewrite G;exact Empty)
ltac:(intros j x H;apply(Fields j x(or_intror H)))Tail)as(Ret & Keep).
split;[exact Ret|intros a Away;rewrite Keep;[apply Other;exact(Away d e(or_introl eq_refl))|intros j x H;exact(Away j x(or_intror H))]].
Qed.
Theorem Yh6i {F} (s t:state 64 F)base ret :
Ya s(strlit "out")base ->Ybd s ->w2n base+96<=dimword 64 ->
evaluate(Yua,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base /\forall i,List.In i[80;88] ->Yj t base i=Yj s base i.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)YUi ->scalar_field[]e).
{ intros d e H;cbn[YUi List.In]in H;repeat destruct H as[E|H];try contradiction;injection E as <- <-;reflexivity. }
destruct(YbLn _ _ _ _ _ Out Empty Flds Run)as(Ret & Keep).
split;[exact Ret|intros i I;apply Keep;intros d e D Eq].
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YUi List.In]in D;repeat destruct D as[E|D];try contradiction;injection E as <- <-;auto. }
apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !Yq in Eq by lia;lia.
Qed.
End QBH.

Module Qdv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QqR Qag Qat Qav Qa8 Qc2.
Import extra.
Import option.
Import Qfb Ql8 QaQ QaM Qe7 Qa8 QJ Qam Qay QaH QdG Qbu QG9 Qfe Qaa QQ.
Import QaP Qhj Qbt QaX Qat Qae Qap Qaw QZ.
Import Parameters.
Fixpoint Yabu(key:mlstring) (p:prog 64):bool:=match p with
|panLang.Return(Var Local k)=>bool_decide(k=key)
|Dec k _ _ b|DecCall k _ _ _ b=>bool_decide(k<>key)&&Yabu key b
|Seq p q=>framed key p &&Yabu key p &&Yabu key q
|If _ a b=>Yabu key a && Yabu key b
|_=>all_returns(fun _=>false)p end.
Lemma YaKp {F} key p:Yabu key p=true ->forall(s t:state 64 F)ret out,
Ya s key out ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord out.
Proof.
induction p;cbn[Yabu];intro Q;intros st t ret out Ptr E;
try solve[exfalso;lazymatch type of E with evaluate(?p,_)=_=>exact(@YK8 F(fun _=>false) (fun _=>False)ltac:(intros expr Impossible;discriminate Impossible)p Q st t ret E)end].
- apply Bool.andb_true_iff in Q as(D & B);apply bool_decide_spec in D.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & _ & Tail & _);eapply(IHp B);[|exact Tail].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Ptr.
- apply Bool.andb_true_iff in Q as(A & B);apply Bool.andb_true_iff in A as(K & A).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]u]eqn:Part;[injection E as -> ->;eapply(IHp1 A);eassumption|].
eapply(IHp2 B);[|exact E];unfold Ya;rewrite(Ybl key p1 K st u None Part Logic.I);exact Ptr.
- apply Bool.andb_true_iff in Q as(A & B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply(IHp1 A)|eapply(IHp2 B)];eassumption.
- apply Bool.andb_true_iff in Q as(D & B);apply bool_decide_spec in D.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & x & z & u & _ & _ & _ & Tail & _);eapply(IHp B);[|exact Tail].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Ptr.
- destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Ptr in E;destruct(_<=?_)in E;[injection E as <- _;reflexivity|discriminate E].
Qed.

Definition Y0I:=match Ybe with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example wrapper_allocation:Ybe=Seq panLang.Skip(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]Y0I) /\
Yabu(strlit "out")Y0I=true.
Proof. vm_compute;auto. Qed.
Theorem YCf {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Ybe,s)=(Some(panSem.Return ret),t) ->
exists out,ret=ValWord out /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) /\
(w2n out<=scratchStart ->w2n out+96<=scratchStart).
Proof.
intros C Run;rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & value & mid & u & Args & Look & Call & Tail & _).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(N:Ya entry(strlit "n")(n2w 96))by reflexivity.
destruct(YdK entry mid(n2w 96)value C N Call)as(out & Heap & Room & Hi & -> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>assert(Ptr:Ya st(strlit "out")out)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
pose proof(YaKp _ _(proj2 wrapper_allocation)_ _ _ out Ptr Tail)as Ret.
exists out;split;[exact Ret|split;[exact Heap|intro Low]].
specialize(Room Low);change(w2n out+96<=w2n(Yaa out(n2w 96)))in Room;exact(N.le_trans _ _ _ Room Hi).
Qed.
End Qdv.

Module Qft.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QqR Qag Qat Qav Qa8 Qc2.
Import extra.
Import option.
Import Qfb Ql8 QaQ QaM Qe7 Qa8 QJ Qam Qay QaH QdG Qbu QG9 Qfe Qaa QQ.
Import QaP Qhj Qbt QaX Qat Qae Qap Qaw QZ.
Import Parameters.
Import Qdv.
Definition YeDk {F} key(p:prog 64):=forall(s t:state 64 F)r w,Ya s key w ->
evaluate(p,s)=(r,t) ->match r with None=>Ya t key w|Some(panSem.Return v)=>v=ValWord w|_=>True end.

Lemma YhXf {F} key tag name h f args:key<>name ->@YeDk F key h ->
@YeDk F key(Call(Some(None,Some(tag,(name,h))))f args).
Proof.
intros D IH s t r w P E;destruct r as[res|];[destruct res;try exact Logic.I|].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
all:destruct(extra.OPT_MMAP _ _);[|discriminate E].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
all:destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(pc,_))as[[out|]z]eqn:B;[destruct out|];try discriminate E.
all:try solve[destruct(negb _)in E;try discriminate E;injection E as <-;exact P].
all:destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
all:lazymatch type of E with evaluate(_,?st)=(?r,_)=>apply(IH st t r w);[|exact E]end;
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P.
Qed.
Fixpoint checked_return depth key(p:prog 64):bool:=
if Yabu key p && framed key p then true else
match depth with O=>false|S d=>match p with
|Seq a b|If _ a b=>checked_return d key a && checked_return d key b
|Dec k _ _ q|DecCall k _ _ _ q=>bool_decide(key<>k)&&checked_return d key q
|Call(Some(None,Some(_,(k,q))))_ _=>bool_decide(key<>k)&&checked_return d key q
|_=>false end end.
Lemma YauT {F} depth key p:checked_return depth key p=true ->@YeDk F key p.
Proof.
revert p;induction depth as[|d IH];intros p;cbn[checked_return];destruct(Yabu key p && framed key p)%bool eqn:Fast.
1,3:intros _ st t r w P Run;apply Bool.andb_true_iff in Fast as(A & B);destruct r as[res|];[destruct res;try exact Logic.I;eapply YaKp;eassumption|unfold Ya;rewrite(Ybl _ _ B _ _ _ Run Logic.I);exact P].
- discriminate.
- destruct p;try discriminate.
+ intros Q;apply Bool.andb_true_iff in Q as(D & Q);apply bool_decide_spec in D.
intros st t r w P Run;destruct r as[res|];[destruct res;try exact Logic.I|].
* destruct(returned_decl _ _ _ _ _ _ _ Run)as(newval & u & _ & R & _);eapply(IH _ Q _ _(Some(panSem.Return _))w);[|exact R].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
* destruct(YdH _ _ _ _ _ _ Run)as(newval & u & _ & R & ->);apply YcI;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
+ intros Q;apply Bool.andb_true_iff in Q as(A & B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection Run as <- <-;exact(IH _ A _ _ _ _ P L)|exact(IH _ B _ _ _ _(IH _ A _ _ None _ P L)Run)].
+ intros Q;apply Bool.andb_true_iff in Q as(A & B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e)as[[[b]| |]|];try solve[injection Run as <- <-;exact Logic.I].
destruct(negb _);[exact(IH _ A _ _ _ _ P Run)|exact(IH _ B _ _ _ _ P Run)].
+ destruct o as[[[dst|][[tag[name h]]|]]|];try discriminate;intro Q;apply Bool.andb_true_iff in Q as(D & Q);apply YhXf;[apply bool_decide_spec in D;exact D|apply IH,Q].
+ intro Q;apply Bool.andb_true_iff in Q as(D & Q);apply bool_decide_spec in D;intros st t r w P Run.
destruct r as[res|];[destruct res;try exact Logic.I|].
* destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & newval & z & u & _ & _ & _ & R & _);eapply(IH _ Q _ _(Some(panSem.Return _))w);[|exact R].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
* destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & newval & z & u & _ & _ & _ & R & ->);apply YcI;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
Qed.

Definition Ygt7:=match Yh guestFn_frame_open with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yax:=match Ycl with Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ q))))=>q|_=>panLang.Skip end.
Example child_return_checks:checked_return 12(strlit "child")Ygt7=true /\checked_return 12(strlit "child")Yax=true.
Proof. vm_compute;auto. Qed.
Definition YaHh {F} (s:state 64 F):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\w2n fp<=w2n sp /\w2n sp<=scratchEnd.
Lemma YaPM {F} (s t:state 64 F)ret:
code s=Yi ->YaHh s ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists frame,ret=ValWord frame /\YG frame.
Proof.
intros C(fp & sp & Fp & Sp & Low & Order & High)E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & z & _ & Bind & _).
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & pc & ls & rt & v & mid & u & _ & Look & Call & Tail & _).
assert(D:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yai st _ _ _ _ _ _ _ _ C D Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
destruct(YcQ8 en mid fp sp v C Fp Sp Low Order High Call)as(frame & -> & Record & _).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YauT 12(strlit "child")Ygt7
(proj1 child_return_checks)st u(Some(panSem.Return ret))frame ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)end.
Qed.

Theorem YkhM {F} (s t:state 64 F)ret:code s=Yi ->YaHh s ->
evaluate(Ycl,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame /\YG frame.
Proof.
intros C Arena E;cbv[Ycl Yh guestFn_process_message body]in E;lazymatch type of E with evaluate(Seq ?p _,_) = _=>set(gate:=p)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(gate,s))as[[r|]a]eqn:Guard.
{ injection E as -> ->;exfalso;exact(@YK8 F(fun _=>false) (fun _=>False)ltac:(intros expr Bad;discriminate Bad)gate eq_refl s t ret Guard). }
unfold gate in Guard;rename E into Next.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
lazymatch type of Guard with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try discriminate Guard end.
destruct(negb _)in Guard.
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x eqn:? in Guard end;discriminate Guard. }
rewrite(evaluate_eqn panLang.Skip)in Guard;injection Guard as <-.
rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Next.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(pv & z & _ & B & _).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cv & z' & _ & Bind & _).
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & pc & ls & rt & v & mid & u & _ & Look & Call & Tail & _).
assert(D:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yai st _ _ _ _ _ _ _ _ C D Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
destruct(YaPM en mid v C Arena Call)as(frame & -> & Record).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YauT 12(strlit "child")Yax
(proj2 child_return_checks)st u(Some(panSem.Return ret))frame ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)end.
Qed.
End Qft.

Module QcQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import Qft QbD Qap.
Definition Yoz(name:mlstring)(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "child" /\f=name)|_=>false end.
Definition creation_body:=Yh guestFn_process_create_message.
Definition Yjyx name root:=match prefix_target(Yoz name)[]root with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yiv:=Yjyx(strlit "process_message")creation_body.
Example creation_child_site:prefix_target(Yoz(strlit "process_message"))[]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yiv).
Proof. reflexivity. Qed.
Example creation_returns_child:checked_return 12(strlit "child")Yiv=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yox {F} key fn es q(s t:state 64 F)ret vs pc ls rt v z:
evaluate(DecCall key One fn es q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=One.
Proof.
intros E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,B in E;destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as(X & Y);apply bool_decide_spec in X,Y;auto.
Qed.
Lemma YbCT {F} k sh fn args q(s t:state 64 F)ret vs b ls rt val mid last:
evaluate(DecCall k sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(q,set_var k val(set_locals(locals s)mid))=(Some(panSem.Return ret),last) ->memory t=memory last.
Proof.
intros E A L B Q;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs2 & b2 & l2 & r2 & v2 & m2 & u & A2 & L2 & B2 & Q2 & ->).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-;rewrite Q in Q2;injection Q2 as <-;reflexivity.
Qed.
Theorem Ygo1 {F} root(start s t:state 64 F)p name args ps callee tail ret:
code s=Yi ->reached root start p s ->
prefix_target(Yoz name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP Yi name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists child entry mid body_start last,ret=ValWord child /\reached root start callee entry /\
evaluate(callee,entry)=(Some(panSem.Return(ValWord child)),mid) /\reached root start tail body_start /\
memory body_start=memory mid /\evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C Site Prefix D Check Run;destruct(YgP _ _ _ _ Prefix _ _ _ _ _ Site Run)as(b & end_ & P & At & _ & E).
destruct(YrI _ _ _ _ _ P _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
assert(Cb:code b=Yi)by(rewrite(YlG _ _ _ _ At),<-(YlG _ _ _ _ Site);exact C).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(Ye4 v(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(child & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(body_start:=st)in * end.
pose proof(YauT 12(strlit "child")tail Check body_start last(Some(panSem.Return ret))child ltac:(unfold body_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Exec)as Eq.
exists child,(set_locals ls(dec_clock b)),mid,body_start,last;split;[exact Eq|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Exec|]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory end_)in M;rewrite M.
exact(YbCT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
End QcQ.

Module QbB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Definition after_open_site:=Seq preparation prepared.
Definition Y8Y:=Seq panLang.Skip after_open_site.
Definition YeSF(p:prog 64):=match p with Seq _ b=>Yabf b|_=>false end.
Definition YctH(p:prog 64):=match p with Seq panLang.Skip b=>YeSF b|_=>false end.
Definition Ypz(mark:prog 64->bool)(parent:prog 64):=
YAm mark(Yi6 mark)Yl2 /\
YeS(Yi6 mark)QG.entry_call=[parent] /\
excludes_site(YhI mark(Yi6 mark))(fun _=>true)QG.entry_call=true /\ mark QG.entry_call=false.
Example preparation_origins:Ypz Yabf after_open_site /\Ypz YeSF Y8Y /\Ypz YctH YnZ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yks {F} mark parent(start s:state 64 F)q:
Ypz mark parent ->code start=Yi ->reached QG.entry_call start q s ->mark q=true ->
exists x,reached QG.entry_call start parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & Initial & Off)C At M.
destruct(Ygb mark _ _ D P QG.entry_call start s q C Initial Off At M)
as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C R Matched)as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Theorem Ykth {F}(start s:state 64 F):code start=Yi ->
reached QG.entry_call start prepared s ->exists x u en z ret,
reached QG.entry_call start YnZ x /\
reached QG.entry_call start(Yh guestFn_frame_open)en /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
Ya en(strlit "kind")(n2w 0) /\ (exists msg,Ya en(strlit "msg")msg /\Ya x(strlit "msg")msg) /\Yx en=Yx x /\ Yx u=Yx z /\
reached QG.entry_call start after_open_site u /\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A & B & D).
destruct(Yks _ _ _ _ _ A C R eq_refl)as(u & Ready & Step);unfold after_open_site in Step;inversion Step;subst.
destruct(Yks _ _ _ _ _ B C Ready eq_refl)as(v & Skip & Next);unfold Y8Y in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(Yks _ _ _ _ _ D C Skip eq_refl)as(x & Open & Call).
pose proof(YN _ _ C _ _ Open)as Cx;unfold YnZ in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Ye4 msg(eq_sym Sh))as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End QbB.

Module QmU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QbB.
Definition Yb5U:=Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))YnZ.
Definition Yb5T:=Dec(strlit "parent")One(Var Global(strlit "ev"))Yb5U.
Definition YaHC:=Seq panLang.Skip Yb5T.
Definition YfOr:=Cmp asm.Lower(Const(n2w 1024))(panLang.Load One(Op asm.Add[loc "msg";Const(n2w 128)])).
Definition YaUL:=If YfOr(Raise(strlit "EvmErr")(Const(n2w 7)))panLang.Skip.
Definition Ye2V(p:prog 64):=match p with DecCall _ _ f[_;Const w]_=>bool_decide(f=strlit "frame_open") &&bool_decide(w=n2w 0)|_=>false end.
Definition YfGC(p:prog 64):=match p with Dec _ _ _ b=>Ye2V b|_=>false end.
Definition YgBr(p:prog 64):=match p with Dec _ _ _ b=>YfGC b|_=>false end.
Definition guard_header(p:prog 64):=match p with Seq panLang.Skip b=>YgBr b|_=>false end.
Example root_parent_chain:
Ypz Ye2V Yb5U /\Ypz YfGC Yb5T /\
Ypz YgBr YaHC /\Ypz guard_header Ycl.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YnZ.
Lemma YcN7 {F}(s t:state 64 F):evaluate(YaUL,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[YaUL evaluate_body];destruct(eval s YfOr)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];intro E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v in E end;congruence.
Qed.
End QmU.

Module Qdy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QmU QcN Qa8.
Definition invokes_name fn(p:prog 64):=match p with Call _ f _ | DecCall _ _ f _ _=>bool_decide(f=fn)|_=>false end.
Definition YaCu fn(f:funname):=bool_decide(f=fn).
Definition YkhD(p:prog 64):=match p with Seq(If(Cmp asm.Lower(Const w)_) (Raise _ _)_) (Seq panLang.Skip(Dec k _ _ _))=>
bool_decide(w=n2w 1024) &&bool_decide(k=strlit "parent")|_=>false end.
Definition YigP(p:prog 64):=match p with DecCall k _ f[] (Dec d _ _(Seq(Call _ g _)_))=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&bool_decide(d=strlit "target") &&bool_decide(g=strlit "destroy_storage")|_=>false end.
Definition YkVx(p:prog 64):=match p with Seq panLang.Skip(DecCall k _ f[Const n] (Seq(Call _ g _) (Dec d _ _ _)))=>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) &&bool_decide(g=strlit "memzero") &&bool_decide(d=strlit "frame")|_=>false end.
Definition YtD f:=Call(Some(Some(Local,strlit "frame"),None))f[loc "msg"].
Definition YeY:=DecCall(strlit "child")One(strlit "process_message")[loc "msg"]Yiv.
Definition Yg0:=match prefix_target Yov[] (Yh guestFn_process_unchecked_system_transaction)with Some q=>q|None=>panLang.Skip end.
Definition YWL fn:=YeS(invokes_name fn)QG.entry_call.
Definition YbDE mark fn body(arg:mlstring) (sites:list(prog 64)):=
YAm mark Yl2(YaCu fn) /\mark body=true /\mark QG.entry_call=false /\
excludes_site(YhI mark Yl2)(fun _=>true)QG.entry_call=true /\
FLOOKUP Yi fn=Some([(strlit "msg",One)],(body,One)) /\YWL fn=sites /\
List.Forall(fun site=>YJ site fn[Var Local arg])sites.
Example process_callers:YbDE YkhD(strlit "process_message")Ycl(strlit "msg") [YeY;YtD(strlit "process_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example creation_callers:YbDE YigP(strlit "process_create_message")creation_body(strlit "msg") [YtD(strlit "process_create_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example route_callers:YbDE YkVx(strlit "process_message_call") (Yh guestFn_process_message_call) (strlit "m") [Yg0;Ydd].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Local Opaque Yi guestAst.
End Qdy.

Module QaZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QbB.
Inductive lexical_edge:=seq_first|seq_second|conditional_yes|conditional_no|declaration_tail|binding_tail.
Definition descend(d:lexical_edge)(p:prog 64):option(prog 64):=match d,p with
|seq_first,Seq a _|seq_second,Seq _ a|conditional_yes,If _ a _|conditional_no,If _ _ a
|declaration_tail,Dec _ _ _ a|binding_tail,DecCall _ _ _ _ a=>Some a|_,_=>None end.
Fixpoint path_mark(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):=match ds with
|[]=>mark p|d::rest=>match descend d p with Some q=>path_mark rest mark q|None=>false end end.
Fixpoint unique_route(ds:list lexical_edge)(mark:prog 64->bool)(p goal:prog 64):Prop:=match ds with
|[]=>p=goal /\mark goal=true
|d::rest=>match descend d p with Some q=>Ypz(path_mark rest mark)p /\unique_route rest mark q goal|None=>False end end.
Fixpoint follows_route {F} (ds:list lexical_edge)(p:prog 64)(entry:state 64 F)(q:prog 64)(last:state 64 F):Prop:=match ds with
|[]=>p=q /\ entry=last
|d::rest=>exists b u,descend d p=Some b /\child_run p entry b u /\follows_route rest b u q last end.
Lemma Ybmh ds mark p goal:unique_route ds mark p goal ->path_mark ds mark p=true.
Proof.
revert p;induction ds as[|d rest IH];intros p H;cbn[unique_route path_mark]in *;[destruct H as[-> M];exact M|].
destruct(descend d p);[apply IH;exact(proj2 H)|contradiction].
Qed.
Theorem Ye9 {F} ds mark body goal(start last:state 64 F):
unique_route ds mark body goal ->code start=Yi ->reached QG.entry_call start goal last ->
exists entry,reached QG.entry_call start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents & Tail).
destruct(IH b Tail C R)as(u & At & Steps).
destruct(Yks _ _ _ _ _ Parents C At(Ybmh _ _ _ _ Tail))as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
End QaZ.

Module Qbh.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import QiV QY QcW QfD.
Definition Ybh {F} (s:state 64 F) (p:word 64)off:=
match Yj s p off with panSem.Word w=>w2n w end.
Definition YgO {F} (s:state 64 F)ev rec:=
if((Ybh s rec 32 =? 0) && negb(Ybh s ev 104 =? 0))%bool then 1 else 0.
Definition YG7 {F} (s:state 64 F) (f:word 64*word 64):=
Ybh s(fst f)64+Ybh s(fst f)192+1+YgO s(fst f) (snd f).
Definition Ygp {F} (s:state 64 F)fs:=fold_right(fun f n=>YG7 s f+n)0 fs.
Inductive spill_chain {F} (s:state 64 F):word 64->word 64->list(word 64*word 64)->Prop:=
| spill_root ev rec:Yj s rec 16=panSem.Word(n2w 0) ->spill_chain s ev rec[(ev,rec)]
| spill_child ev rec parent prev kind msg tail: kind<>n2w 0 ->Yiq s rec parent prev kind msg ->
spill_chain s parent prev tail ->spill_chain s ev rec((ev,rec)::tail).
Definition Yfv {F} (s:state 64 F)n:=exists ev rec chain,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
spill_chain s ev rec chain /\ n=Ygp s chain.
Lemma Ylb {F} (s:state 64 F)ev rec xs:spill_chain s ev rec xs ->
forall ys,spill_chain s ev rec ys ->xs=ys.
Proof.
intro A;induction A;intros ys B;inversion B;subst;unfold Yiq in *;try congruence.
all: repeat match goal with H:_ /\ _ |- _=>destruct H end;try congruence.
f_equal;eapply IHA;repeat match goal with H:memory s _=_,K:memory s _=_ |- _=>rewrite H in K;injection K as <- end.
match goal with H:spill_chain s ?p ?v ?tail |- spill_chain s ?p2 ?v2 ?tail =>replace p2 with p by congruence;replace v2 with v by congruence;exact H end.
Qed.
Lemma YJn {F} (s:state 64 F)x y:Yfv s x ->Yfv s y ->x=y.
Proof.
intros(a & b & fs & A & B & C & ->) (p & q & gs & P & Q & D & ->).
rewrite A in P;injection P as <-;rewrite B in Q;injection Q as <-;rewrite(Ylb s _ _ fs C gs D);reflexivity.
Qed.


Lemma YbMh {F} (s:state 64 F)n:Yfv s n ->0<n.
Proof.
intros(ev & rec & fs & _ & _ & H & ->);inversion H;subst;
cbn[Ygp List.fold_right];unfold YG7;lia.
Qed.
End Qbh.

Module Qf0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Definition Ye5Z f(p:prog 64):=match p with Call(Some(Some(Local,k),None))g _=>bool_decide(k=strlit "frame")&&bool_decide(g=f)|_=>false end.
Definition YbPx(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit "child")&&bool_decide(g=strlit "process_message")|_=>false end.
Definition Yhib:=[seq_second;binding_tail;seq_second;declaration_tail;seq_first].
Definition Y0u:=Yhib++[conditional_no].
Definition Yfes:=Yhib++[conditional_yes;binding_tail;seq_second].
Definition YdcK:=[binding_tail;declaration_tail;seq_second;seq_second;seq_second].
Definition Yjo:=Yh guestFn_process_message_call.
Example ordinary_route_checked:unique_route Y0u(Ye5Z(strlit "process_message"))Yjo(YtD(strlit "process_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_route_checked:unique_route Yfes(Ye5Z(strlit "process_create_message"))Yjo(YtD(strlit "process_create_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example child_route_checked:unique_route YdcK YbPx creation_body YeY.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qf0.

Module Qbjg.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG QaF.
Definition YfEv byte k:prog 64:=if byte:bool then StoreByte(YaNd k)(panLang.Const(n2w 0))else Store(YaNd k)(panLang.Const(n2w 0)).
Inductive clear_block(d:N):prog 64->Prop:=
| clear_advance:clear_block d(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))
| clear_write byte k tail:k<d -> clear_block d tail -> clear_block d(Seq(YfEv byte k)tail).
Lemma Yh3u {F} d p:clear_block d p -> forall(s t:state 64 F)dst x size,
Ya s(strlit "dst")dst -> Ya s(strlit "i") (n2w x) -> x+d<=size ->
w2n dst+size<=dimword 64 -> evaluate(p,s)=(None,t) -> YdA s t(w2n dst)size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct(YcU _ _ _ _ E)as(? & _ & ->);intros a R;reflexivity.
- destruct(Ya3 _ _ _ _ E)as(u & Put & Tail).
pose proof(YbcY s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
assert(Post:locals u=locals s /\ YdA s u(w2n dst)size).
{ destruct byte;cbn[YfEv]in Put.
- destruct(YDQ _ _ _ _ _ _ _ A Inside Put)as(L & _ & O);auto.
- split;[exact(proj1(Ybi _ _ _ _ Put))|intros a R].
destruct(YbE _ _ _(panLang.Const(n2w 0))_(n2w 0)A eq_refl Put)as(_ & _ & Other);apply Other;intros ->;lia. }
destruct Post as(L & O);assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite L;exact D).
assert(Xu:Ya u(strlit "i") (n2w x))by(unfold Ya;rewrite L;exact X).
intros a Range;rewrite(IHclear_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_clear_block:=first[apply clear_advance|
lazymatch goal with |-clear_block _(Seq(StoreByte(Op _[_;_;Const(n2w ?k)])_)_)=>apply(clear_write _ true k)
| |-clear_block _(Seq(StoreByte _ _)_)=>apply(clear_write _ true 0)
| |-clear_block _(Seq(Store(Op _[_;_;Const(n2w ?k)])_)_)=>apply(clear_write _ false k)
| |-clear_block _(Seq(Store _ _)_)=>apply(clear_write _ false 0)end;[lia|check_clear_block]].
Lemma Ydns {F} dst size full d p :
clear_block d p -> store_body p=true -> counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 -> counter_effect(strlit "n")p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+size<=dimword 64 ->
@YejI F dst size(While(chunk_guard(strlit "i") (strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t(x & Bound & Cur & D).
remember(size-x)as rem;revert x Heqrem s t Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YXf _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done].
2:{ injection E as <-;split;[exists x;auto|intros a R;reflexivity]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Yapp p(dec_clock s)Ordinary)as R;rewrite B in R;destruct r;contradiction || discriminate E. }
destruct Cur as[I Narg];pose proof(Yh3u d p Shape(dec_clock s)u dst x size D I Go Cap B)as Mem.
pose proof(Yor _ _ _ Step(dec_clock s)_ I)as I';rewrite B in I';cbn[Yuo]in I';rewrite word_add_n2w in I'.
pose proof(Yor _ _ _ Out(dec_clock s)_ D)as D';rewrite B in D';cbn[Yuo]in D';rewrite(proj1 WORD_ADD_0)in D'.
pose proof(Yor _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B in N';cbn[Yuo]in N';rewrite(proj1 WORD_ADD_0)in N'.
destruct(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u t Go(conj I' N')D' E)as(C & M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Lemma Ycin {F} (s t:state 64 F)dst size ret :
Ya s(strlit "dst")dst -> Ya s(strlit "n") (n2w size) ->
size+32<dimword 64 -> w2n dst+size<=dimword 64 ->
evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return ret),t) ->
YdA s t(w2n dst)size.
Proof.
intros D Len Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & last & [= <-] & Run & ->).
set(start:=set_var(strlit "i") (ValWord(n2w 0))s)in Run.
assert(C:Y2Y start dst size)by(exists 0;split;[lia|];unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(YdA start last(w2n dst)size).
eapply(Ycjr dst size);[| |exact C|exact Run].
2:{ apply Ycjr;[|apply Ycjr;[|intros st en v _ R;rewrite(YoG _ _ _ R);intros a H;reflexivity]].
all:split;[apply YaUc;reflexivity|].
all:first[apply(Ydns dst size true 8)|apply(Ydns dst size false 1)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room]. }
apply Ydoq,Ydor.
all:split;[apply YaUc;reflexivity|].
all:first[apply(Ydns dst size true 32)|apply(Ydns dst size true 8)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End Qbjg.

Module Qne.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG QaF.
Import Qbjg Qdr Qdl Qik QfZ.
Import Qac.
Lemma YaW6 {F}:@Qik.global_frame F(Yh guestFn_memzero).
Proof. apply Yf3M;repeat first[apply Yf3O|apply Yf3N|apply(@YcdL F _ globals)|apply elementary_globals;reflexivity]. Qed.
Definition YEx dst len:prog 64:=Call(Some(None,None))(strlit "memzero")[dst;len].
Lemma YNX {F} (s t:state 64 F)dst len base size:
code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n base+size<=dimword 64 ->evaluate(YEx dst len,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\YdA s t(w2n base)size.
Proof.
intros C D N Fit Room E;rewrite evaluate_eqn in E;cbn[YEx evaluate_body extra.OPT_MMAP]in E;rewrite D,N in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,YX1 in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_memzero,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as <-].
split;[reflexivity|split].
- exact(YaW6 entry u _ C R).
- exact(Ycin entry u base size _ eq_refl eq_refl Fit Room R).
Qed.
End Qne.

Module QH6.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qa1 Qek Qac Qbp Qay QaC.
Local Opaque Yi evaluate.
Lemma YhYP {F} (s t:state 64 F)ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Ev E;destruct(classical_dec(memaddrs s(ev+n2w 64)%w))as[Dom|Bad];[exact Dom|].
assert(G:eval s(Ya7(strlit "ev")64)=None).
{ unfold Ya7;cbn[eval];rewrite(Ydy s _ _ _ Ev);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold Yh in E;cbn[guestFn_charge_gas body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;match type of E with context[eval s ?x]=>change x with(Ya7(strlit "ev")64)in E end;rewrite G in E;discriminate.
Qed.
Theorem YgVY {F} (s t:state 64 F)ev j:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Ysm(dec_clock s)t(opcode_returned(n2w 91)j) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Code Ev(pc & z & rv & _ & _ & Work & Run & End).
set(en:=YaY(Ybj(Ya2(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(YkK _ _ _ YeC7 en Op)as(_ & Route & _);rewrite Route in Run.
destruct(Yakn _ _ en z rv Code YeC6 Run)as(r & u & Body & _).
unfold Yh in Body;cbn[guestFn_op_jumpdest body]in Body.
destruct(Ya5V _ _ _ _ _ _(set_locals FEMPTY(dec_clock en))_ _ Code(proj1 Yb11)Body)as(v & mid & Debit & _).
exact(YhYP _ mid ev v(Ev:FLOOKUP(globals(set_locals(YcZx "amount") (dec_clock(set_locals FEMPTY(dec_clock en)))))(strlit "ev")=Some(ValWord ev))Debit).
Qed.
End QH6.

Module QjL.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import QiV QfD.
Import Qbh Qeq QcW QY.
Definition YasX:list N:=[0;8;16;32;40].
Definition YaHy:list N:=[64;104;192].
Definition Ybwq(p:word 64) (offsets:list N) (P:word 64->Prop):=
forall i,List.In i offsets ->P(p+n2w i)%w.
Definition YcQ0(f:word 64*word 64) (P:word 64->Prop):=
Ybwq(fst f)YaHy P /\ Ybwq(snd f)YasX P.
Definition YUg fs P:=forall f,List.In f fs ->YcQ0 f P.
Lemma YlLI {F} (s t:state 64 F)f P:YcQ0 f P ->
(forall a,P a ->memory t a=memory s a) ->YG7 t f=YG7 s f.
Proof.
intros[E C]Safe;unfold YG7,YgO,Ybh,Yj.
repeat rewrite Safe by(first[apply E|apply C];cbv[YaHy YasX List.In];tauto);reflexivity.
Qed.
Lemma Y4E {F} (s t:state 64 F)fs P:YUg fs P ->
(forall a,P a ->memory t a=memory s a) ->Ygp t fs=Ygp s fs.
Proof.
induction fs as[|f fs IH];intros Cells Safe;[reflexivity|].
change(YG7 t f+Ygp t fs=YG7 s f+Ygp s fs).
rewrite(YlLI s t f P(Cells f(or_introl eq_refl))Safe);f_equal.
apply IH;[intros p I;exact(Cells p(or_intror I))|exact Safe].
Qed.
Lemma YaEM {F} (s t:state 64 F)ev rec fs P:
spill_chain s ev rec fs ->
(forall f,List.In f fs ->Ybwq(snd f)YasX P) ->
(forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold Yj in *;rewrite Safe;[assumption|exact(Fields(ev,rec)(or_introl eq_refl)16 ltac:(cbv[YasX List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f(or_intror I))|exact Safe]].
unfold Yiq,Yj in *;specialize(Fields(ev,rec) (or_introl eq_refl));cbn[snd]in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite(proj1 WORD_ADD_0)in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv[YasX List.In];tauto);assumption.
Qed.
End QjL.

Module QBM.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun QiV Qa1 Qek QJ QQ QfD.
Import QcW Qs4 QcZ.
Definition YcUy {F} (s t:state 64 F) (ev:word 64):=
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\
(forall addr,Yasi ev addr ->memory t addr=memory s addr).


Theorem Ylk7 {F} (s t:state 64 F)ev k:code s=Yi ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->
Ysm(dec_clock s)t(opcode_returned(n2w 0)k) ->YcUy s t ev.
Proof.
intros C Ev Room E;destruct(Yha8 s t k ev C Ev E)as(G & Safe).
split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|]].
intros addr Out;apply Safe;intros i[<-|[<-|[]]];apply YSA;try assumption;reflexivity.
Qed.
Theorem YjlU {F} (s t:state 64 F)ev k:code s=Yi ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->
Ysm(dec_clock s)t(opcode_returned(n2w 91)k) ->YcUy s t ev.
Proof.
intros C Ev Room E;pose proof(YgVY s t ev k C Ev E)as Dom.
destruct E as(pc & z & rv & _ & _ & Work & Run & End).
set(en:=YaY(Ybj(Ya2(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(Yj s ev 64)as[reg]eqn:R.
destruct(YgeE en z ev reg rv k C Op Ev(YeC en ev 64 reg Ev Dom R)Run Work)
as(after & New & Debit & Cap & Active & Pointer & Writes).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
pose proof(f_equal(@globals 64 F)End)as G;change(globals t=globals z)in G.
split;[rewrite G,Active,Ev;reflexivity|split;[rewrite G;exact Pointer|]].
intros addr Out;rewrite M;apply Writes;intros i[<-|[<-|[<-|[]]]];apply YSA;try assumption;reflexivity.
Qed.
End QBM.

Module QBN.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun QiV Qa1 Qek QJ QQ QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Definition YcA4(ev rec:word 64)tail:=Ybwq rec YasX(Yasi ev) /\
YUg tail(Yasi ev).
Lemma Yd8q {F} (s t:state 64 F)ev rec tail:
spill_chain s ev rec((ev,rec)::tail) -> YcA4 ev rec tail ->
YcUy s t ev ->
spill_chain t ev rec((ev,rec)::tail) /\Ygp t tail=Ygp s tail.
Proof.
intros Chain[Head Rest] (_ & _ & Safe);split.
- apply(YaEM s t ev rec _(Yasi ev)Chain);[|exact Safe].
intros f[<-|I];[exact Head|exact(proj2(Rest f I))].
- exact(Y4E s t tail _ Rest Safe).
Qed.
Lemma YgeG ev i:(i=104 \/i=192) ->YjYU ev(ev+n2w i)%w.
Proof.
intros D;destruct D as[->| ->];intros j[<-|[<-|[<-|[]]]]Eq;
lazymatch type of Eq with(ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(Ydg ev a b ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate end.
Qed.
Theorem Yjl0 {F} (s t:state 64 F)ev rec tail k:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->
spill_chain s ev rec((ev,rec)::tail) ->YcA4 ev rec tail ->
Ysm(dec_clock s)t(opcode_returned(n2w 91)k) ->
exists n,Yfv t n /\ n+1=Ygp s((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Step;pose proof(YgVY s t ev k C Ev Step)as Dom.
pose proof(YjlU s t ev k C Ev Room Step)as Eff.
destruct(Yd8q s t ev rec tail Chain Sep Eff)as(Next & Equal).
destruct Eff as(G & K & Safe).
destruct Step as(pc & z & rv & _ & _ & Work & Run & End).
set(en:=YaY(Ybj(Ya2(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(Yj s ev 64)as[reg]eqn:R.
destruct(YgeE en z ev reg rv k C Op Ev(YeC en ev 64 reg Ev Dom R)Run Work)
as(after & New & Debit & Cap & Active & Pointer & Writes).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
exists(Ygp t((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite G,K;auto.
- change(YG7 t(ev,rec)+Ygp t tail+1=YG7 s(ev,rec)+Ygp s tail).
rewrite Equal;unfold YG7,YgO,Ybh;cbn[fst snd];unfold Yj in *.
rewrite(Safe _(proj1 Sep 32 ltac:(cbv[YasX List.In];tauto))).
rewrite M,New,R.
rewrite(Writes _(YgeG ev 192(or_intror eq_refl))),(Writes _(YgeG ev 104(or_introl eq_refl))).
change(memory en)with(memory s);lia.
Qed.
End QBN.
