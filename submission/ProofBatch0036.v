From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0024 ProofBatch0004 ProofBatch0015 ProofBatch0018 ProofBatch0028 ProofBatch0025 ProofBatch0035 ProofBatch0005 ProofBatch0019 ProofBatch0007 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0003 ProofBatch0026 ProofBatch0006 ProofBatch0009 ProofBatch0031 ProofBatch0011 ProofBatch0001 ProofBatch0022 ProofBatch0030 ProofBatch0032 ProofBatch0033 ProofBatch0027 ProofBatch0012 ProofBatch0016 ProofBatch0020 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Logic.Classical_Pred_Type.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qj5.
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
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qah.
Import QmT.
Definition mark_key:=strlit "mark".
Definition Yg2B f(args:list(exp 64))k:=
bool_decide(f=strlit "scratch_mark") && bool_decide(k=mark_key) && match args with[]=>true|_=>false end.
Definition Yb50 f:=bool_decide(f=strlit "_decode_witness_node_mpt").
Definition YcxO(args:list(exp 64)):=match args with[Var Local k]=>bool_decide(k=mark_key)|_=>false end.
Definition Ych1 live f args:=(negb(bool_decide(f=strlit "scratch_release") &&YcxO args) ||live) &&
(negb(Yb50 f) ||(live && match args with[_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)).
Definition Ycqy p:=Yf3 mark_key p &&keeps_key YVV YaB9 p.
Definition YbX2 k:=negb(bool_decide(k=mark_key)).
Definition Ydhl live k f args:=Yg2B f args k || (live && YbX2 k &&YaB9 f).
Fixpoint check_live live(p:prog 64):bool:=match p with
|Seq a b=>check_live live a && check_live(live &&Ycqy a)b
|If _ a b=>check_live live a &&check_live live b
|While _ b=>check_live(live &&Ycqy b)b
|Dec k _ _ b=>check_live(live &&YbX2 k)b
|DecCall k _ f args b=>Ych1 live f args &&check_live(Ydhl live k f args)b
|panLang.Call(Some(_,Some(_, (k,b))))f args=>Ych1 live f args &&check_live(live &&YbX2 k && YaB9 f)b
|panLang.Call _ f args=>Ych1 live f args
|_=>true end.
Definition Yjvi(d:funname*(list(varname*shape)*(prog 64*shape))):=check_live(Yb50(fst d))(fst(snd(snd d))).
Example guest_live_mark_checked:forallb Yjvi(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qj5.

Module QcS1.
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
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qah.
Import QmT.
Import Qj5.
Section Capture.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YcWG(s:state 64 F):=exists st sh q v,
reached root start(DecCall mark_key sh(strlit "scratch_mark")[]q)st /\clock s<clock st /\
FLOOKUP(globals s)YVV=FLOOKUP(globals st)YVV /\
FLOOKUP(globals st)(strlit "scratch_ptr")=Some v /\FLOOKUP(locals s)mark_key=Some v.
Definition YcWv live s:=live=true ->YcWG s.
Lemma YcYn(s t:state 64 F):clock t<=clock s ->
FLOOKUP(globals t)YVV=FLOOKUP(globals s)YVV ->
FLOOKUP(locals t)mark_key=FLOOKUP(locals s)mark_key ->YcWG s ->YcWG t.
Proof.
intros C G L(st & sh & q & v & Site & Early & Frame & Scratch & V).
exists st,sh,q,v;rewrite G,L;split;[exact Site|split;[lia|auto]].
Qed.
Lemma Yb08(s t:state 64 F)k v:YbX2 k=true ->clock t<=clock s ->
FLOOKUP(globals t)YVV=FLOOKUP(globals s)YVV ->YcWG s ->
YcWG(set_var k v(set_locals(locals s)t)).
Proof.
intros Dif C G;apply(YcYn s);[exact C|exact G|].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|N];[|reflexivity].
unfold YbX2 in Dif;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Dif;discriminate.
Qed.
Lemma YgjG p(s t:state 64 F)live r:code s=Yi ->YcWv live s ->
evaluate(p,s)=(r,t) ->resumes r ->YcWv(live &&Ycqy p)t.
Proof.
intros C Life Run Ok H;apply andb_true_iff in H as[Live Both];apply andb_true_iff in Both as[Local Frame].
exact(YcYn s t(evaluate_clock _ _ _ _ Run)(Yaze _ _ _ _ C Frame Run)
(Ylc mark_key _ Local _ _ _ Run Ok)(Life Live)).
Qed.
Local Opaque Yi evaluate.
Lemma Ye05(s u:state 64 F)f args b ls rt res:code s=Yi ->
QJ.entry_call s f args b ls rt ->YaB9 f=true ->
evaluate(b,set_locals ls(dec_clock s))=(res,u) ->
FLOOKUP(globals u)YVV=FLOOKUP(globals s)YVV.
Proof.
intros C Enter Pure Run;pose proof(Yzm _ _ closed_frame_ptr _ _ _ _ _ _ C Enter Pure)as B.
exact(Yaze b(set_locals ls(dec_clock s))u res C B Run).
Qed.
Lemma YkNp k sh f args q(s u:state 64 F)b ls rt val live:
code s=Yi ->reached root start(DecCall k sh f args q)s ->YcWv live s ->
QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
YcWv(Ydhl live k f args)(set_var k val(set_locals(locals s)u)).
Proof.
intros C Site Life Enter Run Q;pose proof(evaluate_clock _ _ _ _ Run)as Spent;change(clock u<=clock s-1)in Spent.
unfold Ydhl in Q;apply orb_true_iff in Q as[Capture|Pass].
- unfold Yg2B in Capture;apply andb_true_iff in Capture as[Pair A];apply andb_true_iff in Pair as[Fn Key].
apply bool_decide_spec in Fn,Key;subst f k;destruct args;[|discriminate A].
pose proof(YjCq ScratchMark _[]_ _ _ s u val eq_refl eq_refl C Enter Run)as Mark.
pose proof Enter as(vs & A0 & L0 & Tick).
exists s,sh,q,val;split;[exact Site|split;[change(clock u<clock s);lia|split]].
+ exact(Ye05 s u(strlit "scratch_mark") []b ls rt _ C Enter eq_refl Run).
+ split;[exact Mark|cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- apply andb_true_iff in Pass as[Both Pure];apply andb_true_iff in Both as[On Dif].
exact(Yb08 s u k val Dif ltac:(lia)(Ye05 s u f args b ls rt _ C Enter Pure Run)(Life On)).
Qed.
End Capture.
End QcS1.

Module Qdie.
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
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qah.
Import QmT.
Import Qj5.
Import QcS1.
Local Opaque guestAst.
Lemma YgjL {F} (s:state 64 F)f args b ls sh:code s=Yi ->
QJ.entry_call s f args b ls sh ->check_live(Yb50 f)b=true.
Proof.
intros C(vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof guest_live_mark_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Section Path.
Context {F:Type} (root:prog 64) (start:state 64 F).
Let Life:=YcWv root start.
Lemma YfzC(s:state 64 F)f args b ls sh live:code s=Yi ->
QJ.entry_call s f args b ls sh ->Ych1 live f args=true ->Life live s ->
Life(Yb50 f)(set_locals ls(dec_clock s)).
Proof.
intros C Enter Check Old Fwd;unfold Ych1 in Check;rewrite Fwd in Check;apply andb_true_iff in Check as[_ Q].
change((live && match args with[_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)%bool=true)in Q.
apply andb_true_iff in Q as[On Q];destruct args as[|x[|y[|z[|e[|a xs]]]]];try discriminate Q.
destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;rewrite Q in Enter.
unfold Yb50 in Fwd;apply bool_decide_spec in Fwd;subst f.
destruct(Yk43 s x y z(Var Local mark_key)b ls sh Enter C)as(v & Eval & M).
apply(YcYn root start s);[cbn[clock set_locals dec_clock set_clock];lia|reflexivity| |exact(Old On)].
change(FLOOKUP ls mark_key=FLOOKUP(locals s)mark_key);change(FLOOKUP(locals s)mark_key=Some v)in Eval;rewrite Eval;exact M.
all:try(destruct e;try destruct v;discriminate Q).
Qed.
Variable Checked:check_live false root=true.
Variable Code:code start=Yi.
Theorem Yjhv p s:reached root start p s ->exists live,check_live live p=true /\ Life live s.
Proof.
intro Site;induction Site.
- exists false;split;[exact Checked|discriminate].
- destruct IHSite as(live & Q & Lives);pose proof(YN _ _ Code _ _ Site)as C.
destruct H;cbn[check_live]in Q.
+ exists(live &&YbX2 x);split;[exact Q|intro Hk;apply andb_true_iff in Hk as[On Dif];exact(Yb08 root start s s x val Dif(N.le_refl _)eq_refl(Lives On))].
+ exists live;apply andb_true_iff in Q;tauto.
+ exists(live &&Ycqy p);apply andb_true_iff in Q;split;[tauto|exact(YgjG root start p s u live None C Lives H I)].
+ exists live;apply andb_true_iff in Q;destruct(negb _);tauto.
+ exists(Yb50 f);split;[exact(YgjL s _ _ _ _ _ C H)|].
eapply(YfzC s f args body ls rt live C H);[|exact Lives].
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
+ exists(Yb50 f);split;[exact(YgjL s _ _ _ _ _ C H)|apply andb_true_iff in Q as[QC _];exact(YfzC s f args body ls rt live C H QC Lives)].
+ exists(live &&Ycqy p);split;[exact Q|intro On].
apply andb_true_iff in On as[On _];apply(YcYn root start s);[cbn[clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+ exists(live &&Ycqy p);split.
* cbn[check_live];rewrite <-Bool.andb_assoc,Bool.andb_diag;exact Q.
* apply(YgjG root start p(dec_clock s)u live r C);[intro On|exact H2|destruct H3 as[->| ->];exact I].
apply(YcYn root start s);[cbn[clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+ exists(live &&YbX2 key &&YaB9 f);apply andb_true_iff in Q;split;[tauto|].
intro Pass;apply andb_true_iff in Pass as[Pair Pure];apply andb_true_iff in Pair as[On Dif].
pose proof(evaluate_clock _ _ _ _ H0)as Time;change(clock u<=clock s-1)in Time.
exact(Yb08 root start s u key exn Dif ltac:(lia)(Ye05 s u f args body ls rt _ C H Pure H0)(Lives On)).
+ exists(Ydhl live key f args);apply andb_true_iff in Q;split;[tauto|eapply(YkNp root start);eassumption].
Qed.
End Path.
End Qdie.

Module Qwu.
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
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qah.
Import QmT.
Import Qj5.
Import QcS1.
Import Qou Qdie Qao QjC Qaw Qjm.
Local Opaque Yi guestAst evaluate.
Lemma YkFY p live:check_live live p=true ->
YJ p(strlit "scratch_release")[Var Local mark_key] ->live=true.
Proof.
destruct p;cbn[YJ];try contradiction;intros Q[-> ->];cbn[check_live]in Q.
- assert(K:Ych1 live(strlit "scratch_release")[Var Local mark_key]=true).
{ destruct o as[[dst[[tag[key h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto. }
change((live && true)%bool=true)in K;apply andb_true_iff in K;tauto.
- apply andb_true_iff in Q as[K _];change((live && true)%bool=true)in K;apply andb_true_iff in K;tauto.
Qed.
Lemma YeZy {F} root(start s:state 64 F)p b ls sh w:code start=Yi ->check_live false root=true ->
reached root start p s ->YJ p(strlit "scratch_release")[Var Local mark_key] ->
QJ.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->
Ya(set_locals ls(dec_clock s))(strlit "m")w ->
exists st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[]tail)st /\clock s<clock st /\
FLOOKUP(globals s)YVV=FLOOKUP(globals st)YVV /\FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord w).
Proof.
intros C Root Site Call(vs & Args & Lookup & Clock)M.
destruct(Yjhv root start Root C p s Site)as(live & Q & Life).
destruct(Life(YkFY _ _ Q Call))as(st & sh0 & tail & v & Capture & Early & Frame & Sp & V).
cbn[OPT_MMAP eval]in Args;rewrite V in Args;injection Args as <-.
rewrite(YN _ _ C _ _ Site)in Lookup.
destruct(QbL.YdY _ _ _ _ _ _ _ _(release_lookup ScratchMark)Lookup)as(m & Pair & Local & _).
change(FLOOKUP ls(strlit "m")=Some(ValWord w))in M;rewrite M in Local;injection Local as <-.
injection Pair as ->;exists st,sh0,tail;auto.
Qed.
Theorem Ygh9 {F} root(start s:state 64 F)p b ls sh w hp fp sp:
code start=Yi ->check_live false root=true ->reached root start p s ->
YJ p(strlit "scratch_release")[Var Local mark_key] ->
QJ.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->
Ya(set_locals ls(dec_clock s))(strlit "m")w ->YaL s hp fp sp ->
(forall st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->
clock s<clock st ->Y7 st) ->YdUf fp w.
Proof.
intros C Check Path Here Enter M(_ & Fp & _)Prior.
destruct(YeZy root start s p b ls sh w C Check Path Here Enter M)as(st & shape & tail & Site & Early & Frame & Scratch).
destruct(Prior _ _ _ Site Early)as(h & f & top & (_ & F0 & S) & _ & _ & _ & Ord & End0 & _ & _ & Align).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr"))in Frame.
rewrite Fp,F0 in Frame;injection Frame as ->;rewrite Scratch in S;injection S as <-;exact(conj Ord(conj End0 Align)).
Qed.
End Qwu.

Module Qzx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Local Opaque guestAst Yi evaluate.
Import QvP QEy QxT Qaf.
Definition Yh0W(p:prog 64):=match p with DecCall k sh f args _=>is_mark k sh f args sk(strlit "scratch_mark")|_=>false end.




Section Observers.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:Yb8L root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(YaE observe YlE)(functions guestAst)=true.


End Observers.


Import QbK QY.
End Qzx.

Module QML.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Local Opaque guestAst Yi evaluate.
Import QvP QEy QxT Qaf.
Import Qzx Qcz QjZ QlA QvJ Q7Q QaC QY.
Definition Ya5N {F} (start limit:state 64 F)scratch frame:=
exists p launch args,reached QG.entry_call start p launch /\YJ p(strlit "start_child")args /\
clock limit<=clock launch /\Ya launch sk scratch /\Ya launch fk frame.
Lemma Yjpp {F} (start limit:state 64 F)scratch frame:
panSem.code start=Yi ->Ya5N start limit scratch frame ->
exists old,Yegg start old /\clock limit<clock old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord scratch) /\
FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord frame).
Proof.
intros C(p & launch & args & Path & Here & Time & Sm & Fr);destruct(YeWj start _ _ C Path)as(mode & Q & Ob).
assert(Legal:admissible mode(strlit "start_child")args=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[QvP.checked]in Q.
- destruct o as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto. }
destruct(YeD1 _ _ Legal)as(-> & _).
destruct Ob as(old & sp & fp & Cap & T & S & P & W & V);unfold Ya in Sm,Fr,W,V.
rewrite Sm in W;injection W as <-;rewrite Fr in V;injection V as <-;exists old;split;[exact Cap|split;[lia|auto]].
Qed.
End QML.

Module QB2.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Lemma Ya3y {F} key sh e q(s t:state 64 F)v :
evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof. intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & X & B & ->);exists x,u;auto. Qed.
Theorem YlU3 {F} (s t:state 64 F)child rec parent previous kind msg ret :
code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
Yiq s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent & Prev & Kind & Msg)NotCreate E.
destruct(Ya3y _ _ _ _ _ _ _ E)as(r & z & R & Body & M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as <-.
destruct(Ya3y _ _ _ _ _ _ _ Body)as(c & z' & C & Body' & M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(Ya3y _ _ _ _ _ _ _ E)as(val & z & V & T & Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(Ya3y _ _ _ _ _ _ _ Body')as(refund & rz & ReadRefund & RefundBody & RM).
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YDy st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(Ya3y _ _ _ _ _ _ _ Body')as(val & z & _ & T & Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec /\ Ya entry(strlit "child")child /\
Ya entry(strlit "kind")kind /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re & Ch & K & M & P).
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body';cbn[evaluate_body]in Body'.
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity. }
rewrite Skip in Body';change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body';cbn iota in Body';rewrite(evaluate_eqn panLang.Skip)in Body'.
apply(YbkU _ _ _ entry _ _ _ P)in Body'.
set(pstate:=set_global(strlit "ev") (ValWord parent)entry)in *.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.

lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YDy pstate rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(YaNS st last _ Code Body')as(Gev & Gcur);
assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QB2.

Module QCC.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import QB2 Qow QcW Qbw QbU QpY.
Definition YaH5 {F} (start s:state 64 F)rec:=
exists scratch frame,Yj s rec 48=panSem.Word scratch /\Yj s rec 56=panSem.Word frame /\Ya5N start s scratch frame.
Lemma Ygql {F} (start s t:state 64 F)rec:
YaH5 start s rec ->clock t<=clock s ->
Yj t rec 48=Yj s rec 48 ->Yj t rec 56=Yj s rec 56 ->YaH5 start t rec.
Proof.
intros(scratch & frame & A & B & p & launch & args & Site & Here & Time & Words)Before S M.
exists scratch,frame;split;[congruence|split;[congruence|exists p,launch,args;split;[exact Site|split;[exact Here|split;[lia|exact Words]]]]].
Qed.
End QCC.

Module QiR.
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
Definition Yky:exp 64:=Cmp Equal(Ya7(strlit "cur_cont")16)(panLang.Const(n2w 0)).
Definition YdCz(e:exp 64):=match e with
|Cmp Equal(panLang.Load One(Op Add[Var Global k;panLang.Const i]))(panLang.Const z)=>bool_decide(k=strlit "cur_cont" /\i=n2w 16 /\z=n2w 0)
|_=>false end.
Lemma Yjny e:YdCz e=true ->e=Yky.
Proof. unfold YdCz;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H as(-> & -> & ->);reflexivity. Qed.
Definition YbIH f:=bool_decide(f=strlit "finish_child").
Definition YdxU mode f:=negb(YbIH f)||mode.
Fixpoint guard_check mode(p:prog 64):=match p with
|Dec k sh e q=>(negb(Ycx1 k sh e)||mode) &&guard_check mode q
|Seq a b=>guard_check false a &&guard_check false b
|If e a b=>guard_check false a &&guard_check(YdCz e)b
|While _ q=>guard_check false q
|DecCall _ _ f _ q=>YdxU mode f &&guard_check false q
|panLang.Call h f _=>YdxU mode f && match h with Some(_,Some(_,(_,q)))=>guard_check false q|_=>true end
|_=>true end.
Definition YfCg(d:funname*(list(varname*shape)*(prog 64*shape))):=guard_check(YbIH(fst d))(fst(snd(snd d))).
Example kind_guard_program:forallb YfCg(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yjnx rows f ps b rt:
FLOOKUP(FUPDATE_LIST FEMPTY rows)f=Some(ps,(b,rt)) ->
forallb YfCg rows=true ->guard_check(YbIH f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _))Check _ Found).
Qed.
Local Opaque guestAst.
Local Transparent Yi.
Lemma YgfN {F} (s:state 64 F)f args b ls sh:code s=Yi ->
QJ.entry_call s f args b ls sh ->guard_check(YbIH f)b=true.
Proof.
intros C(vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(Yjnx(functions guestAst)f ps q rt D kind_guard_program).
Qed.
Local Opaque Yi.
End QiR.

Module Qky.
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
Import QiR.
Definition YdmX {F} m(s:state 64 F):=m=true ->eval s Yky=Some(ValWord(n2w 0)).
Lemma YfCW {F} mode f ls(s:state 64 F):YdxU mode f=true ->YdmX mode s ->YdmX(YbIH f)(set_locals ls(dec_clock s)).
Proof. unfold YdxU,YdmX;destruct(YbIH f),mode;cbn;congruence ||auto. Qed.
Lemma Ykr1 {F} (start:state 64 F)p s:code start=Yi ->reached QG.entry_call start p s ->
exists mode,guard_check mode p=true /\YdmX mode s.
Proof.
intros C Site;induction Site.
- exists false;split;[reflexivity|discriminate].
- destruct IHSite as(m & Q & Ob);pose proof(YN _ _ C _ _ Site)as Cs;destruct H;cbn[guard_check]in Q.
+ exists m;apply andb_true_iff in Q;split;[tauto|exact Ob].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ apply andb_true_iff in Q as(A & B);destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists false;split;[exact A|discriminate].
* exists(YdCz g);split;[exact B|intro Yes;apply Yjny in Yes;subst g;apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;assumption].
+ exists(YbIH f);split;[exact(YgfN _ _ _ _ _ _ Cs H)|apply(YfCW m);[apply andb_true_iff in Q;tauto|exact Ob]].
+ exists(YbIH f);split;[exact(YgfN _ _ _ _ _ _ Cs H)|apply(YfCW m);[apply andb_true_iff in Q;tauto|exact Ob]].
+ exists false;split;[exact Q|discriminate].
+ exists false;split;[reflexivity || exact Q|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+ exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
Qed.
Theorem Yksu {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start finish_body s ->
eval s Yky=Some(ValWord(n2w 0)).
Proof.
intros C R;destruct(Ykr1 _ _ _ C R)as([|] & Q & Obs);[exact(Obs eq_refl)|discriminate Q].
Qed.
Theorem YWs {F}(start s:state 64 F)rec:code start=Yi ->reached QG.entry_call start finish_body s ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
exists kind,Yj s rec 16=panSem.Word kind /\kind<>n2w 0.
Proof.
intros C At Cur;pose proof(Yksu _ _ C At)as G.
unfold Yky in G;cbn[eval]in G.
destruct(eval s(Ya7(strlit "cur_cont")16))as[[[kind]| | ]|]eqn:L;try discriminate G.
exists kind;split;[exact(Ym5 _ _ _ _(Ydy s _ rec 16 Cur)L)|intros ->;discriminate G].
Qed.
End Qky.

Module Qkc.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import QB2 Qow QcW Qbw QbU QpY.
Import QCC Qky.
Inductive launch_chain {F} (start s:state 64 F) (root:word 64):word 64->list(word 64)->Prop:=
|launch_root:Yj s root 16=panSem.Word(n2w 0) ->launch_chain start s root root[]
|launch_child rec prev kind tail:Yj s rec 8=panSem.Word prev ->Yj s rec 16=panSem.Word kind ->
kind<>n2w 0 ->YaH5 start s rec ->launch_chain start s root prev tail ->launch_chain start s root rec(rec::tail).




Definition YdCX root(stack:list(word 64))(P:word 64->Prop):=P(root+n2w 16)%w /\forall rec,List.In rec stack ->
forall off,List.In off[8;16;48;56] ->P(rec+n2w off)%w.
Lemma Yd2G {F}(start s t:state 64 F)root rec stack:
launch_chain start s root rec stack ->clock t<=clock s ->
YdCX root stack(fun a=>memory t a=memory s a) ->launch_chain start t root rec stack.
Proof.
intros Chain Time;induction Chain;intros(Root & Cells).
- constructor;unfold Yj in *;congruence.
- assert(Keep:forall i,List.In i[8;16;48;56] ->Yj t rec i=Yj s rec i)by(exact(Cells rec(or_introl eq_refl))).
eapply(launch_child _ _ _ rec prev kind);[rewrite Keep by(cbn;auto);assumption|rewrite Keep by(cbn;auto);assumption|assumption| |].
+ apply(Ygql _ s _ _ H2 Time);apply Keep;cbn;auto.
+ apply IHChain;split;[exact Root|intros r In;exact(Cells r(or_intror In))].
Qed.
End Qkc.

Module Qjq.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import QB2 Qow QcW Qbw QbU QpY.
Import QaX QcE Qap.
Fixpoint no_body_return(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>no_body_return a &&no_body_return b
|Dec _ _ _ b=>no_body_return b
|panLang.Call(Some(None,Some(_,(_,h))))_ _=>no_body_return h
|_=>falls_through p end.
Lemma Ybhx {F} p:no_body_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[no_body_return];try solve[intros H st fin rv R;exact(Yih _ H _ _ _ R)].
- intros H st fin rv R;destruct(returned_decl _ _ _ _ _ _ _ R)as(x & u & _ & B & _);exact(IH p H _ _ _ B).
- intros H st fin rv R;apply Bool.andb_true_iff in H as(A & B);rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection R as -> _;exact(IH p1 A _ _ _ L)|exact(IH p2 B _ _ _ R)].
- intros H st fin rv R;apply Bool.andb_true_iff in H as(A & B);rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval st e)as[[[w]| | ]|];try discriminate R;destruct(negb _);[exact(IH p1 A _ _ _ R)|exact(IH p2 B _ _ _ R)].
- destruct o as[[[dst|][[tag[key h]]|]]|];try solve[intros H st fin rv R;exact(Yih _ H _ _ _ R)].
intros H st fin rv R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(extra.OPT_MMAP _ _)in R;[|discriminate R];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in R;[|discriminate R].
destruct(clock st=?0)in R;[discriminate R|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[o|]z]in R;[destruct o|];try discriminate R;try solve[destruct(negb _)in R;discriminate R].
destruct(bool_decide _)in R;[|discriminate R];destruct(FLOOKUP _ _)in R;[|discriminate R];destruct(_ && _)%bool in R;[|discriminate R];exact(IH h H _ _ _ R).
Qed.
Definition Yco:=match drop_declarations 11(Yh guestFn_finish_child)with Seq q _=>q|_=>panLang.Skip end.
Example creation_prefix_returns: no_body_return Yco=true.
Proof. vm_compute;reflexivity. Qed.
End Qjq.

Module QQ2.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Theorem YlU6 {F} (s t:state 64 F)child rec parent previous kind msg ret :
code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
Yiq s rec parent previous kind msg -> (forall en:state 64 F,memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->
YeI Yco en(rec+n2w 8)%w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent & Prev & Kind & Msg)ParentSlot E.
destruct(Ya3y _ _ _ _ _ _ _ E)as(r & z & R & Body & M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as <-.
destruct(Ya3y _ _ _ _ _ _ _ Body)as(c & z' & C & Body' & M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(Ya3y _ _ _ _ _ _ _ E)as(val & z & V & T & Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(Ya3y _ _ _ _ _ _ _ Body')as(refund & rz & ReadRefund & RefundBody & RM).
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YDy st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(Ya3y _ _ _ _ _ _ _ Body')as(val & z & _ & T & Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec /\ Ya entry(strlit "child")child /\
Ya entry(strlit "kind")kind /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with Yco in Body';
destruct(Ydl Yco rest entry _ _(Ybhx _ creation_prefix_returns)Body')as(mid & Pre & After)end.
clear Body';rename After into Body'.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylc(strlit "rec")Yco eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylc(strlit "parent")Yco eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ unfold Yj;rewrite(YgH Yco entry(rec+n2w 8)%w Code(ParentSlot entry eq_refl Re K) (Yco,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YbkU _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in *.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.

lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YDy pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(YaNS st last _(eq_trans Cm Code)Body')as(Gev & Gcur);
assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QQ2.

Module Qok.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Definition YdEq {F}(start s:state 64 F):=exists root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\launch_chain start s root rec stack.
End Qok.

Module QagB.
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
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Definition YiKK:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"main";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"].
Definition YdlT f:=negb(existsb(fun k=>bool_decide(f=k))YiKK).
Example finish_callers_closed:forallb(YaE finish_header YdlT)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example step_excludes_finish:excludes_site finish_header YdlT Ygf=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yf0G {F}(s t:state 64 F):code s=Yi ->~reached Ygf s finish_body t.
Proof. intros C R;discriminate(YaT finish_header YdlT finish_callers_closed Ygf s finish_body t C step_excludes_finish R). Qed.
End QagB.

Module QLA.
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
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Definition Yy9:=match Ybv with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YG5:=match Ybv with If _ p _=>p|_=>panLang.Skip end.
Lemma Yiu3 {F}(s u:state 64 F):Ya s(strlit "done")(n2w 0) ->~reached Ybv s finish_body u.
Proof.
intros D R;change(reached(If Yy9 YG5 panLang.Skip)s finish_body u)in R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Edge & More)];[discriminate Bad|];inversion Edge;subst.
assert(Off:eval t Yy9=Some(ValWord(n2w 0)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite D;reflexivity).
match goal with H:eval t Yy9=Some(ValWord ?w) |- _=>rewrite Off in H;injection H as <- end.
change(reached panLang.Skip t finish_body u)in More;destruct(Ya5 _ _ _ _ More)as[(Bad & _)|(a & v & Step & _)];[discriminate Bad|inversion Step].
Qed.
Lemma Yg3F {F}(s mid u:state 64 F):code s=Yi ->evaluate(Ygf,Ya2 s)=(None,mid) ->
reached Ybv mid finish_body u ->Yl mid=Yl s.
Proof.
intros C Select At;destruct(YaQ YI Ygf(Ya2 s))as(j & J).
destruct(YaBe _ _ _ Select J)as[(_ & Same & _)|(pc & z & n & _ & Call & N & -> & _)].
- exact Same.
- exfalso;eapply Yiu3;[|exact At].
assert(D:Ya z(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)z n C Call N);unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcP,Ya;cbn[set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QLA.

Module Qh8.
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
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import Qoc QiR.
Definition excludes_finish:=excludes_site finish_header YdlT.
Lemma Ycmn {F} p(s t:state 64 F):code s=Yi ->excludes_finish p=true ->~reached p s finish_body t.
Proof. intros C Q R;discriminate(YaT _ _ finish_callers_closed p s finish_body t C Q R). Qed.
Definition Yetr:=match finish_body with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example finish_suffix_excludes:excludes_finish Yetr=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiLe {F}(s t:state 64 F):code s=Yi ->reached finish_body s finish_body t ->t=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & ->)|(q & u & E & Tail)];[reflexivity|].
change(child_run(Dec(strlit "rec")One(Var Global(strlit "cur_cont"))Yetr)s q u)in E;inversion E;subst;exfalso;lazymatch type of Tail with reached _ ?st _ _=>exact(Ycmn Yetr st t C finish_suffix_excludes Tail)end.
Qed.
Definition Ywz:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]:prog 64.
Definition YGZ:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err2",Ywz))))(strlit "finish_child")[].
Definition YfB:=Dec(strlit "err2")One(panLang.Const(n2w 0))YGZ.
Definition YXe:=If Yky YoH YfB.
Example choose_child_shape:YG5=Seq panLang.Skip(Seq(panLang.Call(Some(None,None))(strlit "frame_epilogue")[])YXe).
Proof. reflexivity. Qed.
Lemma YjiU {F}(s t:state 64 F):code s=Yi ->reached YGZ s finish_body t ->Yx t=Yx s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold YGZ in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C finish_decl L)as -> end.
lazymatch type of Tail with reached finish_body ?entry _ _=>pose proof(YiLe entry t C Tail)as -> end;reflexivity.
- exfalso;lazymatch type of Tail with reached _ ?st _ _=>refine(Ycmn Ywz st t _ eq_refl Tail)end.
lazymatch goal with H:evaluate(_,_)=(Some(Exception _ _),?st) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end.
Qed.
Lemma YfDs {F}(s t:state 64 F):code s=Yi ->reached YXe s finish_body t ->Yx t=Yx s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|];unfold YXe in Edge;inversion Edge;subst.
match goal with H:eval _ Yky=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0)))in Tail end.
- exfalso;exact(Ycmn YoH _ _ C eq_refl Tail).
- destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & v & E & More)];[discriminate Bad|];unfold YfB in E;inversion E;subst.
lazymatch type of More with reached YGZ ?st _ _=>exact(YjiU st t C More)end.
Qed.
End Qh8.

Module Qep.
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
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QbU QpY Qh8 Qkc QaN Qce Qah Qoc Qav.
Definition epilogue_call:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].




Lemma YfDS {F}(s u:state 64 F):code s=Yi ->reached Ybv s finish_body u ->
exists t,evaluate(epilogue_call,s)=(None,t) /\reached YXe t finish_body u.
Proof.
intros C R;change(reached(If Yy9 YG5 panLang.Skip)s finish_body u)in R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with H:eval _ Yy9=Some(ValWord ?w) |- _=>destruct(negb(bool_decide(w=n2w 0)))in Tail end.
2:exfalso;exact(Ycmn panLang.Skip _ _ C eq_refl Tail).
rewrite choose_child_shape in Tail.
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & mid & E & More)];[discriminate Bad|];inversion E;subst.
- exfalso;exact(Ycmn panLang.Skip _ _ C eq_refl More).
- match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
destruct(Ya5 _ _ _ _ More)as[(Bad & _)|(b & v & E2 & Rest)];[discriminate Bad|];inversion E2;subst.
+ exfalso;exact(Ycmn epilogue_call _ _ C eq_refl Rest).
+ eexists;split;eassumption.
Qed.
End Qep.

Module QIh.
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
Import QjZ QKa QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QbU QpY Qh8 Qkc QaN Qce Qah Qoc Qav.
Import QiR QaY QbN Qbd Qep QaC QqQ.
Lemma Yatr {F}(s t:state 64 F):evaluate(YoH,s)=(None,t) ->Ya t(strlit "go")(n2w 0).
Proof.
intros E;destruct(Ya3 _ _ _ _ E)as(x & _ & More);destruct(Ya3 _ _ _ _ More)as(y & _ & Assign).
destruct(YcU _ _ _ _ Assign)as(v & [= <-] & ->);apply YaS.
Qed.
Lemma Yh8C {F}(s t:state 64 F):evaluate(YXe,s)=(None,t) ->
~Ya t(strlit "go")(n2w 0) ->
exists u,evaluate(YGZ,set_var(strlit "err2")(ValWord(n2w 0))s)=(None,u) /\t=YcP s u(strlit "err2").
Proof.
intros E Again;unfold YXe in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yky)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[exfalso;apply Again;exact(Yatr _ _ E)|].
destruct(YdH _ _ _ _ _ _ E)as(x & u & [= <-] & Call & End);exists u;auto.
Qed.
Theorem continuing_cleanup {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybv,s)=(None,t) ->
~Ya t(strlit "go")(n2w 0) ->
exists mid u,evaluate(epilogue_call,s)=(None,mid) /\evaluate(YGZ,set_var(strlit "err2")(ValWord(n2w 0))mid)=(None,u) /\t=YcP mid u(strlit "err2").
Proof.
intros Done E Again;change(evaluate(If Yy9 YG5 panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(On:eval s Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite choose_child_shape in E.
destruct(Ya3 _ _ _ _ E)as(z & Skip & Work);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ya3 _ _ _ _ Work)as(mid & Epi & B);destruct(Yh8C _ _ B Again)as(u & Call & Eq);exists mid,u;auto.
Qed.
End QIh.

Module QiT.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qok.
Definition Yjq {F}(s u:state 64 F)pc:=YcP s
(YcP(Ya2 s)(YcP(set_var(strlit "pc")pc(Ya2 s))u(strlit "err"))(strlit "pc"))(strlit "done").
Theorem YbhF {F}(s t:state 64 F):code s=Yi ->evaluate(YU,s)=(None,t) ->
((exists mid fin,evaluate(Ygf,Ya2 s)=(None,mid) /\Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s /\
evaluate(Ybv,mid)=(None,fin) /\t=YcP s fin(strlit "done")) \/
(exists pc u,eval s(Ya7(strlit "ev")0)=Some pc /\evaluate(Yz,Ybj(Ya2 s)pc)=(None,u) /\
t=Yjq s u pc)).
Proof.
intros C E;destruct(YaQ YI YU s)as(k & W).
destruct(YatD _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(YaaR _ _ _ _ _ Body B)as(mid & j & h & Select & J & Finish & H & ->).
destruct(YaBe _ _ _ Select J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin;auto 8.
- right;destruct(YQv _ _ Call)as(byte & Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)u n C Call N).
unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in * end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcP,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YbY6 last fin h Dl Finish H)as(-> & ->).
exists pc,u;split;[exact Pc|split;[exact Call|reflexivity]].
Qed.
End QiT.

Module QBO.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QiT QJ Qaa QbN Qbd.
Lemma Yfax {F} root(start s t:state 64 F)g q:
reached root start(If g Ybuu q)s ->evaluate(If g Ybuu q,s)=(None,t) ->
t=set_var(strlit "done")(ValWord(n2w 1))s \/reached root start q s /\evaluate(q,s)=(None,t).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
pose proof(branch_run(F:=F)g Ybuu q s w G)as B;destruct(negb _)in B,Run.
- destruct(YcU _ _ _ _ Run)as(x & [= <-] & ->);left;reflexivity.
- right;split;[eapply reached_child;eassumption|exact Run].
Qed.
Lemma YaR0 {F} root(start s t:state 64 F)k sh e q:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(None,t) ->
exists x u,eval s e=Some x /\reached root start q(set_var k x s) /\evaluate(q,set_var k x s)=(None,u) /\t=YcP s u k.
Proof.
intros At E;pose proof E as R;destruct(YdH _ _ _ _ _ _ E)as(x & u & X & Body & ->).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite X in R;destruct(bool_decide _)eqn:Sh in R;[apply bool_decide_spec in Sh|discriminate R].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem YdV1 {F} root(start s t:state 64 F):
reached root start Ygf s ->evaluate(Ygf,s)=(None,t) ->
(Ya t(strlit "done")(n2w 1) /\Yl t=Yl s) \/
exists pc u,eval s(Ya7(strlit "ev")0)=Some pc /\reached root start Yz(Ybj s pc) /\
evaluate(Yz,Ybj s pc)=(None,u) /\t=YcP s(YcP(set_var(strlit "pc")pc s)u(strlit "err"))(strlit "pc").
Proof.
intros At Run;destruct(Yfax _ _ _ _ _ _ At Run)as[->|(A & T)];[left;split;[apply YaS|reflexivity]|].
destruct(Yfax _ _ _ _ _ _ A T)as[->|(B & V)];[left;split;[apply YaS|reflexivity]|].
destruct(YaR0 _ _ _ _ _ _ _ _ B V)as(pc & z & Pc & D & Q & ->).
destruct(Yfax _ _ _ _ _ _ D Q)as[->|(H & Next)].
{ left;split;[|reflexivity];unfold Ya,YcP;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "pc"));rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;reflexivity. }
destruct(YaR0 _ _ _ _ _ _ _ _ H Next)as(x & u & [= <-] & Reach & Call & ->).
right;exists pc,u;auto.
Qed.
End QBO.

Module QM0.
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
Import QjZ QKa QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QbU QpY Qh8 Qkc QaN Qce Qah Qoc Qav.
Import QiR QaY QbN Qbd Qep QaC QqQ.
Import QIh QBO.
Lemma YeLQ {F} root(start s t:state 64 F)g p q:reached root start(If g p q)s ->evaluate(If g p q,s)=(None,t) ->
(reached root start p s /\evaluate(p,s)=(None,t)) \/(reached root start q s /\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run g p q s w G)as Step;destruct(negb _)in Step,E;[left|right];split;try exact E;eapply reached_child;eassumption.
Qed.
Theorem Ykr6 {F} root(start s t:state 64 F):reached root start Ybv s ->
Ya s(strlit "done")(n2w 1) ->evaluate(Ybv,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->
exists mid u,let call:=set_var(strlit "err2")(ValWord(n2w 0))mid in evaluate(epilogue_call,s)=(None,mid) /\
reached root start YGZ call /\evaluate(YGZ,call)=(None,u) /\t=YcP mid u(strlit "err2").
Proof.
intros At Done E Again.
assert(On:eval s Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
pose proof(branch_run Yy9 YG5 panLang.Skip s _ On)as Arm.
change(child_run Ybv s YG5 s)in Arm.
assert(W:reached root start YG5 s)by(eapply reached_child;eassumption).
change(evaluate(If Yy9 YG5 panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite On in E;change(evaluate(YG5,s)=(None,t))in E.
rewrite choose_child_shape in W,E;destruct(Ya3 _ _ _ _ E)as(z & Skip & Work);pose proof Skip as S;rewrite evaluate_eqn in S;injection S as <-.
assert(N:reached root start(Seq epilogue_call YXe)s)by(eapply reached_child;[exact W|eapply seq_right_run;exact Skip]).
destruct(Ya3 _ _ _ _ Work)as(mid & Epi & Do).
assert(K:reached root start YXe mid)by(eapply reached_child;[exact N|eapply seq_right_run;exact Epi]).
destruct(YeLQ _ _ _ _ _ _ _ K Do)as[(_ & R)|(Visit & Body)];[exfalso;apply Again;exact(Yatr _ _ R)|].
destruct(YaR0 _ _ _ _ _ _ _ _ Visit Body)as(x & u & [= <-] & Hit & Invoke & End).
exists mid,u;auto.
Qed.
End QM0.

Module Qox.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QiT QJ Qaa QbN Qbd.
Import QBO.
Theorem Ya5x {F} root(start s t:state 64 F):
code s=Yi ->reached root start YU s ->evaluate(YU,s)=(None,t) ->
(exists mid fin,reached root start Ybv mid /\evaluate(Ygf,Ya2 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s /\evaluate(Ybv,mid)=(None,fin) /\t=YcP s fin(strlit "done")) \/
(exists pc u,let call:=Ybj(Ya2 s)pc in reached root start Yz call /\
evaluate(Yz,call)=(None,u) /\t=Yjq s u pc).
Proof.
intros C At E;destruct(YaR0 _ _ _ _ _ _ _ _ At E)as(x & fin & [= <-] & Sq & B & ->).
destruct(Ya3 _ _ _ _ B)as(mid & Left & Right).
assert(Visit:reached root start Ygf(Ya2 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YdV1 _ _ _ _ Visit Left)as[(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaQ YI Yz(Ybj(Ya2 s)pc))as(n & N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)u n C Call N);
unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in * end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcP,Ya;cbn[set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaQ YI Ybv last)as(j & J);destruct(YbY6 _ _ _ Dl Right J)as(-> & _).
exists pc,u;auto.
Qed.
End Qox.

Module QaV.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK Qag Qac QaC.

Definition Yaf(r:option(result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
End QaV.

Module Q7B.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qok Qep.
Import Qca QM0 Qox QiT Qh8 QaK Qag Qac QaC.

Import QaV.
Import Qa1 Qbp Qce Qah Qbw QpY QbU Qkc.
Definition Y9D(op:N):=existsb(N.eqb op)[240;241;242;244;245;250].
Definition YhhN(p:prog 64):=match p with Raise _ _=>true|_=>false end.
Definition YggL n:=let op:=N.of_nat n in match YfR(n2w op)dispatcher with
|Some(_,Some p)=>Y9D op || (keeps_key(strlit "cur_cont")Yme p &&YoO p)
|_=>false end.
Example reflected_launch_routes:forallb YggL YyO=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfQL {F}(s:state 64 F)op:op<256 ->Ya s(strlit "op")(n2w op) ->
exists n p,YfR(n2w op)dispatcher=Some(n,Some p) /\evaluate(dispatcher,s)=evaluate(p,s) /\
(Y9D op=true \/keeps_key(strlit "cur_cont")Yme p=true /\YoO p=true).
Proof.
intros Bound Local;assert(In:List.In(N.to_nat op)YyO)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))reflected_launch_routes _ In)as Q;unfold YggL in Q;rewrite N2Nat.id in Q.
destruct(YfR(n2w op)dispatcher)as[[n[p|]]|]eqn:Route;try discriminate Q.
destruct(YkK _ _ _ Route s Local)as(_ & Eq & _).
exists n,p;split;[reflexivity|split;[exact Eq|]];apply orb_true_iff in Q;destruct Q as[A|B];[left;exact A|right;apply andb_true_iff;exact B].
Qed.


Definition Ygvz {F}(start s:state 64 F)p:=forall root rec stack,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
launch_chain start s root rec stack ->YdCX root stack(YeI p s).
End Q7B.

Module QahA.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.


Example dispatch_declaration:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)).
Proof. vm_compute;reflexivity. Qed.
End QahA.

Module QCW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbp QJ QU.
Open Scope N_scope.
Theorem YEN {F} op p n leaf root(start s:state 64 F):
YfR op p=Some(n,Some leaf) ->Ya s(strlit "op")op ->
reached root start p s ->reached root start leaf s.
Proof.
revert n;induction p;intros n R Word At;cbn[YfR]in R;try discriminate R.
- destruct(YcKy p1 p2);[injection R as _ <-;exact At|].
destruct(YfR op p1)as[[k[q|]]|]eqn:A;try discriminate R.
+ injection R as _ <-;eapply IHp1;[reflexivity|exact Word|eapply reached_child;[exact At|constructor]].
+ destruct(YfR op p2)as[[j[q|]]|]eqn:B;try discriminate R.
injection R as _ <-;eapply IHp2;[reflexivity|exact Word|].
eapply reached_child;[exact At|apply seq_right_run;exact(proj1(YkK _ _ _ A s Word))].
- destruct(dispatch_guard op e)as[b|]eqn:G;[|discriminate R].
pose proof(Yepk _ _ _ _ Word G)as V.
pose proof(branch_run e p1 p2 s _ V)as Branch.
destruct b;cbn in Branch;match type of R with context[YfR op ?body] =>
destruct(YfR op body)as[[j[q|]]|]eqn:A;try discriminate R;
injection R as _ <-;first[eapply IHp1;[reflexivity|exact Word|]|eapply IHp2;[reflexivity|exact Word|]];
eapply reached_child;[exact At|exact Branch]end.
- injection R as _ <-;exact At.
- injection R as _ <-;exact At.
Qed.
End QCW.

Module Qbr.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Definition YaU r:=match r with None=>True|_=>Yaf r end.
End Qbr.

Module QCx.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Definition YjiQ {F}(start:state 64 F)site f args:=forall s p ls rt r t,
reached QG.entry_call start site s ->YdEq start s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Yaf r ->YdEq start t.


Definition local_destination(dst:option(varkind*varname)):=match dst with Some(Global,_)=>false|_=>true end.
End QCx.

Module Qbv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaV Qbr QCx.
Open Scope N_scope.
Local Opaque evaluate.
Section preservation.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable invariant:state 64 F->Prop.
Hypothesis same:forall s t,Yx t=Yx s ->invariant s ->invariant t.
Definition YdX(p:prog 64):=forall s r t,reached root start p s ->
invariant s ->evaluate(p,s)=(r,t) ->YaU r ->invariant t.
Lemma YadS a b:YdX a ->YdX b ->YdX(Seq a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Left:reached root start a s)by(eapply reached_child;[exact At|constructor]).
destruct(evaluate(a,s))as[[x|]u]eqn:L in E.
- injection E as <- <-;exact(A _ _ _ Left Live L Flow).
- exact(B _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L)) (A _ _ _ Left Live L I)E Flow).
Qed.
Lemma YeSU e a b:YdX a ->YdX b ->YdX(If e a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| | ]|]eqn:V in E;try solve[injection E as <- <-;contradiction].
pose proof(branch_run e a b s w V)as Path;destruct(negb _)in E,Path;
first[exact(A _ _ _(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(B _ _ _(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma YdNf x sh e p:YdX p ->YdX(Dec x sh e p).
Proof.
intros P s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V in E;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in E;[apply bool_decide_spec in Shape|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Run in E;injection E as <- <-.
assert(Child:reached root start p en)by(eapply reached_child;[exact At|eapply dec_run;eassumption]).
pose proof(P _ _ _ Child(same s en eq_refl Live)Run Flow)as L.
match goal with |-invariant ?z=>exact(same u z eq_refl L)end.
Qed.
Definition YcC site f args:=forall s p ls rt r t,
reached root start site s ->invariant s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Yaf r ->invariant t.
Lemma YaC6 x sh f args p:
YcC(DecCall x sh f args p)f args ->YdX p ->YdX(DecCall x sh f args p).
Proof.
intros Fn Tail s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction];apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o z]eqn:P in E;injection E as <- <-.
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
assert(AtP:reached root start p en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(Tail _ _ _ AtP(same u en eq_refl Before)P Flow)as Last.
match goal with |-invariant ?res=>exact(same z res eq_refl Last)end.
- injection E as <- <-;match goal with |-invariant ?z=>exact(same u z eq_refl(Fn _ _ _ _ _ _ At Live Enter B Flow))end.
Qed.
Lemma YaYm dst f args:local_destination dst=true ->
YcC(panLang.Call(Some(dst,None))f args)f args ->YdX(panLang.Call(Some(dst,None))f args).
Proof.
intros Local Fn s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
destruct dst as[[[|]key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;
match goal with |-invariant ?z=>exact(same u z eq_refl Before)end.
- injection E as <- <-;match goal with |-invariant ?z=>exact(same u z eq_refl(Fn _ _ _ _ _ _ At Live Enter B Flow))end.
Qed.

End preservation.
End Qbv.

Module QWu.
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
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QhY.
Theorem YboS {F} (s t:state 64 F)ev rec tail amount ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+w2n amount=Ygp s((ev,rec)::tail).
Proof.
intros M(Ev & Cur & Ch)Place Amt Run;destruct(Yag3 _ _ _ Place)as(Room & Sep).
destruct(YI8 s t ev ret Ev Run)as(G & Writes).
assert(Outside:forall a,Yasi ev a ->memory t a=memory s a).
{ intros a H;apply Writes;apply(YSA ev a _ H Room);lia. }
assert(Eff:YcUy s t ev)by(split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|exact Outside]]).
destruct(Yd8q s t ev rec tail Ch Sep Eff)as(Next & Same).
destruct(Yj s ev 64)as[before]eqn:R.
assert(Dom:memaddrs s(ev+n2w 64)%w)by(apply(Yca _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(Y45 s t ev before amount ret Ev Amt(YeC _ ev 64 before Ev Dom R)Run)as(after & New & Debit).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact Next]]|].
change(YG7 t(ev,rec)+Ygp t tail+w2n amount=YG7 s(ev,rec)+Ygp s tail).
rewrite Same;unfold YG7,YgO,Ybh;cbn[fst snd];unfold Yj in *.
rewrite(Outside _(proj1 Sep 32 ltac:(cbv[YasX List.In];tauto))),New,R.
assert(Keep:forall i,i<280 ->i<>64 ->i<>184 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i Bound N64 N184;apply Writes;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(Keep 104 ltac:(lia)ltac:(lia)ltac:(lia)),(Keep 192 ltac:(lia)ltac:(lia)ltac:(lia));lia.
Qed.
Import Qag Qcv.
Lemma YcCQ {F} a e(s t:state 64 F)tag err:
evaluate(Store a e,s)<>(Some(Exception tag err),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x
| |-context[if ?b then _ else _]=>destruct b end;discriminate.
Qed.
Lemma Yafp {F} (s t:state 64 F)tag err:
code s=Yi -> evaluate(Yh guestFn_charge_gas,s)=(Some(Exception tag err),t) ->
Yx t=Yx s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[Yh guestFn_charge_gas body evaluate_body]in E.
destruct(eval s _)as[v|]eqn:V in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st)in E;destruct(evaluate(p,entry))as[o u]eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry))as[[res|]v1]eqn:Guard in Run;
[injection Run as -> <-;exact(Yf6 _ YgZ guard eq_refl entry v1 _ C Guard)|]end.
exfalso;do 2(rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>let v2:=fresh "next" in destruct(evaluate(Store a e,st))as[[res|]v2]eqn:Put in Run;
[injection Run as -> <-;exact(YcCQ a e st _ _ _ Put)|clear Put]end).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.
End QWu.

Module Qayg.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QZ.
Import QhY.
Import QWu QaF QaJ Qag Qap QiG QbF.
Lemma YgmW {F} a e(s:state 64 F)p w:
eval s a=Some(ValWord p) ->eval s e=Some(ValWord w) ->memaddrs s p ->exists t,evaluate(Store a e,s)=(None,t).
Proof.
intros Addr V D;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Addr,V;cbn[ValWord flatten mem_stores];unfold mem_store.
destruct(classical_dec _)as[In|Out];[eexists;reflexivity|contradiction].
Qed.
Theorem Yj9T {F} (s t:state 64 F)ev amount r:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(r,t) ->(exists v,r=Some(panSem.Return v)) \/ (exists tag err,r=Some(Exception tag err)) \/ Yx t=Yx s.
Proof.
intros M Frame Ev Amt E;assert(D:forall i,List.In i[64;184] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca _ _ _ M Frame);destruct I as[<-|[<-|[]]];vm_compute;congruence. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeC s ev 64 reg Ev(D _(or_introl eq_refl))R)as Read.
rewrite evaluate_eqn in E;cbn[Yh guestFn_charge_gas body evaluate_body]in E;change(eval s(Ya7(strlit "ev")64)=Some(ValWord reg))in Read;unfold Ya7,Yfl in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord reg))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in E;rewrite(evaluate_eqn(Seq x y))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
assert(Bal:Ya entry(strlit "gl")reg)by reflexivity.
assert(Cost:Ya entry(strlit "amount")amount)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amt).
rewrite Bal,Cost in E;cbn[ValWord]in E.
destruct(word_cmp Lower reg amount).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP _ _)in E;[destruct(_ && _)%bool in E|];injection E as <- <-;eauto.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Diff:eval entry(Op Sub[Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(reg-amount)%w))by(cbn[eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
destruct(YgmW _ _ entry _ _(Ydy entry _ ev 64 Ev)Diff(D _(or_introl eq_refl)))as(u & Put).
unfold Yfl in Put;rewrite Put in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(Ybi _ _ _ _ Put)as(Loc & Glob).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Glob;exact Ev).
assert(Au:Ya u(strlit "amount")amount)by(unfold Ya;rewrite Loc;exact Cost).
assert(Du:memaddrs u(ev+n2w 184)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put));apply D;cbn;auto).
destruct(YbE _ _ _ _ _ _(Ydy entry _ ev 64 Ev)Diff Put)as(_ & _ & Other).
assert(Pu:Yj u ev 184=panSem.Word spent)by(unfold Yj;rewrite Other by frame_offsets;exact P).
pose proof(Yapq u _ _ _ _(YeC u ev 184 spent Eu Du Pu) (Au:eval u(Var Local(strlit "amount"))=Some(ValWord amount)))as Sum.
destruct(YgmW _ _ u _ _(Ydy u _ ev 184 Eu)Sum Du)as(v & Add).
unfold Qhz.Yf3,Ya7,Yfl in Add;rewrite Add in E;cbn iota in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;lazymatch type of E with context[if ?b then _ else _]=>assert(B:b=true)by reflexivity;rewrite B in E end;injection E as <- _;eauto.
Qed.
Import Qs9.
Theorem YiDQ {F} (s t:state 64 F)ev rec tail amount r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(r,t) ->
YaK t ev rec tail /\
Ygp t((ev,rec)::tail)+(match r with Some(panSem.Return _)=>w2n amount|_=>0 end)=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Amt Run.
destruct(Yj9T s t ev amount r M(proj1 Place) (proj1 Ch)Amt Run)as[(v & ->)|[(tag & err & ->)|Same]].
- exact(YboS s t ev rec tail amount v M Ch Place Amt Run).
- pose proof(Yafp _ _ _ _(proj1 M)Run)as Same.
destruct(YrG _ _ _ _ _ Same Ch)as(Ct & Eq);split;[exact Ct|lia].
- destruct r as[res|];[destruct res|];try solve[destruct(YrG _ _ _ _ _ Same Ch)as(Ct & Eq);split;[exact Ct|lia]].
exact(YboS s t ev rec tail amount _ M Ch Place Amt Run).
Qed.
End Qayg.

Module QalZ.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Definition YliH(p:prog 64):=keeps_key(strlit "cur_cont")Yme p &&YoO p.
Definition stable_site {F}(start:state 64 F)(p:prog 64):=forall s,reached QG.entry_call start p s ->YdEq start s ->
YhhN p=false ->Ygvz start s p.


Definition Yg9W {F}(start:state 64 F)site f args:=forall s p ls rt,reached QG.entry_call start site s ->
YdEq start s ->QJ.entry_call s f args p ls rt ->YhhN p=false ->Ygvz start(set_locals ls(dec_clock s))p.
End QalZ.

Module Qal0.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Inductive launch_plan:=Unsupported | Both(left right:launch_plan) | ProtectPhrase(p:prog 64)
| ProtectCallee(site:prog 64)(f:mlstring)(args:list(exp 64)) | EnterCallee(site:prog 64)(f:mlstring)(args:list(exp 64)).
Definition YgDw site f args:=if Yme f then ProtectCallee site f args else EnterCallee site f args.
Fixpoint analyze_launch(p:prog 64):launch_plan:=
if YliH p then ProtectPhrase p else match p with
| Seq a b|If _ a b=>Both(analyze_launch a)(analyze_launch b)
| Dec _ _ _ b=>analyze_launch b
| DecCall _ _ f args b=>Both(YgDw p f args)(analyze_launch b)
| panLang.Call(Some(dst,None))f args=>if local_destination dst then YgDw p f args else Unsupported
| _=>Unsupported end.
Fixpoint launch_requirements {F}(start:state 64 F)(plan:launch_plan):Prop:=match plan with
| Unsupported=>False|Both l r=>launch_requirements start l /\launch_requirements start r
| ProtectPhrase p=>stable_site start p|ProtectCallee site f args=>Yg9W start site f args
| EnterCallee site f args=>YJ site f args ->YjiQ start site f args end.




Fixpoint permitted_launch(allows:mlstring->bool)(plan:launch_plan):bool:=match plan with
| Unsupported=>false|Both l r=>permitted_launch allows l &&permitted_launch allows r
| ProtectPhrase _|ProtectCallee _ _ _=>true|EnterCallee _ f _=>allows f end.
End Qal0.

Module Qamh.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Fixpoint spatial_launch_sites {F}(start:state 64 F)(p:launch_plan):Prop:=match p with
|Both l r=>spatial_launch_sites start l /\spatial_launch_sites start r
|ProtectPhrase q=>stable_site start q|ProtectCallee site f args=>Yg9W start site f args
| _=>True end.
End Qamh.

Module QTS.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.
Definition YW5 op:=match op:N with
|240=>strlit "op_create"|241=>strlit "op_call"|242=>strlit "op_callcode"
|244=>strlit "op_delegatecall"|245=>strlit "op_create2"|_=>strlit "op_staticcall" end.
Definition handler_leaf(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
End QTS.

Module Qgx.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Definition YiVt:=[guestFn_generic_call;guestFn_generic_create].
Definition Yexe:=[guestFn_op_create;guestFn_op_call;guestFn_op_callcode;guestFn_op_delegatecall;guestFn_op_create2;guestFn_op_staticcall].


Definition YiOt(d:decl 64):=match d with Function fd=>params fd|_=>[]end.


Definition Yaz(op:N):decl 64:=match op with
|240=>guestFn_op_create|241=>guestFn_op_call|242=>guestFn_op_callcode|244=>guestFn_op_delegatecall|245=>guestFn_op_create2|_=>guestFn_op_staticcall end.
Lemma YaIM op:Y9D op=true ->List.In(Yaz op)Yexe /\
FLOOKUP Yi(YW5 op)=Some([],(Yh(Yaz op),One)).
Proof.
unfold Y9D;rewrite existsb_exists;intros(x & In & Eq);apply N.eqb_eq in Eq;subst op.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
all:split;[unfold Yaz,Yexe;cbn[List.In];tauto|vm_compute;reflexivity].
Qed.
Local Opaque Yi guestAst Yaz YiVt Yexe.
End Qgx.

Module QGM.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import QWu QqB.
Definition Ydub {F}(p:prog 64):=forall(s t:state 64 F)v,code s=Yi ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")v),t).
Definition YdOt {F}(allow:mlstring->bool):=forall f vs p ls rt,allow f=true ->
lookup_code(a:=64)Yi f vs=Some(p,(ls,rt)) ->@Ydub F p.
Fixpoint check_quiet(allow:mlstring->bool)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>check_quiet allow a &&check_quiet allow b|Dec _ _ _ k=>check_quiet allow k
| DecCall _ _ f _ k=>allow f &&check_quiet allow k
| panLang.Call(Some(_,Some(tag,(_,h))))_ _=>bool_decide(tag=strlit "EvmErr") &&check_quiet allow h
| panLang.Call(Some(_,None))f _=>allow f
| panLang.Store _ _|Assign _ _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Local Opaque evaluate Yi.
Theorem YfBR {F} allow(env: @YdOt F allow)p:check_quiet allow p=true ->@Ydub F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[check_quiet];intro Q;try discriminate Q;intros st t val Cs E.
all:try solve[lazymatch type of E with evaluate(?q,_)=_=>exact(QqB.YeLr q eq_refl st t _ val E)end|exact(YcCQ _ _ st t _ val E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:B;injection E as -> _;match type of B with evaluate(_,?en)=_=>exact(IH p Q en _ _ Cs B)end.
- apply andb_true_iff in Q as(A & B);destruct(evaluate(p1,st))as[[x|]u]eqn:R;[injection E as -> _;exact(IH p1 A _ _ _ Cs R)|exact(IH p2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)Cs)E)].
- apply andb_true_iff in Q as(A & B);destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IH p1 A _ _ _ Cs E)|exact(IH p2 B _ _ _ Cs E)].
- destruct o as[[dst h]|];[|discriminate Q];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
rewrite Cs in E;destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[x|]u]eqn:R;[destruct x as[| | | |ret|tag exn|evt]|];try discriminate E.
+ destruct(negb _)in E;[discriminate E|];destruct dst as[[vk k]|];[destruct(is_valid_value _ _ _ _)in E|];discriminate E.
+ destruct h as[[label[key handler]]|].
* apply andb_true_iff in Q as(Tag & H);apply bool_decide_spec in Tag;subst label.
destruct(bool_decide _)eqn:Match in E;[|injection E as Eq _ _;subst tag;discriminate Match].
destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
match type of E with evaluate(_,?en)=_=>exact(IH handler H en _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)Cs)E)end.
* injection E as -> -> _;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ Q L en _ _ Cs R)end.
- apply andb_true_iff in Q as(A & K);destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite Cs in E.
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[x|]u]eqn:R;[destruct x as[| | | |ret|tag exn|evt]|];try discriminate E.
+ destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:B;injection E as -> _;match type of B with evaluate(_,?en)=_=>exact(IH p K en _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)Cs)B)end.
+ injection E as -> -> _;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ A L en _ _ Cs R)end.
Qed.
End QGM.

Module QamN.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import QWu QqB.
Import QGM.
Definition current_key:=strlit "cur_cont".
End QamN.

Module QbRA.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY.
Lemma YeI7 {F} tail(s t:state 64 F)child ret :
code s=Yi -> Ya s(strlit "child")child ->
evaluate(Seq YS6 tail,s)=(Some(panSem.Return ret),t) ->
exists(start last u:state 64 F)value,
evaluate(Yh guestFn_incorporate_child_on_error,start)=(Some(panSem.Return value),last) /\
globals start=globals s /\ memory start=memory s /\ Ya start(strlit "child")child /\
globals u=globals last /\ memory u=memory last /\ locals u=locals s /\
evaluate(tail,u)=(Some(panSem.Return ret),t) /\evaluate(YS6,s)=(None,u).
Proof.
intros Code Child E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn YS6)in E.
cbn[YS6 evaluate_body extra.OPT_MMAP eval]in E;rewrite Child in E.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_error")=
Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)))by(vm_compute;reflexivity).
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite Code,Fn in E.
destruct(_ && _)%bool eqn:Shape in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_incorporate_child_on_error,_))as[[r|]last]eqn:Body;try discriminate E.
destruct r;try discriminate E;destruct(negb _)eqn:Valid in E;[discriminate E|].
lazymatch type of Body with evaluate(_,?st)=_=>exists st,last,(set_locals(locals s)last),v end.
split;[exact Body|];repeat split;try exact E;try reflexivity.
rewrite evaluate_eqn;cbn[YS6 evaluate_body extra.OPT_MMAP eval];rewrite Child;cbn[option.OPTION_BIND Basics.compose];unfold lookup_code;rewrite Code,Fn,Shape,Tick,fix_clock_evaluate,Body,Valid;reflexivity.
Qed.
End QbRA.

Module QcS2.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import QJ Qhz.
Lemma YgSy {F} tail(s t:state 64 F)ev reg reservoir spill rep ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
Ya s Y6r rep -> eval s(Yf3 64)=Some(ValWord reg) ->
eval s(Yf3 72)=Some(ValWord reservoir) -> eval s(Yf3 192)=Some(ValWord spill) ->
evaluate(YbxA tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\
memory u(ev+n2w 64)%w=panSem.Word(reg+rep)%w /\
memory u(ev+n2w 72)%w=panSem.Word(reservoir-rep)%w /\
memory u(ev+n2w 192)%w=panSem.Word(spill-rep)%w /\reached(YbxA tail)s tail u /\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev Rep R B S Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Credit & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Debit & Tail').
destruct(YcM _ _ _ _ _ _ Tail')as(z & Clear & End).
assert(K:eval s YaJ7=Some(ValWord rep))by exact Rep.
pose proof(Yapq s _ _ _ _ R K)as A.
pose proof(Ydy s _ ev 64 Ev)as P.
destruct(YbE _ _ _ _ _ _ P A Credit)as(_ & C & First).
destruct(Ybi _ _ _ _ Credit)as(Lu & Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Ku:eval u YaJ7=Some(ValWord rep))by(change(FLOOKUP(locals u)Y6r=Some(ValWord rep));rewrite Lu;exact Rep).
assert(Bu:eval u(Yf3 72)=Some(ValWord reservoir))by
(eapply Yb5b;[exact Ev|exact P|exact B|exact Credit|frame_offsets|eauto]).
assert(Su:eval u(Yf3 192)=Some(ValWord spill))by
(eapply Yb5b;[exact Ev|exact P|exact S|exact Credit|frame_offsets|eauto]).
assert(D:eval u(Op Sub[Yf3 72;YaJ7])=Some(ValWord(reservoir-rep)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Bu,Ku;reflexivity).
pose proof(Ydy u _ ev 72 Eu)as Q.
destruct(YbE _ _ _ _ _ _ Q D Debit)as(_ & B' & Other).
destruct(Ybi _ _ _ _ Debit)as(Lv & Gv).
assert(Ev':FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Kv:eval v YaJ7=Some(ValWord rep))by(change(FLOOKUP(locals v)Y6r=Some(ValWord rep));rewrite Lv;exact Ku).
assert(Sv:eval v(Yf3 192)=Some(ValWord spill))by
(eapply Yb5b;[exact Eu|exact Q|exact Su|exact Debit|frame_offsets|eauto]).
assert(D':eval v(Op Sub[Yf3 192;YaJ7])=Some(ValWord(spill-rep)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Sv,Kv;reflexivity).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 192 Ev')D' Clear)as(_ & S' & Other').
exists z;split;[exact End|];split;[rewrite Other',Other by frame_offsets;exact C|].
split;[rewrite Other' by frame_offsets;exact B'|split;[exact S'|]].
split;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Credit)]|exact(seq_right_run _ _ _ _ Debit)]|exact(seq_right_run _ _ _ _ Clear)]|].
intros a Out;rewrite Other',Other,First;[reflexivity|apply Out;cbn;auto|apply Out;cbn;auto|apply Out;cbn;auto].
Qed.
End QcS2.

Module QbRB.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz QgS.
Import QcS2 QJ Qaa.
Theorem YkGZ {F} tail(s t:state 64 F)ev reg reservoir spill ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Yf3 64)=Some(ValWord reg) ->
eval s(Yf3 72)=Some(ValWord reservoir) -> eval s(Yf3 192)=Some(ValWord spill) ->
evaluate(YbjJ tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)regular' reservoir' spill',
evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t /\ code u=code t /\
memory u(ev+n2w 64)%w=panSem.Word regular' /\
memory u(ev+n2w 72)%w=panSem.Word reservoir' /\
memory u(ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min(w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir /\
w2n regular'+w2n spill'<=w2n reg+w2n spill /\reached(YbjJ tail)s tail u /\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x & last & Init & Body & ->).
change(eval s(Yf3 72)=Some x)in Init;rewrite B in Init;injection Init as <-.
set(entry:=set_var Y6r(ValWord reservoir)s)in *.
assert(Rep:Ya entry Y6r reservoir)by
(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cond:eval entry(Cmp Lower(Yf3 192)YaJ7)=
Some(ValWord(if w2n spill <? w2n reservoir then n2w 1 else n2w 0))).
{ assert(Sp:eval entry(Yf3 192)=Some(ValWord spill))by exact S.
cbn[eval];rewrite Sp;change(eval entry YaJ7)with(FLOOKUP(locals entry)Y6r);rewrite Rep.
cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If(Cmp Lower(Yf3 192)YaJ7) (Assign Local Y6r(Yf3 192))panLang.Skip).
assert(At:reached(YbjJ tail)s(Seq test(YbxA tail))entry)by(eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite Cond in Body.
match goal with |- ?conclusion=>assert(Post:forall(st:state 64 F)v,
FLOOKUP(globals st) (strlit "ev")=Some(ValWord ev) ->
Ya st Y6r v -> w2n v=N.min(w2n reservoir) (w2n spill) ->
eval st(Yf3 64)=Some(ValWord reg) -> eval st(Yf3 72)=Some(ValWord reservoir) ->
eval st(Yf3 192)=Some(ValWord spill) ->
evaluate(YbxA tail,st)=(Some(panSem.Return ret),last) -> evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion)end.
{ intros st v G K Min R' B' S' E Test Same.
destruct(YgSy _ _ _ _ _ _ _ _ _ G K R' B' S' E)as(u & Tail & C & D & Z & Cut & Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(YbjJ tail)s tail u)by(eapply Yn;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a)by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(YaE0 reg v).
all:try rewrite !word_sub_w2n by(apply WORD_LS;lia);lia. }
destruct(w2n spill <? w2n reservoir)eqn:L in Body.
- apply N.ltb_lt in L;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Sp:eval entry(Yf3 192)=Some(ValWord spill))by exact S;rewrite Sp in Body.
destruct(is_valid_value _ _ _ _)eqn:Valid in Body;[|discriminate Body].
eapply(Post(set_var Y6r(ValWord spill)entry)spill);try eassumption;try lia.
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _)L).
change(evaluate(Assign Local Y6r(Yf3 192),entry)=(None,set_var Y6r(ValWord spill)entry));rewrite evaluate_eqn;cbn[evaluate_body];rewrite Sp,Valid;reflexivity.
+ reflexivity.
- apply N.ltb_ge in L;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;eapply(Post entry reservoir);try eassumption;try lia.
+ unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond;rewrite(proj2(N.ltb_ge _ _)L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ reflexivity.
Qed.
End QbRB.

Module QKb.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY.

Import QcZ Qbh QgS QaF.
Import QbRA QbRB QJ Qaa.
Definition YzZ(parent a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(parent+n2w i)%w.
Theorem Yfb0 {F} (s t:state 64 F)parent child ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
Ya s(strlit "child")child ->Yali parent child ->
(forall i,List.In i Ycsz ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i[64;72;192] ->memaddrs s(parent+n2w i)%w) ->
evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),evaluate(YSV,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=Yi /\
spendable u parent<=spendable s parent+spendable s child /\
reached(Yh guestFn_incorporate_child_on_success)s YSV u /\
(forall a,YzZ parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
rewrite success_merge_site in Run;destruct(YeI7 _ _ _ _ _ Code Child Run)as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YcLh _ _ _ _ _ G Kid Sep Merge)as(Gl & Merged & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(KidMid:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto))as(pr & cr & P & Ch & Reg);destruct(Merged 72 ltac:(cbn;auto))as(pb & cb & _ & _ & Bank).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Add & Repay).
destruct(YcsB _ _ _ _ 192 Parent KidMid Add)as(ps & cs & PS & CS & Debt & Other).
destruct(Ybi _ _ _ _ Add)as(_ & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s)by(rewrite <-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(YkGZ YSV w t parent(pr+cr)%w(pb+cb)%w(ps+cs)%w ret Ew)
as(u & last & rr & rb & rs & R & Mem & Cu & Rr & _ & Rs & _ & _ & Credit & Reach & Prefix).
- apply(YeC _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(YeC _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(YeC _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold Yj in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[congruence|]]].
split;[|split].
+ unfold spendable,Ybh,Yj;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(YaE0 pr cr);pose proof(YaE0 ps cs);lia.
+ rewrite success_merge_site;eapply Yn;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+ intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
* apply Dist;cbn;auto.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End QKb.

Module QOg.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Qac.
Lemma YaAB {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:
r<>Error ->reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yl t=Yl u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma YbPJ {F} where_ key e q(s t:state 64 F)r:
r<>Error -> evaluate(Seq(Assign where_ key e)q,s)=(Some r,t) ->
exists u,evaluate(Assign where_ key e,s)=(None,u) /\ evaluate(q,u)=(Some r,t).
Proof.
intros OK E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign where_ key e,s))as[[v|]u]eqn:A in E;[|eauto].
injection E as -> <-;rewrite evaluate_eqn in A;cbn[evaluate_body]in A;
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];congruence.
Qed.
Definition Ye2 {F}(s:state 64 F)(parent previous:word 64):=set_global(strlit "cur_cont")(ValWord previous)(set_global(strlit "ev")(ValWord parent)s).
Theorem YlVh {F} (s t:state 64 F)child rec parent previous kind msg result :
result<>Error ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
Yiq s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->
exists(u last:state 64 F),reached finish_body s YdO u /\FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\
Ya u(strlit "child")child /\ Ya u(strlit "kind")kind /\
Ya u(strlit "msg")msg /\ Yl u=Yl(Ye2 s parent previous) /\
evaluate(YdO,u)=(Some result,last) /\ Yl last=Yl t /\
code u=code s /\ memaddrs u=memaddrs s /\
(forall flag,Yj s rec 64=panSem.Word flag -> Ya u(strlit "new_account_charged")flag).
Proof.
intros OK Rec Child(Parent & Prev & Kind & Msg)NotCreate E.
pose proof(reached_root finish_body s)as Path.
destruct(YaAB _ _ _ _ _ _ _ _ _ OK Path E)as(r & z & R & Step & Body & M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as <-.
destruct(YaAB _ _ _ _ _ _ _ _ _ OK Path Body)as(c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YaAB _ _ _ _ _ _ _ _ _ ok site E)as(val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path OK. restore_binding rec Body' 16 Kind Path OK. restore_binding rec Body' 40 Msg Path OK.
destruct(YaAB _ _ _ _ _ _ _ _ _ OK Path Body')as(refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YDy st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YaAB _ _ _ _ _ _ _ _ _ OK Path Body')as(val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec /\ Ya entry(strlit "child")child /\
Ya entry(strlit "kind")kind /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re & Ch & K & M & P).
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity. }
assert(Pre:evaluate(Yco,entry)=(None,entry)).
{ unfold Yco;cbn[drop_declarations Yh guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with Yco in Body';
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run Yco rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbPJ _ _ _ rest entry _ _ OK After)as(u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbPJ _ _ _ rest ps _ _ OK Next)as(d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YDy _ rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End QOg.

Module Q21.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import QOg Qac.
Lemma Yacx {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\memory t=memory u.
Proof.
intros At E;destruct(YckC _ _ _ _ _ _ _ E)as(x & u & X & B & End).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite X in E;destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
End Q21.

Module QyE.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow QcZ.
Import Qm5 QbIL QbU.

Import QuS QJ Qaa Qbw.




Lemma YaG7 {F} root(start s:state 64 F)g p q:
reached root start(If g p q)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start q s.
Proof. intros Site Test;exact(reached_child _ _ _ _ _ _ Site(branch_run g p q s _ Test)). Qed.
Lemma YbQ9 {F} root(start s t:state 64 F)child r:code s=Yi ->Ya s(strlit "child")child ->
reached root start Yc0 s ->evaluate(Yc0,s)=(r,t) ->completed r ->
reached root start(Yh guestFn_incorporate_child_on_success)(YaLl s child).
Proof.
intros C Ch At Run Done.
assert(Tick:clock s<>0).
{ intro Z;rewrite evaluate_eqn in Run;cbn[Yc0 evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)in Run;[destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run|];
try(rewrite Z in Run);injection Run as <- <-;destruct Done as[H|[v H]];discriminate H. }
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
eapply reached_child;[exact At|eapply(called_run _ _ _ _ _ _ One);exists[ValWord child];split;[cbn[extra.OPT_MMAP eval];rewrite Ch;reflexivity|split;[unfold lookup_code;rewrite C,Fn;destruct(_ && _)%bool eqn:Ok;[reflexivity|exfalso;rewrite evaluate_eqn in Run;cbn[Yc0 evaluate_body extra.OPT_MMAP eval]in Run;rewrite Ch in Run;cbn[option.OPTION_BIND Basics.compose]in Run;unfold lookup_code in Run;rewrite C,Fn,Ok in Run;injection Run as <- <-;destruct Done as[Bad|[v Bad]];discriminate Bad]|exact Tick]]].
Qed.
End QyE.

Module QJ8.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow QcZ.
Import Qm5 QbIL QbU.

Import QuS QJ Qaa Qbw.
Import Qce Qah QbV QjL Qbq.
Definition YiG:=match YdO with Seq p _=>p|_=>panLang.Skip end.
Example dispatch_before_release_check:keeps_key(strlit "ev")Yme YiG=true.
Proof. vm_compute;reflexivity. Qed.
End QJ8.

Module QFK.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.

Import Qae0 QGL QafL QBN.
Import Qs9.
Definition Y2v(f:mlstring)(arg:exp 64):prog 64:=panLang.Call(Some(None,None))f[arg].
Definition unary_entry {F}(s:state 64 F)param(w:word 64):=set_locals(FEMPTY |+ (param,ValWord w))(dec_clock s).
Lemma YT2 {F}(s t:state 64 F)f name arg w body:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(Y2v f arg,s)=(None,t) ->
exists ret last,evaluate(body,unary_entry s name w)=(Some(panSem.Return ret),last) /\t=set_locals(locals s)last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y2v evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as <-];exists v,last;split;reflexivity.
Qed.
End QFK.

Module Qqk.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.

Import Qae0 QGL QafL QBN.
Import Qs9.
Import QFK Qow.
Definition Yo2 : prog 64:=
If(Cmp NotEqual(Var Local(strlit "new_account_charged"))(panLang.Const(n2w 0)))
(Y2v(strlit "credit_state_gas_refund")(panLang.Const(n2w 183600)))panLang.Skip.
Definition Yji:=match YdO with
|Seq(If _ _(Seq(If _ yes _)_))_=>yes|_=>panLang.Skip end.
Definition Yy8:=match Yji with
|Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yht:=Y2v(strlit "rollback_child_access")(Var Local(strlit "child")).
Example failed_message_code:Yji=Seq Yht(Seq YS6(Seq Yo2 Yy8)).
Proof. reflexivity. Qed.
End Qqk.

Module QX9.
Import Qbw QJ Qah QqB QWu.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nonthrowing_loop_code(p:prog 64) : bool :=
match p with
|Seq a b|If _ a b=>nonthrowing_loop_code a && nonthrowing_loop_code b
|Dec _ _ _ b|While _ b=>nonthrowing_loop_code b
|Store _ _|StoreByte _ _=>true
|_=>no_throw_leaf p end.
Lemma YbKD {F} (x:prog 64*state 64 F):
nonthrowing_loop_code(fst x)=true ->forall tag err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Q tag err t E.
assert(Desc:forall q u,child_run p st q u ->nonthrowing_loop_code q=true ->forall v,evaluate(q,u)<>(Some(Exception tag err),v)).
{ intros q u Step H;exact(IH(q,u) (YLd _ _ _ _ Step)H tag err). }
clear IH;destruct p;try solve[exact(YeLr _ Q _ _ _ _ E)|exact(YcCQ _ _ _ _ _ _ E)|discriminate Q].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[val|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as -> _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)Q _ B).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:L.
+ injection E as -> <-;exact(Desc _ _(seq_left_run _ _ _)A _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)B _ E).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step A _ E)|exact(Desc _ _ Step B _ E)].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate;destruct(negb _)eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[[res|]u]eqn:R;[destruct res|];try discriminate.
all:try solve[injection E as -> -> <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)Q _ R)].
all:exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto))Q _ E).
Qed.
Theorem Ygoh {F} (s t:state 64 F)tag err:
evaluate(Yh guestFn_memcpy,s)<>(Some(Exception tag err),t).
Proof. exact(YbKD(Yh guestFn_memcpy,s)eq_refl tag err t). Qed.
End QX9.

Module Qpp.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YCz {F}(p:prog 64):=forall(s t:state 64 F)x,code s=Yi ->
evaluate(p,s)<>(Some(Exception(strlit "EvmErr")x),t).
Lemma YebA {F} p q:@YCz F p ->@YCz F q ->@YCz F(Seq p q).
Proof.
intros P Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(P _ _ _ C B)|exact(Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E)].
Qed.
Lemma YcH5 {F} k sh e p:@YCz F p ->@YCz F(Dec k sh e p).
Proof. intros P s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_))as[r u]eqn:B;injection E as -> _;exact(P(set_var k v s)_ _ C B). Qed.
Lemma YcH4 {F} g p q:@YCz F p ->@YCz F q ->@YCz F(If g p q).
Proof. intros P Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[exact(P _ _ _ C E)|exact(Q _ _ _ C E)]. Qed.
Lemma Yebz {F} g p:@YCz F p ->@YCz F(While g p).
Proof.
intros P s;remember(clock s)as fuel eqn:Z;revert s Z;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(P(dec_clock s)_ _ C B)].
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;change(clock u<=clock s-1)in Bound;exact(IH(clock u)ltac:(lia)u eq_refl t x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
Qed.
End Qpp.

Module QtS.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Definition Y7o {F}(name:mlstring):=forall(args:list(panSem.v 64))p ls rt,
lookup_code Yi name args=Some(p,(ls,rt)) ->@YCz F p.
Lemma Yeby {F} name k sh args tail:@Y7o F name ->@YCz F tail ->
@YCz F(DecCall k sh name args tail).
Proof.
intros Fn P s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
destruct(evaluate(tail,_))as[o u]eqn:R in E;injection E as -> _.
exact(P(set_var k v(set_locals(locals s)z))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)R).
- injection E as -> -> _;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
Lemma YcfY {F} name args dst:@Y7o F name ->@YCz F(panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- injection E as -> -> _;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
Lemma Yfsg {F} name args:@Y7o F name ->@YCz F(panLang.Call None name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
all:try solve[destruct(negb _)in E;discriminate E].
injection E as -> -> _;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
End QtS.

Module Qaab.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Lemma Yfse {F} tag e:tag<>strlit "EvmErr" ->@YCz F(Raise tag e).
Proof. intros N s t v C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s e);try discriminate E;destruct(_ && _)%bool in E;congruence. Qed.
Lemma Yfsf {F} op a v:@YCz F(ShMemStore op a v).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
Lemma Yfsd {F} f a b c d:@YCz F(panLang.ExtCall f a b c d).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Qaab.

Module Qj6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp QtS Qaab.
Fixpoint evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>evm_error_free allow a && evm_error_free allow b
|Dec _ _ _ q|While _ q=>evm_error_free allow q
|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma Yzt {F} allow: (forall f,allow f=true ->@Y7o F f) ->
forall p,evm_error_free allow p=true ->@YCz F p.
Proof.
intros Env p;induction p;intro B;cbn[evm_error_free]in B.
all:try solve[intros s t err C;exact(YbKD(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply YcH5;auto|apply Yebz;auto|apply Yfsf|apply Yfsd].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YebA;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YcH4;auto].
all:try solve[apply Yfse;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply Yeby;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YcfY;auto|apply Yfsg;auto].
Qed.
Fixpoint evm_safe_callee(fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP Yi name with
|Some(_, (p,_))=>evm_error_free(evm_safe_callee k)p|None=>false end end.
Lemma YmM {F} fuel name:evm_safe_callee fuel name=true ->@Y7o F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(Yzt _(fun f=>IH f)b H).
Qed.
End Qj6.

Module Qyl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp QtS Qj6 QuS Qm5 Qow Qqk QY.
Definition Yn7:=match YtA with Seq p _=>p|_=>panLang.Skip end.
Definition YlJ:list(prog 64):=[Yht;YS6;Yo2;Yc0;Yn7;YrJ;YiF].
Example cleanup_helpers_checked:forallb(evm_error_free(evm_safe_callee 16))YlJ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlY {F} p:List.In p YlJ ->@YCz F p.
Proof. intro In;apply(Yzt _(@YmM F 16));exact(proj1(forallb_forall _ _)cleanup_helpers_checked _ In). Qed.
End Qyl.

Module QTF.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.

Import Qae0 QGL QafL QBN.
Import Qs9.
Import QFK Qow.
Import Qqk.
Lemma YKe {F}(p q:prog 64)(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto].
Qed.
End QTF.

Module QwA.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp QtS Qj6 QuS Qm5 Qow Qqk QY.
Import Qyl QTF.
Definition YkE:=Seq Yc0 YtA.
Definition Yyo(r:prog 64):=match r with Seq _ p=>p|_=>panLang.Skip end.
Example failed_result_shape:Yy8=Seq Yn7(Yyo Yy8).
Proof. reflexivity. Qed.
Example returned_result_shape:YtA=Seq Yn7(Yyo YtA).
Proof. reflexivity. Qed.


Ltac checked_cleanup_statement:=apply YlY;cbv[YlJ List.In];tauto.
End QwA.

Module QTm.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow QcZ.
Import Qm5 QbIL QbU.

Import QuS QyE QJ.
Import QJ8 Qaa.
Import Qqk QcE.

Import QwA.
Definition YRH:=Cmp Equal(Var Local(strlit "kind"))(Const(n2w 2)):exp 64.
Definition Yafy:=match YiG with If _ yes _=>yes|_=>panLang.Skip end.
Definition YaUh:=match Yafy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition Yyw:=match YaUh with If _ _ no=>no|_=>panLang.Skip end.
Example create_choice_shape:Yafy=Dec(strlit "empty")One(Var Global(strlit "evm_empty"))YaUh /\
YaUh=If(Cmp NotEqual(Ykx 160)(Const(n2w 0)))Yji Yyw.
Proof. split;reflexivity. Qed.
End QTm.

Module QOU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qak QN QT QJ Qaf ProtectedGlobal QbU Qgk QuS Qa2 Qbw.
Open Scope N_scope.

Local Opaque evaluate Yi.
Import QbV.
Fixpoint bound_frame_writes(allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with
| Store a e=>YuS offsets a e
| Seq a b|If _ a b=>bound_frame_writes allow offsets a && bound_frame_writes allow offsets b
| Dec _ _ _ b=>bound_frame_writes allow offsets b
| DecCall _ _ f _ q=>allow f && bound_frame_writes allow offsets q
| Call(Some(None,None))f _=>allow f
| Assign Global k _=>bool_decide(k<>strlit "ev")
| Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma YhOd allow offsets p:bound_frame_writes allow offsets p=true ->
globals_check(strlit "ev")allow p=true.
Proof.
induction p;cbn[bound_frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try(apply IHp,Q).
- rewrite Bool.andb_true_iff in *;destruct Q as[A B];auto.
- rewrite Bool.andb_true_iff in *;destruct Q as[A B];auto.
- apply Bool.andb_true_iff in Q as[A B];apply Bool.andb_true_iff;split;[exact A|apply IHp,B].
Qed.

Definition Yeek allow offsets:=forall f(vs:list(panSem.v 64))b ls rt,
allow f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->bound_frame_writes allow offsets b=true.
Lemma YgLj {F} root(start:state 64 F)ev allow offsets:
code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env(strlit "ev")F allow ->Yeek allow offsets ->bound_frame_writes allow offsets root=true ->
forall p s,reached root start p s ->
bound_frame_writes allow offsets p=true /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as[P Ev]].
pose proof(YN _ _ Code _ _ Path)as C.
destruct H;cbn[bound_frame_writes]in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as[A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _(YhOd _ _ _ A)_ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as[[[dst|] [h|]]|];try discriminate P.
destruct H as(vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- apply Bool.andb_true_iff in P as[A _];destruct H as(vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ A L)|exact Ev].
- destruct dst;discriminate P.
- apply Bool.andb_true_iff in P as[A Q];split;[exact Q|].
destruct H as(vs & _ & L & _);rewrite C in L.
exact(eq_trans(G f A vs body ls rt L(set_locals ls(dec_clock s))u _ C H0)Ev).
Qed.

Theorem YcJA {F} root(start:state 64 F)ev allow offsets addr:
code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env(strlit "ev")F allow ->Yeek allow offsets ->bound_frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->YeI root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(YgLj _ _ _ _ _ C Ev G Calls Check _ _ R)as[Ok Es].
destruct(Yzq _ _ _ _ _ _ _ Ok Es A V)as(i & w & H & -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(YgLj _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.

Definition Ya2v allow offsets key:=match FLOOKUP Yi key with
|Some(_, (b,_))=>bound_frame_writes allow offsets b|None=>false end.
Lemma YcJz names offsets:
forallb(Ya2v(Ydv names)offsets)names=true ->
Yeek(Ydv names)offsets.
Proof.
intros Q f vs b ls rt H L;apply Ymf in H;apply forallb_forall with(x:=f)in Q;[|exact H].
unfold Ya2v in Q;destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact Q|discriminate L].
Qed.
End QOU.

Module Q1C.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.


Import QY QcZ Q4S Qac QaC QdQ.
Local Opaque Yi.


Import QafL QgS.
Lemma Yhxo {F} (s t:state 64 F)x y out:
Ya s(strlit "a")x ->Ya s(strlit "b")y ->
evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists tot,out=ValWord tot /\ w2n tot<=w2n x+w2n y.
Proof.
intros X Y Run;destruct(N.lt_ge_cases(w2n x+w2n y)(dimword 64))as[Fit|Wrap].
- exists(x+y)%w;split;[exact(YdgR s t x y out X Y Fit Run)|apply QgS.YaE0].
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & V & B & _).
cbn[eval extra.OPT_MMAP]in V;rewrite X,Y in V;injection V as <-;rewrite(proj1 WORD_ADD_0)in B.
set(st:=set_var(strlit "s") (ValWord(x+y)%w)s)in *.
assert(A:Ya st(strlit "a")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:Ya st(strlit "s") (x+y)%w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in B.
cbn[evaluate_body eval]in B;rewrite S,A in B;cbn[ValWord word_cmp]in B.

all: repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end.
all: try rewrite(evaluate_eqn panLang.Skip)in B;try rewrite(evaluate_eqn(panLang.Return _))in B;cbn[evaluate_body eval]in B;try rewrite S in B.
all: repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate.
all: injection B as <- _;eexists;split;[reflexivity|pose proof(w2n_lt(x+y)%w);pose proof(w2n_lt(n2w 18446744073709551615:word 64));lia].
Qed.
Theorem YljV {F} (s t:state 64 F)ev reg bank debt amount ret :
code s=Yi -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) -> Ya s(strlit "amount")amount ->
(forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->
YbQM s ev reg bank debt ->
evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
exists reg' bank' debt',YbQM t ev reg' bank' debt' /\
w2n reg'+w2n bank'+w2n amount=w2n reg+w2n bank /\
w2n bank'=w2n bank-w2n amount /\ debt'=(debt+n2w(w2n amount-w2n bank))%w.
Proof.
intros C G A Dom[R[B D]]Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(bv & z & Bank & Body & ->).
change(eval s(Yf3 72)=Some bv)in Bank;rewrite(YeC s ev 72 bank G(Dom 72 ltac:(cbn;auto))B)in Bank;injection Bank as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(rv & u & Reg & Branch & ->).
change(eval s(Yf3 64)=Some rv)in Reg;rewrite(YeC s ev 64 reg G(Dom 64 ltac:(cbn;auto))R)in Reg;injection Reg as <-.
lazymatch type of Branch with evaluate(_,?st)=_=>set(entry:=st)in Branch end.
assert(Args:Ya entry(strlit "sgl")bank /\ Ya entry(strlit "gl")reg /\ Ya entry(strlit "amount")amount).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Be & Ge & Ae).
lazymatch type of Branch with evaluate(Seq(If _ ?yes _)_,_)=_=>pose proof(YfBy yes _ _ _ _ _ _ _ _ Be Ae eq_refl Branch)as Test end.
destruct(N.ltb_spec(w2n bank) (w2n amount))as[Low|Enough].
- destruct(Ya8 _ _ _ _ _ _ _ _ Test)as(vs & pc & ls & rt & v & mid & last & V & L & Call & Later & ->).
cbn[extra.OPT_MMAP eval]in V;rewrite Be,Ge in V;injection V as <-.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in Call end.
destruct(Yhxo callee mid bank reg v eq_refl eq_refl Call)as(tot & -> & Bound).
pose proof(@YBX F _(fun x=>x) (fun _=>false)ltac:(intros f Fail;discriminate Fail)
(Yh guestFn_add_sat)eq_refl callee mid _ C Call)as Fr.
lazymatch type of Later with evaluate(_,?st)=_=>set(pre:=st)in Later end.
assert(PA:Ya pre(strlit "amount")amount /\ Ya pre(strlit "tot")tot).
{ unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct PA as[Ap T].
lazymatch type of Later with evaluate(Seq(If _ ?yes _)_,_)=_=>pose proof(YfBy yes _ _ _ _ _ _ _ _ T Ap eq_refl Later)as Guard end.
destruct(N.ltb_spec(w2n tot) (w2n amount))as[Poor|Can].
{ exfalso;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Guard;
cbn[evaluate_body eval]in Guard;destruct(FLOOKUP(eshapes pre) (strlit "EvmErr"))in Guard;[destruct(_ && _)%bool in Guard|];discriminate Guard. }
destruct(returned_decl _ _ _ _ _ _ _ Guard)as(rem & final & Val & Stores & ->).
assert(Bp:Ya pre(strlit "sgl")bank)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Be).
cbn[eval extra.OPT_MMAP]in Val;rewrite Ap,Bp in Val;injection Val as <-.
lazymatch type of Stores with evaluate(_,?st)=_=>set(w:=st)in Stores end.
assert(Gw:globals w=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Mw:memory w=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dw:memaddrs w=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Active:FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev))by(rewrite Gw;exact G).
assert(Rg:Ya w(strlit "gl")reg)by(unfold w,pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Ge).
assert(Rem:Ya w(strlit "rem") (amount-bank)%w)by(unfold w,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Debt:eval w(Yf3 192)=Some(ValWord debt))by
(apply(YeC _ _ _ _ Active);[rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Mw;exact D]).
pose proof(Ylkl w final _ _ _ _ _ Active Rg Rem Debt Stores)as Fields.
exists(reg-(amount-bank))%w,(n2w 0),(debt+(amount-bank))%w;split;[exact Fields|].
assert(Diff:w2n(amount-bank)%w=w2n amount-w2n bank)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
split;[rewrite word_sub_w2n by(apply WORD_LS;lia);change(w2n(n2w 0:word 64))with 0;lia|].
split;[change(0=w2n bank-w2n amount);lia|rewrite <-Diff,n2w_w2n;reflexivity].
- destruct(YcM _ _ _ _ _ _ Test)as(v & Save & End).
assert(X:eval entry(Op Sub[Var Local(strlit "sgl");Var Local(strlit "amount")])=Some(ValWord(bank-amount)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Be,Ae;reflexivity).
destruct(YbE _ _ _ _ _ _(Ydy entry _ ev 72 G)X Save)as(_ & New & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists reg,(bank-amount)%w,debt;split.
+ change(YbQM v ev reg(bank-amount)%w debt);unfold YbQM,Yj.
split;[rewrite Other by frame_offsets;exact R|split;[exact New|rewrite Other by frame_offsets;exact D]].
+ rewrite word_sub_w2n by(apply WORD_LS;lia);replace(w2n amount-w2n bank)with 0 by lia;rewrite(proj1 WORD_ADD_0);repeat split;try reflexivity;lia.
Qed.

Import QGL.
Theorem YdUn {F} (s t:state 64 F)ev reg bank spill amount ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
(forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->
YbQM s ev reg bank spill ->
evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom Fields Run.
destruct(YljV s t ev reg bank spill amount ret C Ev A Dom Fields Run)as(r & b & d & (Reg & _ & Debt) & Sum & Bank & ->).
destruct Fields as(R & _ & S);rewrite(Yb3A s ev _ _ R S),(Yb3A t ev _ _ Reg Debt).
pose proof(YaE0 spill(n2w(w2n amount-w2n bank)))as Cap.
rewrite w2n_n2w,N.mod_small in Cap by(pose proof(w2n_lt amount);lia);lia.
Qed.
End Q1C.

Module Q3J.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.
Definition YdY9:list N:=[64;72;192].
Definition YabE:=[strlit "add_sat"].
Example state_charge_writes_checked:
List.forallb(Ya2v(Ydv YabE)YdY9)YabE=true /\
List.forallb(preserves_key(strlit "ev")4)YabE=true /\
bound_frame_writes(Ydv YabE)YdY9(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgDt {F}(s t:state 64 F)ev rec tail amount ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros M(Ev & Cur & Ch)Geo A Run;pose proof(YcQ1 s ev M(proj1 Geo))as Dom.
destruct(Yj s ev 64)as[reg]eqn:Reg;destruct(Yj s ev 72)as[bank]eqn:Bank;destruct(Yj s ev 192)as[spill]eqn:Spill.
pose proof(YdUn s t ev reg bank spill amount ret(proj1 M)Ev A Dom(conj Reg(conj Bank Spill))Run)as Bound.
destruct state_charge_writes_checked as(Calls & Globals & Slots).
assert(Outside:forall addr,(forall i,List.In i YdY9 ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Far;pose proof(YcJA _ s ev _ _ addr(proj1 M)Ev(Yyb _ _ Globals)(YcJz _ _ Calls)Slots Far)as Safe.
exact(YgH _ _ _(proj1 M)Safe(_,s) (reached_root _ _)eq_refl _ _ Run). }
destruct(Yag3 _ _ _ Geo)as(Room & Head & Older).
assert(Keep:forall a,Yasi ev a ->memory t a=memory s a).
{ intros a H;apply Outside;intros i[<-|[<-|[<-|[]]]];apply YSA;try assumption;lia. }
assert(Flag:Ybh t ev 104=Ybh s ev 104).
{ unfold Ybh,Yj;rewrite Outside;[reflexivity|intros i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite !YvO in Eq by lia;lia]. }
assert(Bits:YgO t ev rec=YgO s ev rec).
{ unfold YgO;rewrite Flag;unfold Ybh,Yj;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split.
- split;[rewrite(Yao _ _(proj1 active_writer_table) (Yh guestFn_charge_state_gas,s) (proj1 M)eq_refl _ _ Run);exact Ev|split].
+ rewrite(Yao _ _(proj2 active_writer_table) (Yh guestFn_charge_state_gas,s) (proj1 M)eq_refl _ _ Run);exact Cur.
+ apply(YaEM s t ev rec _(Yasi ev)Ch);[intros f[<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(YG7 t(ev,rec)+Ygp t tail<=YG7 s(ev,rec)+Ygp s tail).
rewrite(Y4E s t tail _ Older Keep);unfold YG7;cbn[fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Q3J.

Module QAU.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Q21.
Import QTm QyE QaC.
Definition YXw:=discard "state_restore" [Var Local(strlit "csnap")].
Definition YcNa:=match Yco with If _ yes _=>yes|_=>panLang.Skip end.
Definition YelG:=match YcNa with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YcjW:=match YelG with If _ yes _=>yes|_=>panLang.Skip end.
Example failed_prefix_shape:Yco=If YRH YcNa panLang.Skip /\
YcNa=Dec(strlit "csnap")One(YdPq 96)YelG /\
YelG=If(Cmp Equal(Ykx 160)(Const(n2w 0)))YcjW YXw.
Proof. repeat split;reflexivity. Qed.
End QAU.

Module QbRC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Import QtS Qj6 Qjq QAU.
Import Qag Qac Qcv QafL QaaY.
Definition YaVd {F}(p:prog 64):=forall(s t:state 64 F)exn,
code s=Yi ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t) ->Yx t=Yx s.
Lemma Ykw4 {F} p:Ylk(fun _=>false)p=true ->@YaVd F p.
Proof. intros Check s t x C E;exact(Yf6 _ YgZ _ Check s t _ C E). Qed.
Lemma YfMt {F} key sh e p:@YaVd F p ->@YaVd F(Dec key sh e p).
Proof.
intros S s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:Body;injection E as -> <-.
exact(S(set_var key v s)u x C Body).
Qed.
Lemma Yf4N {F} g yes q:always_leaves yes=true ->@YCz F yes ->@YaVd F q ->
@YaVd F(Seq(If g yes panLang.Skip)q).
Proof.
intros Leaves Safe Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)eqn:Guard.
- destruct(evaluate(yes,s))as[[r|]u]eqn:Y;[injection E as -> ->;exact(False_rect _(Safe _ _ _ C Y))|exact(False_rect _(Yfp9 _ Leaves _ _ Y))].
- rewrite(evaluate_eqn panLang.Skip)in E;exact(Q s t x C E).
Qed.
Lemma YhN3 {F} key sh f es q:
(forall(vs:list(panSem.v 64))b ls rt,lookup_code Yi f vs=Some(b,(ls,rt)) ->Ylk(fun _=>false)b=true) ->
@YaVd F q ->@YaVd F(DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as -> <-.
pose proof(Safe(set_var key v(set_locals(locals s)z))u x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Q)as End.
exact(eq_trans End(Yf6 _ YgZ _(Pure _ _ _ _ L) (set_locals ls(dec_clock s))z _ C B)).
- injection E as -> -> <-;exact(Yf6 _ YgZ _(Pure _ _ _ _ L) (set_locals ls(dec_clock s))z _ C B).
Qed.
Theorem YdaD {F}:@YaVd F(Yh guestFn_charge_state_gas).
Proof.
apply YfMt,YfMt,Yf4N;[reflexivity|apply(Yzt _(@YmM F 1));reflexivity|].
apply YhN3.
- intros vs b ls rt L;unfold lookup_code in L.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
- apply Yf4N;[reflexivity|apply(Yzt _(@YmM F 1));reflexivity|apply Ykw4;reflexivity].
Qed.
End QbRC.

Module Qajm.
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
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.
Import Q3J QWu QbRC QFK Qayg.
Definition YbZO state_fee:=if state_fee:bool then strlit "charge_state_gas" else strlit "charge_gas".
Definition Yev0 state_fee:=Yh(if state_fee:bool then guestFn_charge_state_gas else guestFn_charge_gas).
Example gas_fee_lookup state_fee:FLOOKUP Yi(YbZO state_fee)=Some([(strlit "amount",One)],(Yev0 state_fee,One)).
Proof. destruct state_fee;vm_compute;reflexivity. Qed.
Definition YgAC state_fee(amount:word 64)(normal:bool):N:=if(negb state_fee && normal)%bool then w2n amount else 0.
Theorem YiU8 {F}(s t:state 64 F)state_fee arg amount ev rec tail r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->eval s arg=Some(ValWord amount) ->
evaluate(Y2v(YbZO state_fee)arg,s)=(r,t) ->(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+YgAC state_fee amount(match r with None=>true|_=>false end)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place A E End;unfold Y2v in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite(proj1 M),gas_fee_lookup in E.
destruct(_ && _)%bool in E;[|injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
destruct(clock s=?0)in E;[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad|];rewrite fix_clock_evaluate in E.
set(en:=unary_entry s(strlit "amount")amount).
lazymatch type of E with context[evaluate(Yev0 _,?st)]=>change st with en in E end.
destruct(YrG s en ev rec tail eq_refl Ch)as(Ce & We).
assert(Amt:Ya en(strlit "amount")amount)by(unfold en,unary_entry,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate(Yev0 state_fee,en))as[[o|]v]eqn:Call;[destruct o as[| | | |out|tag exn|evt]|];try solve[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
- destruct(negb _)in E;[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad|injection E as <- <-].
assert(Done:YaK v ev rec tail /\Ygp v((ev,rec)::tail)+YgAC state_fee amount true<=Ygp en((ev,rec)::tail)).
{ destruct state_fee.
- destruct(YgDt en v ev rec tail amount out M Ce Place Amt Call)as(Cv & Weight);split;[exact Cv|change(Ygp v((ev,rec)::tail)+0<=Ygp en((ev,rec)::tail));lia].
- destruct(YboS en v ev rec tail amount out M Ce Place Amt Call)as(Cv & Weight);split;[exact Cv|change(Ygp v((ev,rec)::tail)+w2n amount<=Ygp en((ev,rec)::tail));lia]. }
destruct Done as(Cv & Less);destruct(YrG v(set_locals(locals s)v)ev rec tail eq_refl Cv)as(Ct & Wt);split;[exact Ct|rewrite Wt,<-We;exact Less].
- injection E as <- <-;destruct End as[Bad|[x B]];[discriminate Bad|injection B as -> ->].
assert(Same:Yx v=Yx en).
{ destruct state_fee;[exact(YdaD en v _(proj1 M)Call)|exact(Yafp en v _ _(proj1 M)Call)]. }
destruct(YrG en(empty_locals v)ev rec tail Same Ce)as(Ct & Wt);split;[exact Ct|destruct state_fee;change(Ygp(empty_locals v) ((ev,rec)::tail)+0<=Ygp s((ev,rec)::tail));lia].
Qed.
End Qajm.

Module QaMd.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Definition Ybx9(ev rec:word 64):list(word 64):=[(rec+n2w 16)%w;(ev+n2w 64)%w;(ev+n2w 192)%w].
Lemma YbOO {F}(s t:state 64 F)ev rec cap:root_credit s ev rec cap ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->
(forall a,List.In a(Ybx9 ev rec) ->memory t a=memory s a) ->root_credit t ev rec cap.
Proof.
intros Credit Ge Gc Mem.
destruct Credit as((Ev & Cur & Ch) & Gas).
assert(K:Yj s rec 16=panSem.Word(n2w 0))by(inversion Ch as[ec rc H|ec rc pa pr kind msg fs NZ L Older];subst;[exact H|inversion Older]).
split.
- split;[rewrite Ge;exact Ev|split;[rewrite Gc;exact Cur|]].
apply spill_root;unfold Yj;rewrite Mem;[exact K|left;reflexivity].
- unfold spendable,Ybh,Yj;rewrite !Mem;[exact Gas|right;right;left;reflexivity|right;left;reflexivity].
Qed.
Lemma YeTX {F} root(start:state 64 F)site f args ev rec cap:
code start=Yi ->Yme f=true ->
(forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->
forall a,List.In a(Ybx9 ev rec) ->YeI p(set_locals ls(dec_clock s))a) ->
YcC root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros Code Allowed Layout s p ls rt r t At Credit Enter Run End.
pose proof(YN _ _ Code _ _ At)as Cs;set(en:=set_locals ls(dec_clock s))in *.
assert(Mem:forall a,List.In a(Ybx9 ev rec) ->memory t a=memory s a).
{ intros a I;exact(YgH p en a Cs(Layout s p ls rt At Enter a I) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter)r t Run). }
assert(G:forall key,List.forallb(entry_ok key Yme)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yao _ _ Table(p,en)Cs(Yzm _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
exact(YbOO s t ev rec cap Credit(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))Mem).
Qed.
End QaMd.

Module QcBH.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QdQ Qav.
Local Opaque evaluate.
Import QbN QaC Qg1 Qa7 QaMD.
Import Qb7W QiG Qib.
Import QPo.
Import QZ QaF Qak QaJ Qat Qag Qcv.
Import QcE QbRn Qbtd Qag6 QQ Qap.
Import Parameters.
Theorem Yh7E {F}(s t:state 64 F)pc len r:
mapped s ->Ya s(strlit "pc")pc ->Ya s(strlit "n")len ->
evaluate(Yaaz,s)=(r,t) ->
(r=None ->w2n len<=w2n pc+33*Yadi s) /\(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc t r;remember(clock s)as k eqn:K;revert s K.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> pc t r M P N Run.
change(evaluate(While YaOV YPl,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s YaOV)as[[[flag]| | ]|]eqn:G;try solve[injection Run as <- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ injection Run as <- <-;split;[intros _|discriminate].
apply bool_decide_spec in Z;subst flag;cbn[YaOV eval]in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0):panSem.v 64)=Some(ValWord(n2w 0)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0)eqn:Zero;[injection Run as <- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(YPl,dec_clock s))as[[exit|]u]eqn:Step.
{ pose proof(Yih YPl eq_refl _ _ _ Step)as Fall;destruct exit;try contradiction;injection Run as <- <-;split;discriminate. }
destruct(YdBJ(dec_clock s)u pc P Step)as(d & Width & Next).
pose proof(Yor(strlit "n")YPl 0 eq_refl(dec_clock s)len N)as Nu;rewrite Step,(proj1 WORD_ADD_0)in Nu.
assert(Lt:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Step)as C;cbn[clock dec_clock set_clock]in C;lia).
destruct(IH _ Lt u eq_refl(pc+d)%w t r(YP _ _ _ _ Step M)Next Nu Run)as(Done & NoReturn).
split;[intro Success|exact NoReturn];specialize(Done Success).
pose proof(YeCr(dec_clock s)u M Step)as Drop;change(Yadi(dec_clock s))with(Yadi s)in Drop.
unfold word_add in Done;rewrite w2n_n2w in Done;pose proof(N.Div0.mod_le(w2n pc+w2n d)(dimword 64));lia.
Qed.
Import Qbhr QaX Qat Qdr.
Theorem YkOc {F}(s t:state 64 F)len ret:
mapped s ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len<=33*(heapEnd-sourceBase).
Proof.
intros M Len E;rewrite Ydn0 in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & u & last & Args & Look & Alloc & Body & End).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Me:mapped entry)by exact(YP _ _ _ _ Alloc M).
assert(Le:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(Yp5 _ _ _ _ _ _ Body)as(vs2 & p & local & sh & val & z & A & L & Clear & Scan).
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init & v & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(P:Ya st0(strlit "pc")(n2w 0) /\Ya st0(strlit "n")len)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(M0:mapped st0)by exact(YP _ _ _ _ Clear Me).
change(evaluate(Seq Yaaz YcI0,st0)=(Some(panSem.Return ret),v))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(Yaaz,st0))as[r mid]eqn:ScanLoop.
destruct(Yh7E st0 mid(n2w 0)len r M0(proj1 P)(proj2 P)ScanLoop)as(Bound & NoReturn).
destruct r as[out|];[injection Loop as -> ->;exfalso;apply(NoReturn ret);reflexivity|].
specialize(Bound eq_refl);change(w2n len<=33*Yadi st0)in Bound.
eapply N.le_trans;[exact Bound|apply N.mul_le_mono_l].
unfold Yadi;destruct(eval st0 Ybtl)as[[[addr]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Corollary Ye1y {F}(s t:state 64 F)len ret:
mapped s ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len+63<dimword 64.
Proof.
intros M L E;pose proof(YkOc s t len ret M L E)as Bound.
let bound:=eval vm_compute in(33*(heapEnd-sourceBase))in change(w2n len<=bound)in Bound.
change(dimword 64)with 18446744073709551616;lia.
Qed.
End QcBH.

Module QiX.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import Qag6 Qbtd Qbhr.
Import QcBH QQ QZI QXi QgB Qmo Qkw Qbh.
Lemma YkNB {F}(s t:state 64 F)msg len ret:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 120=panSem.Word len ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Sr Len E;pose proof(proj1 Map)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybc s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
exact(Ye1y entry z len rv Map eq_refl Call).
Qed.
Theorem YkN4 {F}(s t:state 64 F)msg fp sp len ret:
mapped s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len E.
destruct(Yj s msg 40)as[gas]eqn:G;destruct(Yj s msg 48)as[bank]eqn:B.
destruct(YcQ6 s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)
as(u & last & e & _ & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:Yj u msg 120=panSem.Word len).
{ unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len. }
exact(YkNB u last msg len ret(MapU Map)Mu Lu Run).
Qed.
Theorem YFz {F}(s t:state 64 F)ev msg fp sp len ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Ev Msg Fp Sp Order Sep Room Len E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
exact(YkN4 entry u msg fp sp len val Map eq_refl Fp Sp Order Sep Room Len New).
Qed.
End QiX.

Module QKw.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import QhG QhL QcR QaJ QaF Qa0.
Lemma Yg8P {F}(s t:state 64 F)ev rec w cap:
root_credit s ev rec cap ->Yi9 ev rec[] ->Ya s(strlit "snapshot")w ->
evaluate(Ytn,s)=(None,t) ->root_credit t ev rec cap.
Proof.
intros Fund Geo W Run;pose proof(proj1(proj2(proj1 Fund)))as Cur.
destruct(Ybi _ _ _ _ Run)as(_ & G).
destruct(YbE _ _ _ _ _ _(Ydy s _ rec 24 Cur) (W:eval s(Var Local(strlit "snapshot"))=_)Run)as(_ & _ & AA).
apply(YbOO s t ev rec cap Fund);[rewrite G;reflexivity|rewrite G;reflexivity|].
pose proof(proj1(Yag3 _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
intros a[<-|[<-|[<-|[]]]];apply AA;intro Eq;apply(f_equal w2n)in Eq;rewrite !YvO in Eq by lia;lia.
Qed.
End QKw.

Module QpF.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import Parameters.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Import QbB QhG QKw QaQ QdH Qay QaH Qaa.
Import QmU.
Definition Ya6o {F}(s:state 64 F)msg:=Y7 s /\w2n msg+176<=scratchStart /\Ybh s msg 40<=200000000.
Lemma YdGG {F}(s t:state 64 F)msg:Yx t=Yx s ->Ya6o s msg ->Ya6o t msg.
Proof.
intros Eq((hp & fp & sp & Ptr & Ord) & Range & Gas);unfold Yx in Eq;injection Eq as Mem Globals.
split;[exists hp,fp,sp;split;[unfold YaL;rewrite Globals;exact Ptr|exact Ord]|split;[exact Range|unfold Ybh,Yj in *;rewrite Mem;exact Gas]].
Qed.
End QpF.

Module Qnc.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Definition YapZ {F}(s:state 64 F)msg:=exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp /\w2n msg+176<=w2n hp /\Ybh s msg 40<=200000000.
Lemma YfpP {F}(s:state 64 F)msg:YapZ s msg ->Ya6o s msg.
Proof. intros(hp & fp & sp & Ptr & Ord & End & Cap);split;[exists hp,fp,sp;auto|split;[unfold YbK in Ord;lia|exact Cap]]. Qed.
Definition YqV:=[seq_second;binding_tail;seq_second;declaration_tail].
Definition Ya6S:=YEx(loc "out")(Const(n2w 96)).
Definition YbrO:=Dec(strlit "frame")One(Const(n2w 0))YdI.
Definition Ybnk:=Seq Ya6S YbrO.
Definition Ybu7:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]Ybnk.
Lemma YbOS:Yjo=Seq panLang.Skip Ybu7.
Proof. reflexivity. Qed.
Lemma YQt {F} ds rest p(s:state 64 F)q t:
follows_route(ds++rest)p s q t ->exists b u,follows_route ds p s b u /\follows_route rest b u q t.
Proof.
revert p s;induction ds as[|d tail IH];intros p s H.
- exists p,s;split;[split;reflexivity|exact H].
- destruct H as(b & u & D & E & R);destruct(IH _ _ R)as(c & v & L & S);exists c,v;split;[exists b,u;auto|exact S].
Qed.
Local Opaque YdI evaluate Yi guestAst.
Lemma YgwZ {F} (s t:state 64 F)q msg:
code s=Yi ->Ya s(strlit "msg")msg ->YapZ s msg ->
follows_route YqV Yjo s q t ->q=YdI /\Ya t(strlit "msg")msg /\YapZ t msg.
Proof.
intros C Msg(hp & fp & sp & P & O & End & Gas)H;rewrite YbOS in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold Ybu7 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(YAB _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> & Room & New & Order & Mem)end.
change(w2n hp+96<=w2n(Yaa hp(n2w 96)))in Room.
unfold Ybnk in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(Ya6S,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YNX st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yaa hp(n2w 96)));lia)E)as(Loc & Glob & Clean)end.
unfold YbrO in Decl;inversion Decl;subst;split;[reflexivity|split].
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+ exists(Yaa hp(n2w 96)),fp,sp;split;[unfold YaL;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[lia|]]].
unfold Ybh,Yj in Gas|-*;cbn[set_var set_locals memory];rewrite Clean.
* cbn[set_var set_locals memory]in *;rewrite Mem;exact Gas.
* left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma YeNo {F}(s t:state 64 F):
follows_route[seq_first;conditional_no]YdI s(YtD(strlit "process_message"))t ->t=s.
Proof.
intros H;rewrite(proj2 Ytt)in H.
destruct H as(p & u & [= <-] & First & q & last & [= <-] & Branch & _ & <-).
inversion First;subst;inversion Branch;subst;reflexivity.
Qed.
Lemma Yaog {F} (entry u:state 64 F)p:code entry=Yi ->
follows_route YqV Yjo entry p u ->FLOOKUP(locals u)(strlit "msg")=FLOOKUP(locals entry)(strlit "msg") /\p=YdI.
Proof.
intros C Prefix;rewrite YbOS in Prefix.
destruct Prefix as(o & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & tail & [= <-] & Decl & Q & T);subst p u.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold Ybu7 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;discriminate L end.
- unfold Ybnk in Clear;inversion Clear;subst;unfold YbrO in Decl;inversion Decl;subst.
match goal with E:evaluate(Ya6S,_)=(None,_) |- _=>pose proof(QaP.Ybl(strlit "msg")Ya6S eq_refl _ _ _ E Logic.I)as Keep end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qnc.

Module Qi9.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Definition Yra {F}(s:state 64 F)(msg:word 64):=exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp /\w2n msg+176<=w2n hp.
Lemma Yad4 {F}(s t:state 64 F)msg:globals t=globals s ->Yra s msg ->Yra t msg.
Proof. intros G(hp & fp & sp & Ptr & Ord & Range);exists hp,fp,sp;split;[unfold YaL;rewrite G;exact Ptr|auto]. Qed.
Lemma YgQi {F}(s:state 64 F)msg:Yra s msg ->Ybh s msg 40<=200000000 ->YapZ s msg.
Proof. intros(hp & fp & sp & Ptr & Ord & Range)Gas;exists hp,fp,sp;auto. Qed.
Theorem YbcR {F}(s t:state 64 F)ret:code s=Yi ->Y7 s ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists msg,ret=ValWord msg /\Yra t msg.
Proof.
intros C(hp & fp & sp & Ptr & Ord)E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;rewrite C in L;destruct(YAB _ _ _ _(dec_clock s)u hp fp sp _ C Ptr Ord L B)as(-> & Room & New & Order & Mem).
change(w2n hp+176<=w2n(Yaa hp(n2w 176)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as <-.
destruct(Ydnl entry z hp _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)L2 ltac:(unfold YbK in Ord;tauto)ltac:(pose proof(w2n_lt(Yaa hp(n2w 176)));lia)Clear)as(G & _).
pose proof(Yuw _ _ _ _ End)as V;change(Ya entry(strlit "m")hp)in M;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst last;exists hp;split;[reflexivity|].
exists(Yaa hp(n2w 176)),fp,sp;split;[unfold YaL;change(YaL z(Yaa hp(n2w 176))fp sp);unfold YaL;rewrite G;exact New|auto].
Qed.
End Qi9.

Module QcS3.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qay Qa5 QaH Qdt.
Open Scope N_scope.

Section Analysis.
Variable charge : prog 64 -> N.
Variable allowance : mlstring -> N.
Definition Yerr(p:prog 64) := match p with
| Call _ _ _ | DecCall _ _ _ _ _ | Store _ _=>charge p | _=>0 end.
 
Fixpoint event_quote(p:prog 64) : option N :=
match p with
| Seq x y=>Yto(event_quote x) (event_quote y)
| If _ x y=>YCC N.max(event_quote x) (event_quote y)
| Dec _ _ _ b=>event_quote b
| While _ b=>match event_quote b with Some 0=>Some 0 | _=>None end
| Call(Some(_,Some(_,(_,h))))f _ | DecCall _ _ f _ h =>
Ylp(Yerr p + allowance f) (event_quote h)
| Call _ f _=>Some(Yerr p + allowance f)
| _=>Some(Yerr p)end.
Definition Yfxu(f:mlstring) (p:prog 64) :=
match event_quote p with Some n=>n<=?allowance f | None=>false end.
Definition table_ok(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) := forall f args p sh,
FLOOKUP tab f=Some(args,(p,sh)) -> Yfxu f p=true.
Lemma Yh0F rows tab :
forallb(fun row=>Yfxu(fst row) (fst(snd(snd row))))rows=true ->
table_ok tab -> table_ok(FUPDATE_LIST tab rows).
Proof.
revert tab;induction rows as[|[f[args[p sh]]]rows IH];intros tab Q T;[exact T|].
apply Bool.andb_true_iff in Q as[B Q]. apply IH;[exact Q|].
intros fn ps body ret L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[->|].
- injection L as <- <- <-;exact B.
- eapply T;exact L.
Qed.
Hypothesis guest_checked : table_ok Yi.
Section Soundness.
Context {F:Type}.


Local Opaque Yi evaluate.







End Soundness.
End Analysis.
End QcS3.

Module Qdif.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qay Qa5 QaH Qdt.
Open Scope N_scope.

Import QcS3.

Definition system_entry := strlit "process_unchecked_system_transaction".
Definition YiB9(p:prog 64) : N :=
match p with
| Call _ f _ | DecCall _ _ f _ _ => if decide(f=system_entry)then 1 else 0
| _ => 0 end.
Definition body_allowance(f:mlstring) : N :=
if decide(f=strlit "process_checked_system_transaction")then 1 else
if decide(f=strlit "process_general_purpose_requests")then 4 else
if existsb(fun n=>bool_decide(f=n))
[strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";
strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";
strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]
then 6 else 0.

Definition YlVE : table_ok YiB9 body_allowance Yi.
Proof. apply Yh0F;[vm_compute;reflexivity|intros f ps p sh L;discriminate L]. Qed.
End Qdif.

Module QeA.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qdif QcS3 QaH QT QN QbFl.
Open Scope N_scope.

Definition Ylst(bank:bool) : N := if bank then 97920*16 else 30000000.
Definition Yf2y(bank:bool) : exp 64 := if bank then
Panop Mul[Const(n2w 97920);Const(n2w 16)]else Const(n2w 30000000).
Definition YiT7(bank:bool) : prog 64 :=
Store(Op Add[Var Local(strlit "m");Const(n2w(if bank then 48 else 40))]) (Yf2y bank).












Lemma YiT8 {F} bank(s:state 64 F) :
eval s(Yf2y bank)=Some(ValWord(n2w(Ylst bank))).
Proof. destruct bank;reflexivity. Qed.
End QeA.

Module Qdb.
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
Import QeA.
Fixpoint spine_route(mark:prog 64->bool)(p:prog 64):list lexical_edge:=
if mark p then[]else match p with
|Seq _ b=>seq_second::spine_route mark b|Dec _ _ _ b=>declaration_tail::spine_route mark b
|DecCall _ _ _ _ b=>binding_tail::spine_route mark b|_=>[]end.
Definition YKZ(p:prog 64):=match p with DecCall _ _ f _(Seq panLang.Skip(Seq(Call _ g _)_))=>
bool_decide(f=strlit "process_message_call")&&bool_decide(g=strlit "incorporate_tx_into_block")|_=>false end.
Definition YNC(p:prog 64):=match p with DecCall _ _ f _(Dec k _ _ _)=>
bool_decide(f=strlit "process_message_call")&&bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition Yah6:=match find_binding(strlit "m")(Yh guestFn_process_unchecked_system_transaction)with Some p=>p|None=>panLang.Skip end.
Definition Yah9:=match find_binding(strlit "m")launch_tail with Some p=>p|None=>panLang.Skip end.
Definition Ydcc:=spine_route YKZ Yah6.
Definition Yhje:=spine_route YNC Yah9.
Example system_constructor_route:unique_route Ydcc YKZ Yah6 Yg0.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_constructor_route:unique_route Yhje YNC Yah9 Ydd.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdb.

Module QrY.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Definition Yccp {F}(paid:bool)(s:state 64 F)msg:=mapped s /\Ya s(strlit "m")msg /\Yra s msg /\
(paid=true ->Yj s msg 40=panSem.Word(n2w 30000000)).
Definition system_phase {F} paid ds p:=forall(s last:state 64 F)msg,Yccp paid s msg ->
follows_route ds p s Yg0 last ->Yccp true last msg.
Definition Ydb4 {F} paid next p:=forall(s t:state 64 F)msg,Yccp paid s msg ->evaluate(p,s)=(None,t) ->Yccp next t msg.
Lemma Yluv {F} paid next a b ds:a<>b ->@Ydb4 F paid next a ->
@system_phase F next ds b ->@system_phase F paid(seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact(q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma YeJK {F} paid next s t msg off rhs:
Yccp paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg 40=panSem.Word(n2w 30000000)) ->Yccp next t msg.
Proof.
intros(Map & M & Region & _)W Keep;destruct(Ybi _ _ _ _ W)as(L & G).
split;[eapply YP;eassumption|split;[unfold Ya;rewrite L;exact M|split;[exact(Yad4 s t msg G Region)|exact Keep]]].
Qed.
Lemma YlF9 {F} off rhs:@Ydb4 F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply YeJK;[exact H|exact W|discriminate]. Qed.
Lemma YiT9 {F}:@Ydb4 F false true(YiT7 false).
Proof.
intros s t msg H W;eapply YeJK;[exact H|exact W|intro _H].
exact(proj1(proj2(YbE _ _ _ _ _ _(Ybc _ _ _ _(proj1(proj2 H))) (YiT8 false s)W))).
Qed.
Lemma YjoR {F} off e:40<off<176 ->@Ydb4 F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply YeJK;[exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & Gas).
specialize(Gas eq_refl);unfold Yj in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(Ysh s t _ _(msg+n2w off)%w(w2n msg+off)Map(Ybc _ _ _ _ M)ltac:(rewrite Yq by lia;lia)W).
rewrite Yq by lia;lia.
Qed.
Lemma Yluz {F}:@Ydb4 F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma Yj26 {F}:@system_phase F true[]Yg0.
Proof. intros s last msg H(_ & <-);exact H. Qed.
Lemma system_table {F} key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new ->
@system_phase F true ds b ->@system_phase F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last msg(Map & M & (hp & fp & sp & Ptr & Ord & End) & Paid) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(YbKx _ _ _ _ _ _ _(msg+n2w 40)%w L Map B))as Frame;
pose proof(YP _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next & P & O & Grow & Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
intro _H;unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.
End QrY.

Module Qq2.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Definition system_fields:=match Yah6 with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YKZ system_fields.
Lemma Yapt:Yah6=DecCall(strlit "m")One(strlit "msg_new")[]system_fields /\Ydcc=binding_tail::system_field_steps.
Proof. split;reflexivity. Qed.
Lemma YjhA {F}:@system_phase F false system_field_steps system_fields.
Proof.
repeat first[exact Yj26|
eapply Yluv;[discriminate|first[apply YiT9|apply YlF9|apply YjoR;split;reflexivity|apply Yluz]|]|
apply system_table;[discriminate|discriminate|]].
Qed.
Local Opaque system_fields system_field_steps Yg0 Yi.
End Qq2.

Module QaAK.
Import Base Classical.
Import words.
Import string.
Import finite_map.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qag QQ.
Open Scope N_scope.
Section SingleEffect.
Variable allow:mlstring->bool.
Variable writer:mlstring.
Fixpoint single_effect(p:prog 64):bool:=match p with
| Seq a b=>(Ylk allow a && single_effect b)||(single_effect a && Ylk allow b)
| If _ a b=>single_effect a && single_effect b
| Dec _ _ _ b=>single_effect b
| DecCall _ _ f _ b=>allow f && single_effect b
| Call(Some(None,None))f _=>allow f || bool_decide(f=writer)
| _=>Ylk allow p end.
Context {F:Type} (env:@read_env F allow).




Local Opaque Yi evaluate Ylk.


End SingleEffect.
End QaAK.

Module Qa7V.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN Qag Qcv QbbA QhI QQ QT.

Lemma Ydz8 {F}:@Y1L F(Yh guestFn_precompile_index).
Proof.
apply(@Yf6 F(grant(strlit "is_zero_bytes")no_reads)).
- apply YaBn;[apply YgZ|].
apply(YaxJ no_reads _ _ _ _ YdfO YgZ);reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma Ycpg:FLOOKUP Yi(strlit "precompile_index")=
Some([(strlit "addr",One)],(Yh guestFn_precompile_index,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End Qa7V.

Module Qa6s.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import Qgg QcZ.
Import QdW Qawg QbF Qa7V.
Lemma frame_values_preserved {F} (s t:state 64 F):
Yx t=Yx s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap);unfold Yx in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yj in *;rewrite Mem,Gl;auto 8.
Qed.
End Qa6s.

Module Qdig.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import QJ QQ Qag Qcv QN.
Open Scope N_scope.

 
Fixpoint needs_call_data(p:prog 64):bool:=match p with
| panLang.Skip|panLang.Return _=>false
| Seq a b=>needs_call_data a || needs_call_data b
| _=>true end.




Section Context.
Context {F:Type} (P:state 64 F->Prop)
(keep:forall s t,Yx t=Yx s -> P s -> P t)
(allow:mlstring->bool) (env:@read_env F allow).





End Context.
End Qdig.

Module QVj.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa6s Qdig Qa7V QdW Qalo QJ Qdn Q7i QT QN Qawg QQ Qdx Qb6 QUz Qag Qcv QaET Qay.
Open Scope N_scope.

Local Opaque Yi.
Definition Ya45:=grant(strlit "precompile_index")no_reads.
Lemma Yima {F} f ps b sh:
FLOOKUP Yi f=Some(ps,(b,sh)) -> @Y1L F b -> @Y8A F f.
Proof.
intros D B vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_ && _)%bool;[injection L as <- _ _;exact B|discriminate L].
Qed.
Lemma Yanq {F}:@read_env F Ya45.
Proof.
apply YaBn;[exact YgZ|].
exact(Yima _ _ _ _ Ycpg Ydz8).
Qed.








Import Qoy.



Local Opaque YbEw Yi YjT.
End QVj.

Module QaHi.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QZ.
Import QhY.
Import QWu QaJ Qap QiG QbF.
Import Qs9 QaF Qag Qat.
Lemma Yd3B {F} (s t:state 64 F)ev rec tail offset:
YaK s ev rec tail ->Yi9 ev rec tail ->offset<280 ->~List.In offset YaHy ->
globals t=globals s ->(forall a,a<>(ev+n2w offset)%w ->memory t a=memory s a) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)=Ygp s((ev,rec)::tail).
Proof.
intros(Ev & Cur & Chain)Place Bound Unused G Write;destruct(Yag3 _ _ _ Place)as(Room & Head & Stack).
assert(Outer:forall a,Yasi ev a ->a<>(ev+n2w offset)%w)by(intros a Far;exact(YSA _ _ _ Far Room Bound)).
assert(Cells:YUg((ev,rec)::tail) (fun a=>a<>(ev+n2w offset)%w)).
{ intros f[<-|In].
- split.
+ intros i I Eq;apply(f_equal w2n)in Eq;assert(i<280)by(cbn[YaHy List.In]in I;intuition lia).
cbn[fst]in Eq;rewrite !Yq in Eq by lia;apply Unused;replace offset with i by lia;exact I.
+ intros i I;apply Outer;exact(Head i I).
- exact(YbeT tail _ _ Outer Stack f In). }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
exact(YaEM _ _ _ _ _ _ Chain(fun f I=>proj2(Cells f I))Write).
- exact(Y4E _ _ _ _ Cells Write).
Qed.
Lemma Yk0i {F} (s t:state 64 F)ev rec tail offset e r:
YaK s ev rec tail ->Yi9 ev rec tail ->offset<280 ->~List.In offset YaHy ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
evaluate(Store(Yfl(strlit "ev")offset)e,s)=(r,t) ->
locals t=locals s /\YaK t ev rec tail /\Ygp t((ev,rec)::tail)=Ygp s((ev,rec)::tail).
Proof.
intros Ch Place Bound Unused Scalar E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ydy s _ ev offset(proj1 Ch))in E.
destruct(eval s e)as[v|]eqn:V in E;[|injection E as _ <-;auto].
destruct(Scalar v V)as(w & ->);cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec _)in E;injection E as _ <-;[|auto].
split;[reflexivity|];lazymatch goal with |-YaK ?u _ _ _ /\ _=>apply(Yd3B s u ev rec tail offset Ch Place Bound Unused eq_refl)end.
intros a Apart;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End QaHi.

Module QaHP.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QZ.
Import QhY.
Import QWu QaJ Qap QiG QbF.
Import QaF Qag Qat.
Import QaHi QcJ Qgk Qcv QeO Qs9 Qayg.
Definition YfBp {F} ev rec tail cap(s:state 64 F):=YaK s ev rec tail /\Ygp s((ev,rec)::tail)<=cap.
Definition YddE {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Lemma Yhk9 {F} key keys(s t:state 64 F)w:
YddE keys s ->YddE(key::keys) (set_var key(ValWord w)(set_locals(locals s)t)).
Proof.
intros K x In;destruct(decide(x=key))as[->|Dif].
- exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct In as[Eq|In];[congruence|];destruct(K x In)as(v & W);exists v;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Definition word_value keys(e:exp 64):bool:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))keys
|panLang.Const _|panLang.Load One _|Op _ _=>true|_=>false end.
Lemma YlRd {F} keys(s:state 64 F)e:
YddE keys s ->word_value keys e=true ->forall v,eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros K Check v Read;destruct e;cbn[word_value]in Check;try discriminate Check.
- injection Read as <-;eauto.
- destruct v0;try discriminate Check;apply existsb_exists in Check as(x & In & Eq);apply bool_decide_spec in Eq;subst.
destruct(K _ In)as(w & W);cbn[eval]in Read;rewrite W in Read;injection Read as <-;eauto.
- destruct s0;try discriminate Check;exact(Yhm _ _ _ Read).
- exact(Yxb _ _ _ _ Read).
Qed.

Section Cap.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64))(cap:N).
Let ok:=@YfBp F ev rec tail cap.
Lemma YcKK(s t:state 64 F):Yx t=Yx s ->ok s ->ok t.
Proof. intros Eq[Ch B];destruct(YrG s t _ _ _ Eq Ch)as(Ct & W);split;[exact Ct|lia]. Qed.
Hypothesis Place:Yi9 ev rec tail.
Definition Yef8(allow:mlstring->bool):=forall f vs b ls sh(s t:state 64 F)r,allow f=true ->
lookup_code Yi f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Lemma YhUP {f} : @Y8A F f ->forall vs b ls sh(s t:state 64 F)r,
lookup_code Yi f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros Pure vs b ls sh s t r L M[Ch B]Run.
pose proof(Pure vs b ls sh L(set_locals ls(dec_clock s))t r(proj1 M)Run)as Same.
destruct(YrG s t _ _ _ Same Ch)as(Ct & W);split;[exact Ct|lia].
Qed.
Lemma YhUK vs b ls sh(s t:state 64 F)r:
lookup_code Yi(strlit "charge_gas")vs=Some(b,(ls,sh)) ->mapped s ->ok s ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros L M[Ch B]Run;unfold lookup_code in L.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:A in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ T];apply bool_decide_spec in T.
assert(One:exists v,vs=[v])by(inversion T as[|x y xs ys Eq Tl];subst;inversion Tl;subst;eauto).
destruct One as[v ->];destruct(YahN _ _ T)as(amount & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YrG s st _ _ _ eq_refl Ch)as(Ch' & Same);destruct(YiDQ st t ev rec tail amount r M Ch' Place eq_refl Run)as(Ct & W);
change(Ygp st((ev,rec)::tail))with(Ygp s((ev,rec)::tail))in W end.
split;[exact Ct|lia].
Qed.
End Cap.
End QaHP.

Module QaID.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QZ.
Import QhY.
Import QWu QaJ Qap QiG QbF.
Import QaF Qag Qat.
Import QaHi QcJ Qgk Qcv QeO Qs9 Qayg.
Import QaHP QbV.
Definition write_field keys offsets(a e:exp 64):=match frame_offset a with Some w=>existsb(fun i=>w2n w=?i)offsets && word_value keys e|None=>false end.
Definition YchC calls keys offsets(p:prog 64):=match p with
|Store a e=>write_field keys offsets a e
|Call(Some(None,None))f _=>calls f
|_=>false end.
Fixpoint cap_check calls keys offsets(p:prog 64):bool:=match p with
|Dec k One _ b=>cap_check calls(k::keys)offsets b
|DecCall k One f _ b=>calls f && cap_check calls(k::keys)offsets b
|Seq a b=>YchC calls keys offsets a && cap_check calls keys offsets b
|If _ a b=>cap_check calls keys offsets a && cap_check calls keys offsets b
|panLang.Return _|panLang.Skip|Raise _ _=>true
| _=>YchC calls keys offsets p end.
Lemma field_address a off:frame_offset a=Some off ->a=Yfl(strlit "ev")(w2n off).
Proof.
unfold frame_offset;intros Addr;repeat first[discriminate Addr|match type of Addr with context[if bool_decide ?P then _ else _] =>
destruct(bool_decide P)eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr]end|
match type of Addr with context[match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;unfold Yfl;rewrite n2w_w2n;reflexivity.
Qed.
Section Check.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64)) (cap:N).
Let ok:=@YfBp F ev rec tail cap.
Variable calls:mlstring->bool.
Variable offsets:list N.
Hypothesis Place:Yi9 ev rec tail.
Hypothesis Off:forall i,List.In i offsets ->i<280 /\~List.In i YaHy.
Hypothesis Env:@Yef8 F ev rec tail cap calls.
Ltac YawS st H:=eapply(YcKK ev rec tail cap st _);[reflexivity|exact H].
Lemma checked_prefix keys p:YchC calls keys offsets p=true ->forall(s t:state 64 F)r,
mapped s ->YddE keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t /\(r=None ->locals t=locals s).
Proof.
destruct p;cbn[YchC];try discriminate.
- intros Q start fin r M K Ch E;unfold write_field in Q;lazymatch type of Q with context[frame_offset ?addr]=>destruct(frame_offset addr)as[off|]eqn:Addr in Q;[pose proof(field_address _ _ Addr)as Eq;subst addr|discriminate Q]end;apply Bool.andb_true_iff in Q as[A S];apply existsb_exists in A as(i & In & Same);apply N.eqb_eq in Same;subst i;set(i:=w2n off)in *.
destruct(Off i In)as(B & Unused);destruct Ch as(Chain & Limit).
destruct(Yk0i start fin ev rec tail i _ r Chain Place B Unused(YlRd keys start _ K S)E)as(Loc & Ct & Eq);split;[split;[exact Ct|lia]|auto].
- destruct o as[[[dst|] [handler|]]|];try discriminate.
intros Q start fin r M K Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;split;[YawS start Ch|discriminate]].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;split;[YawS start Ch|discriminate]].
destruct(clock start=?0);[injection E as <- <-;split;[YawS start Ch|discriminate]|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[out u]eqn:B;pose proof(Env _ _ _ _ _ _ _ _ Q L M Ch B)as Cu.
destruct out as[res|];[destruct res|];try solve[injection E as <- <-;split;[YawS u Cu|discriminate]].
destruct(negb _)in E;injection E as <- <-;split;try(YawS u Cu);auto;discriminate.
Qed.
Theorem YcKJ p:forall keys,cap_check calls keys offsets p=true ->forall(s t:state 64 F)r,
mapped s ->YddE keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t.
Proof.
induction p;intros keys Q start fin r M K Ch E;try solve[exact(proj1(checked_prefix keys _ Q start fin r M K Ch E))].
all:try solve[lazymatch type of E with evaluate(?pc,_)=_=>pose proof(Yf6 _ YgZ pc eq_refl start fin r(proj1 M)E)as Same;exact(YcKK ev rec tail cap start fin Same Ch)end].
- destruct s;cbn[cap_check YchC]in Q;try discriminate;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[v|];[|injection E as _ <-;exact Ch];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as _ <-;exact Ch].
destruct v as[[w]| | ];try discriminate S.
destruct(evaluate(p,_))as[out u]eqn:B;injection E as <- <-.
lazymatch type of B with evaluate(_,?st)=_=>assert(Cs:ok st)by(YawS start Ch);
pose proof(IHp _ Q st u out M(Yhk9 _ _ start start w K)Cs B)as Cu;YawS u Cu end.
- cbn[cap_check]in Q;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start))as[out u]eqn:B;destruct(checked_prefix _ _ A start u out M K Ch B)as(Cu & Loc).
destruct out;[injection E as _ <-;exact Cu|];refine(IHp2 keys D u fin r(YP _ _ _ _ B M)_ Cu E).
intros k In;destruct(K k In)as(w & W);exists w;unfold Ya;rewrite Loc;auto.
- cbn[cap_check]in Q;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[[[w]| | ]|];try solve[injection E as _ <-;exact Ch].
destruct(negb _);[exact(IHp1 keys A _ _ _ M K Ch E)|exact(IHp2 keys D _ _ _ M K Ch E)].
- destruct s;cbn[cap_check YchC]in Q;try discriminate;apply Bool.andb_true_iff in Q as[A D].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _ <-;exact Ch].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as _ <-;exact Ch].
destruct(clock start=?0);[injection E as _ <-;YawS start Ch|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[out u]eqn:B;pose proof(Env _ _ _ _ _ _ _ _ A L M Ch B)as Cu.
destruct out as[res|];[destruct res|];try solve[injection E as _ <-;YawS u Cu].
destruct(_ && _)%bool eqn:S;[apply Bool.andb_true_iff in S as[S _];apply bool_decide_spec in S|injection E as _ <-;YawS u Cu].
destruct v as[[w]| | ];try discriminate S.
destruct(evaluate(p,_))as[o y]eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?st)=_=>assert(Cs:ok st)by(YawS u Cu);
pose proof(IHp _ D st y o(YP _ _ _ _ B M) (Yhk9 _ _ start u w K)Cs Y)as Cy;YawS y Cy end.
Qed.
End Check.
End QaID.

Module Q8c.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QZ.
Import QhY.
Import QWu QaJ Qap QiG QbF.
Import QaF Qag Qat.
Import QaHi QcJ Qgk Qcv QeO Qs9 Qayg.
Import QaHP.
Definition arithmetic_reads:=grant(strlit "words_of")(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)).
Lemma YbCj {F}:@read_env F arithmetic_reads.
Proof.
assert(A:@Y8A F(strlit "add_sat")).
{ apply(YaxJ no_reads _[(strlit "a",One);(strlit "b",One)] (Yh guestFn_add_sat)One);[vm_compute;reflexivity|exact YgZ|reflexivity]. }
assert(E1:@read_env F(grant(strlit "add_sat")no_reads))by(apply YaBn;[exact YgZ|exact A]).
assert(B:@Y8A F(strlit "ceil32")).
{ apply(YaxJ(grant(strlit "add_sat")no_reads)_[(strlit "v",One)] (Yh guestFn_ceil32)One);[vm_compute;reflexivity|exact E1|reflexivity]. }
assert(E2:@read_env F(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)))by(apply YaBn;assumption).
unfold arithmetic_reads;apply YaBn;[exact E2|].
apply(YaxJ(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads))_[(strlit "n",One)] (Yh guestFn_words_of)One);[vm_compute;reflexivity|exact E2|reflexivity].
Qed.
Definition Yb3O:=grant(strlit "charge_gas")arithmetic_reads.
Lemma YeJN {F} ev rec tail cap:Yi9 ev rec tail ->
@Yef8 F ev rec tail cap Yb3O.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold Yb3O,grant in A.
destruct(decide _)as[<-|Other].
- exact(YhUK ev rec tail cap Place vs b ls sh s t r L M Ch Run).
- exact(YhUP ev rec tail cap(YbCj f A)vs b ls sh s t r L M Ch Run).
Qed.
End Q8c.

Module QaIE.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbq Qbh.
Import QaAK QVj QUz QeO.
Import Qalo Qcv.
Fixpoint precompile_target p(plan:pre_plan p)idx:option mlstring:=match plan with
|Last _=>None|Arm i f _ rest=>if word_cmp Equal idx i then Some f else precompile_target _ rest idx end.
Fixpoint pure_fallback p(plan:pre_plan p):bool:=match plan with Last q=>Ylk no_reads q|Arm _ _ _ rest=>pure_fallback _ rest end.
End QaIE.

Module QbML.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Definition outer_step(p:prog 64):=match p with Seq(Assign Local _ _) (Dec k _ _ _)=>bool_decide(k=strlit "ujn")|_=>false end.
Fixpoint outer_visit(p:prog 64) : option(prog 64) := match p with
|While _ b=>if outer_step b then Some p else outer_visit b
|Seq a b|If _ a b=>match outer_visit a with Some v=>Some v|None=>outer_visit b end
|Dec _ _ _ b|DecCall _ _ _ _ b=>outer_visit b|_=>None end.
Definition outer_loop:=match outer_visit(Yh guestFn_divmnu)with Some p=>p|_=>panLang.Skip end.
Definition Yb5f:=match outer_loop with While _(Seq _ d)=>d|_=>panLang.Skip end.
Example outer_shape : outer_loop=While(positive_guard(strlit "j")) (Seq(Ywp(strlit "j"))Yb5f).
Proof. reflexivity. Qed.


Definition YdJv n:=1+(YI(Ywp(strlit "j"))+declaration_work Yb5f n).
Lemma Ygwz {F} n : Ycjw=Some n ->
@Ycm F YI(Seq(Ywp(strlit "j"))Yb5f) (YdJv n).
Proof.
intros Price s r t k M E ok W.
refine(Ys3 s _ _(YI(Ywp(strlit "j")))_ _ _ r t k E ok W).
- intros out fin v;apply(Ye7 _ Ybd9(Ywp(strlit "j"))_ eq_refl s out fin v M).
- intros u Run;apply YVM.
pose proof(YP _ _ _ _ Run M)as U.
cbn[Yb5f outer_loop outer_visit outer_step Yh guestFn_divmnu body after_declarations];
intros a _ b _ c _ q _ rh _.
intros out fin v;apply(YiaL n Price(set_var(strlit "rhat")rh(set_var(strlit "qhat")q(set_var(strlit "ujn2")c(set_var(strlit "ujn1")b(set_var(strlit "ujn")a u)))))out fin v U).
Qed.
Definition Yc6N g p:=if outer_step p then option_map(fun n=>
(YI(While g p)+YdJv n)*YbSP)Ycjw
else division_loop_extra 2 g p.
Definition YgXy:=normal_quote_using Yc6N YaU0(Yh guestFn_divmnu).
Lemma YjW5 {F} extra :
Yc6N(positive_guard(strlit "j")) (Seq(Ywp(strlit "j"))Yb5f)=Some extra ->
@Ycm F YI outer_loop(YI outer_loop+extra).
Proof.
unfold Yc6N;change(outer_step(Seq(Ywp(strlit "j"))Yb5f))with true.
destruct Ycjw as[n|]eqn:Price;[intros[= <-]|discriminate].
rewrite outer_shape;apply YfH6;[reflexivity|apply Ygwz,Price].
Qed.
Lemma YkSs {F}:@loop_obligations Yc6N F(Yh guestFn_divmnu).
Proof.
cbv[Yh guestFn_divmnu body];cbn[loop_obligations];repeat split.
all:first[exact(@YjW5 F)|unfold Yc6N;apply YfRu;[division_obligations|division_iterations]].
Qed.
Theorem YkSr {F} n : YgXy=Some n ->
@Ycm F YI(Yh guestFn_divmnu)n.
Proof. apply YAk;[apply Ybd9|apply YkSs]. Qed.
Example revised_divider_checked :
YgXy=Some 32326824860103683439012061490490577518825.
Proof. vm_compute;reflexivity. Qed.



Import Qdn QqD QpK Qbp.
Definition YepC:Yoa:=FEMPTY |+ (strlit "divmnu",32326824860103683439012061490490577518825).
Lemma Yixs {F}:@Ydk F(YaZ YepC).
Proof.
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"],(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
refine(@YmI F _ _ _ _ _ _ _ D(YkSr _ revised_divider_checked)).
intros f args p sh n L Q;apply(YaPI _ _ _ _ _ L);unfold YaZ in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
Definition YdsJ:=map strlit["trap_with";"scratch_alloc";"memcpy";"stack_pop";"charge_gas";"stack_push";"pc_add";"u256_lt";"u256_to_digits";"digits_to_u256";
"digits_divmod";"u256_divmod";"u256_div";"op_div";"u256_mod";"op_mod";"u256_neg";"u256_abs";"u256_sdiv";"u256_smod";"op_sdiv";"op_smod"].
Definition YbX7:=List.fold_left YaS5 YdsJ YepC.
Lemma YepB {F}:@Ydk F(YaZ YbX7).
Proof.
unfold YbX7;generalize(@Yixs F);generalize YepC;induction YdsJ as[|f rest IH];intros m S;[exact S|apply IH,YbTq,S].
Qed.
End QbML.

Module Qb79.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Local Opaque evaluate.
Definition count_expr:exp 64:=Op Add[Op Sub[local_arg "m";local_arg "n"];panLang.Const(n2w 1)].
Definition YcT6:prog 64:=Assign Local(strlit "j")count_expr.
Definition Yc0I {F} (s:state 64 F) (m n:word 64):=
mapped s /\ Ya s(strlit "m")m /\ Ya s(strlit "n")n.
Definition YbIt {F} (p:prog 64)m n price:=forall s:state 64 F,Yc0I s m n -> Qdx.YbV s p price.

Lemma Yibk {F} (s t:state 64 F)m n :
Ya s(strlit "m")m -> Ya s(strlit "n")n ->
evaluate(YcT6,s)=(None,t) -> Ya t(strlit "j") ((m-n)+n2w 1)%w.
Proof.
intros M Nw E;destruct(YcU _ _ _ _ E)as(x & X & ->).
cbn[count_expr local_arg eval extra.OPT_MMAP]in X;rewrite M,Nw in X.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some x)in X;rewrite(proj1 WORD_ADD_0)in X;injection X as <-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma count_value(m n:word 64):w2n n<=w2n m -> w2n m+1<dimword 64 ->
w2n((m-n)+n2w 1)%w=w2n m-w2n n+1.
Proof.
intros A B;change(w2n m+1<18446744073709551616)in B;unfold word_add;rewrite w2n_n2w,word_sub_w2n by(apply WORD_LS;exact A).
change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;[reflexivity|change(w2n m-w2n n+1<18446744073709551616);lia].
Qed.
Definition YeOK m n :=YI outer_loop+
(YI outer_loop+YdJv 1752440687144141325498)*(m-n+1).
Lemma Yjdr {F} (s t:state 64 F)m n :
Yc0I s m n -> w2n n<=w2n m -> w2n m+1<dimword 64 -> evaluate(YcT6,s)=(None,t) ->
Qdx.YbV t outer_loop(YeOK(w2n m) (w2n n)).
Proof.
intros(Map & M & Nw)A B Init;pose proof(Yibk s t m n M Nw Init)as J.
intros r z k Run NT W;unfold YeOK;rewrite outer_shape in *.
rewrite <-(count_value m n A B),<-(YvB w2n _ _ _ J).
eapply(YnI YI _ _(fun st j=>mapped st /\ j=Yuf w2n st(strlit "j")) (YdJv 1752440687144141325498));
[|exact(conj(YP _ _ _ _ Init Map)eq_refl)|exact Run|exact NT|exact W].
intros st j v res u[S ->]G nz clk Step ok;split.
- intros h H;exact(Ygwz _ region_price_checked(dec_clock st)res u h S Step ok H).
- destruct(Ybv8 _ _ _ G nz)as(w & Slot & Pos).
rewrite(YvB _ _ _ _ Slot);destruct res as[res|];[destruct res|];try exact Pos.
all:pose proof(YcMD(strlit "j")Yb5f(dec_clock st)u w _ eq_refl Slot Step ltac:(auto))as After;
exists(Yuf w2n u(strlit "j"));split;
[rewrite(YvB _ _ _ _ After),word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]
|split;[exact(YP _ _ _ _ Step S)|reflexivity]].
Qed.

Definition YdXs:=normal_quote_using(division_loop_extra 2)YaU0.
Definition Yb1M(p:prog 64):=match p with Seq _(Seq(While _ b)_)=>outer_step b|_=>false end.
Definition Yct9:=match Yh guestFn_divmnu with
|Dec _ _ _(Dec _ _ _(Seq _ long))=>
let fix tail(p:prog 64):=if Yb1M p then match p with Seq _(Seq _ b)=>b|_=>panLang.Skip end
else match p with Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>tail b|_=>panLang.Skip end in tail long
|_=>panLang.Skip end.
Definition YgwF:=Seq YcT6(Seq outer_loop Yct9).
Definition start_price m n tail:=1+(YI YcT6+(1+(YeOK m n+tail))).
Lemma Yljv {F} m n tail : w2n n<=w2n m -> w2n m+1<dimword 64 ->
@Ycm F YI Yct9 tail -> @YbIt F YgwF m n(start_price(w2n m) (w2n n)tail).
Proof.
intros Le Cap Tail s Inp;destruct Inp as(M & A & B);apply Ys3.
- intros r t k;apply(Ye7 _ Ybd9 YcT6 _ eq_refl s r t k M).
- intros u E;apply Ys3.
+ exact(Yjdr s u m n(conj M(conj A B))Le Cap E).
+ intros z L r t k;apply(Tail z r t k(YP _ _ _ _ L(YP _ _ _ _ E M))).
Qed.
Definition YcRq k:=negb(bool_decide(k=strlit "m") || bool_decide(k=strlit "n")).
Lemma YgUH {F} (s t:state 64 F)k v m n : YcRq k=true -> Yc0I s m n -> mapped t ->
Yc0I(set_var k v(set_locals(locals s)t))m n.
Proof.
intros Good(Map & A & B)Mt;split;[exact Mt|].
unfold YcRq in Good;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[Km Kn].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;destruct(decide _)as[Same|Diff];try assumption;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in *;discriminate.
Qed.
Lemma Yk7T {F} p tail m n a b :
framed(strlit "m")p=true -> framed(strlit "n")p=true ->
@Ycm F YI p a -> @YbIt F tail m n b ->
@YbIt F(Seq p tail)m n(1+(a+b)).
Proof.
intros Mfr Nfr Paid Tail s(M & A & B);apply Ys3.
- intros r t k;exact(Paid s r t k M).
- intros u E;apply Tail;split;[exact(YP _ _ _ _ E M)|].
unfold Ya;rewrite(Ybl _ _ Mfr _ _ _ E Logic.I),(Ybl _ _ Nfr _ _ _ E Logic.I);auto.
Qed.
Lemma YilY {F} k sh e tail m n b :
YcRq k=true -> @YbIt F tail m n b ->
@YbIt F(Dec k sh e tail)m n(YI(Dec k sh e tail)+b).
Proof.
intros Fresh Tail s Inputs r t j E ok W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V z o h;apply Tail;exact(YgUH s s k v m n Fresh Inputs(proj1 Inputs)).
Qed.
Lemma YhJR {F} k sh f args tail m n a b :
YcRq k=true -> YaU0 f=Some a -> @YbIt F tail m n b ->
@YbIt F(DecCall k sh f args tail)m n(YI(DecCall k sh f args tail)+(a+b)).
Proof.
intros Fresh Price Tail s Inputs;apply(YemE _ _ _ _ _ a b s(fun _=>True));[exact(proj1 Inputs)| |].
- intros ps p rt ls L;split;[|auto];intros r t h;exact(Ybd9 _ _ _ _ _ L Price(set_locals ls(dec_clock s))r t h(proj1 Inputs)).
- intros u v Map _;apply Tail;exact(YgUH s u k v m n Fresh Inputs Map).
Qed.
Fixpoint packed_quote m n(p:prog 64):option N:=
if Yb1M p then option_map(start_price m n) (YdXs Yct9)else
match p with
|Seq a b=>Ylp 1(Yto(YdXs a) (packed_quote m n b))
|Dec _ _ _ b=>Ylp(YI p) (packed_quote m n b)
|DecCall _ _ f _ b=>Ylp(YI p) (Yto(YaU0 f) (packed_quote m n b))
|_=>None end.

Fixpoint spine_checks {F} (p:prog 64) : Prop :=
if Yb1M p then p=YgwF /\ @loop_obligations(division_loop_extra 2)F Yct9 else
match p with
|Seq a b=>framed(strlit "m")a=true /\ framed(strlit "n")a=true /\
@loop_obligations(division_loop_extra 2)F a /\ @spine_checks F b
|Dec k _ _ b|DecCall k _ _ _ b=>YcRq k=true /\ @spine_checks F b
|_=>False end.
Lemma Yj0P {F} m n p price : w2n n<=w2n m -> w2n m+1<dimword 64 ->
@spine_checks F p -> packed_quote(w2n m) (w2n n)p=Some price -> @YbIt F p m n price.
Proof.
intros Le Cap;revert price;induction p;intros price C Q;cbn[spine_checks]in C;cbn[packed_quote]in Q;
match type of C with context[if Yb1M ?cmd then _ else _]=>destruct(Yb1M cmd)eqn:Mark end;
try solve[destruct C as(Eq & Checks);rewrite Eq;
destruct(YdXs Yct9)as[b|]eqn:T;[injection Q as <-|discriminate];
apply Yljv;[exact Le|exact Cap|exact(YAk _ _ Ybd9 _ _ Checks T)]];try contradiction.
- destruct C as(Fresh & Chk);destruct(packed_quote _ _ p)as[b|]eqn:B;[injection Q as <-|discriminate].
apply YilY;[exact Fresh|apply IHp;[exact Chk|reflexivity]].
- destruct C as(M & Nw & Chk & Rest);destruct(YdXs p1)as[a|]eqn:A,(packed_quote _ _ p2)as[b|]eqn:B;try discriminate.
injection Q as <-;apply Yk7T;[exact M|exact Nw|exact(YAk _ _ Ybd9 _ _ Chk A)|apply IHp2;[exact Rest|reflexivity]].
- destruct C as(Fresh & Rest);match type of Q with context[YaU0 ?f]=>destruct(YaU0 f)as[a|]eqn:A end;destruct(packed_quote _ _ p)as[b|]eqn:B;try discriminate.
injection Q as <-;apply YhJR;[exact Fresh|exact A|apply IHp;[exact Rest|reflexivity]].
Qed.
Lemma Yj0Q {F}:@spine_checks F(Yh guestFn_divmnu).
Proof.
cbv[Yh guestFn_divmnu body];cbn[spine_checks Yb1M outer_step];repeat split;
first[reflexivity|division_obligations|unfold Yct9;cbn[Yh guestFn_divmnu body Yb1M outer_step];division_obligations].
Qed.

Definition YdDT:list N:=[0;1;2;3;4;5;6;7;8].
Lemma Ygiz n:n<=8 -> List.In n YdDT.
Proof. cbn[YdDT List.In];lia. Qed.
Definition Yc0G:=39660499759751141272831.
Definition YfCp:=forallb(fun m=>forallb(fun n=> if n<=?m then
match packed_quote m n(Yh guestFn_divmnu)with Some price=>price<=?Yc0G|_=>false end
else true)YdDT)YdDT.
Example packed_prices_checked:YfCp=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yj0M {F} (s:state 64 F)m n :
Yc0I s m n -> w2n n<=w2n m -> w2n m<=8 ->
Qdx.YbV s(Yh guestFn_divmnu)Yc0G.
Proof.
intros Inputs Le Cap;pose proof packed_prices_checked as Check;unfold YfCp in Check.
apply forallb_forall with(x:=w2n m)in Check;[|apply Ygiz;lia].
apply forallb_forall with(x:=w2n n)in Check;[|apply Ygiz;lia].
rewrite(proj2(N.leb_le _ _)Le)in Check.
destruct(packed_quote _ _ _)as[p|]eqn:Price;[apply N.leb_le in Check|discriminate].
intros r t k E NT W;pose proof(Yj0P m n _ p Le ltac:(change(w2n m+1<18446744073709551616);lia)Yj0Q Price s Inputs r t k E NT W);lia.
Qed.

Import QJ.
End Qb79.

Module QEG.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Import Qb79 QA7 QJ QFD QdG Qdn.
Local Opaque evaluate Yi.
Lemma Yfnp {F} (s:state 64 F)key sh f args tail a b :
(forall p ls rt,entry_call s f args p ls rt ->
let entry:=set_locals ls(dec_clock s)in
Qdx.YbV entry p a /\
forall value mid,evaluate(p,entry)=(Some(panSem.Return value),mid) ->
Qdx.YbV(set_var key value(set_locals(locals s)mid))tail b) ->
Qdx.YbV s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros Paid r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as <-;lia].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection W as <-;lia].
destruct(clock s=?0)eqn:C;[injection W as <-;lia|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args pc ls rt)by(exists vs;auto).
destruct(Paid pc ls rt Entry)as(Body & Tail).
set(st:=set_locals ls(dec_clock s))in *;destruct(evaluate(pc,st))as[out u]eqn:R.
assert(Ok:out<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI pc st)as(j & J);rewrite J in W.
pose proof(Body _ _ _ R Ok J)as BP;destruct out as[exit|];[destruct exit|];try solve[injection W as <-;lia].
destruct(_ && _)%bool;[|injection W as <-;lia].
match type of W with context[source_work _ tail ?entry]=>set(next:=entry)in * end.
destruct(YaQ YI tail next)as(h & H);rewrite H in W.
destruct(evaluate(tail,next))as[res z]eqn:T;injection E as <- _.
pose proof(Tail _ _ eq_refl _ _ _ T Nt H);injection W as <-;lia.
Qed.
Definition Ye4L k ptr len p a b:=YI(YbgD k ptr len p)+(a+b).
Lemma Yg2k {F} (s:state 64 F)key ptr len p(count:word 64)b :
mapped s -> eval s len=Some(ValWord count) -> w2n count<=8 ->
(forall(mid:state 64 F)w,mapped mid -> w2n w<=w2n count ->
Qdx.YbV(set_var(strlit key)(ValWord w)(set_locals(locals s)mid))p b) ->
Qdx.YbV s(YbgD key ptr len p) (Ye4L key ptr len p 183 b).
Proof.
intros M Read Cap Tail;apply Yfnp;intros pc ls rt Entry st.
destruct(Yiuh s _ _ _ _ _ _(proj1 M)Read Entry)as(-> & Slot).
split;[intros r t k E ok W;pose proof(Yiui st t count r k Slot E ok W);lia|].
intros v u E;destruct(Ydr7 st u count v Slot E)as(w & -> & B);apply Tail;[exact(YP _ st u _ E M)|exact B].
Qed.
Definition YbWt {F} (s:state 64 F) (mm n:word 64):=mapped s /\ Ya s(strlit "mm")mm /\ Ya s(strlit "n")n.
Lemma Ykgc {F} (s:state 64 F)mm n :
YbWt s mm n -> w2n n<=w2n mm -> w2n mm<=8 ->
Qdx.YbV s YVP(YI YVP+Yc0G).
Proof.
intros(Map & MM & Nw)Le Cap;apply YaGI;intros vs pc ls rt A L.
destruct(Yixl s n mm vs Nw MM A)as(q & r & u & v & ->).
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yajt,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ D L)as(-> & DM & DN).
exact(Yj0M(set_locals ls(dec_clock s))mm n(conj Map(conj DM DN))Le Cap).
Qed.

Definition wrapper_quote:=YdL(YaZ YbX7).
Definition YbEa:=match scan_suffix with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition YaKd:=match division_tail with Seq a _=>a|_=>panLang.Skip end.
Definition YbEb:=match division_tail with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Example Yald : scan_suffix=Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq YbEa(Seq shorter(Seq YaKd(Seq YbEb(Seq YVP YbGN))))).
Proof. reflexivity. Qed.
Lemma YcAd {F} p(s t:state 64 F)mm n : framed(strlit "mm")p=true -> framed(strlit "n")p=true ->
YbWt s mm n -> evaluate(p,s)=(None,t) -> YbWt t mm n.
Proof.
intros A B(Map & M & Nw)E;split;[exact(YP _ _ _ _ E Map)|].
unfold Ya;rewrite(Ybl _ _ A _ _ _ E Logic.I),(Ybl _ _ B _ _ _ E Logic.I);auto.
Qed.
Lemma YbST {F} (s:state 64 F)p k : wrapper_quote p=Some k -> mapped s -> Qdx.YbV s p k.
Proof. intros Q M r t h;exact(Ye7 _ YepB _ _ Q s r t h M). Qed.
Lemma Yc9C {F} (s t:state 64 F)mm n : YbWt s mm n ->
evaluate(shorter,s)=(None,t) -> t=s /\ w2n n<=w2n mm.
Proof.
intros(_ & M & Nw)E;rewrite evaluate_eqn in E;cbn[shorter evaluate_body below local_arg eval]in E;rewrite M,Nw in E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n mm) (w2n n)).
- change(evaluate(panLang.Call None(strlit "digits_to_u256") [local_arg "u"],s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[o|]z];[destruct o|];try discriminate;destruct(negb _)in E;discriminate.
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;auto.
Qed.
Definition Yfy1:=1+((YI YVP+Yc0G)+46).
Definition Yfoz:=1+(2+(1+(132+Yfy1))).
Definition Yg2f:=2+(1+(260+(1+(50+Yfoz)))).
Local Opaque Yc0G YbX7.
Lemma Yk2M {F} (s:state 64 F)mm n :
YbWt s mm n -> w2n mm<=8 -> Qdx.YbV s scan_suffix Yg2f.
Proof.
intros(Map & M & Nw)Cap;rewrite Yald;intros r t k E NT W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V rstate out cost;set(u:=set_var(strlit "i")v s).
assert(U:YbWt u mm n)by(split;[exact Map|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
refine(Ys3 u _ _ 260 _(YbST u YbEa 260 eq_refl Map)_ out rstate cost).
intros z Q;pose proof(YcAd YbEa u z mm n eq_refl eq_refl U Q)as Z.
apply(Ys3 z _ _ 50 Yfoz(YbST z shorter 50 eq_refl(proj1 Z))).
intros zz Fall;destruct(Yc9C z zz mm n Z Fall)as(-> & Le).
apply(Ys3 z _ _ 2 _(YbST z YaKd 2 eq_refl(proj1 Z))).
intros y Reset;pose proof(YcAd YaKd z y mm n eq_refl eq_refl Z Reset)as Y.
apply(Ys3 y _ _ 132 Yfy1(YbST y YbEb 132 eq_refl(proj1 Y))).
intros w Clear;pose proof(YcAd YbEb y w mm n eq_refl eq_refl Y Clear)as I.
apply(Ys3 w _ _ _ 46(Ykgc w mm n I Le Cap)).
intros fin Divide;exact(YbST fin YbGN 46 eq_refl(YP _ _ _ _ Divide(proj1 I))).
Qed.
Definition YePO:=Ye4L "n" "v" (panLang.Const(n2w 8))
(YbgD "mm" "u" (local_arg "m")scan_suffix)183
(Ye4L "mm" "u" (local_arg "m")scan_suffix 183 Yg2f).
Lemma Yk1T {F} (s:state 64 F)m : mapped s -> Ya s(strlit "m")m -> w2n m<=8 ->
Qdx.YbV s YbkC YePO.
Proof.
intros Map M Cap;apply(Yg2k s _ _ _ _(n2w 8));[exact Map|reflexivity|reflexivity|].
intros mid n Md Ncap;set(u:=set_var(strlit "n") (ValWord n) (set_locals(locals s)mid)).
assert(Read:eval u(local_arg "m")=Some(ValWord m))by
(unfold u,local_arg;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
apply(Yg2k u _ _ _ _ m);[exact Md|exact Read|exact Cap|].
intros z mm Mz Len;apply(Yk2M _ mm n);[|lia].
split;[exact Mz|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Definition Ybvz:prog 64:=panLang.Call(Some(None,None)) (strlit "u256_to_digits") [local_arg "v";local_arg "d"].


Definition Yfkq:=declaration_work scan_body(1+(75+YePO)).
Lemma Yj0T {F} (s:state 64 F)m : mapped s -> Ya s(strlit "m")m -> w2n m<=8 ->
Qdx.YbV s scan_body Yfkq.
Proof.
intros Map M Cap;apply YVM.
cbn[scan_body Yh guestFn_digits_divmod body after_declarations];intros q _ r _ v _.
set(u:=set_var(strlit "v")v(set_var(strlit "r")r(set_var(strlit "q")q s))).
apply(Ys3 u Ybvz YbkC 75 YePO(YbST u Ybvz 75 eq_refl Map)).
intros z Run;apply(Yk1T z m(YP _ _ _ _ Run(Map:mapped u)));[|exact Cap].
unfold Ya;rewrite(Ybl(strlit "m")Ybvz eq_refl _ _ _ Run Logic.I).
unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M.
Qed.

Import QqD Qbp.
Definition YeOH(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Fixpoint u256_quote(p:prog 64) :option N:=
match p with
|Seq a b=>Ylp 1(Yto(wrapper_quote a) (u256_quote b))
|Dec _ _ _ b=>Ylp(YI p) (u256_quote b)
|DecCall _ _ f _ b=>Ylp(YI p)
(if YeOH p then Yto(Some Yfkq) (wrapper_quote b)
else Yto(YaZ YbX7 f) (u256_quote b))
|_=>wrapper_quote p end.

Definition Yj0J : FLOOKUP Yi(strlit "digits_divmod")=
Some(YbPp,(scan_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Yju7 {F} key sh p b:wrapper_quote p=Some b ->
@Ycm F YI(DecCall key sh(strlit "digits_divmod")YbLA p)
(YI(DecCall key sh(strlit "digits_divmod")YbLA p)+(Yfkq+b)).
Proof.
intros Tail s r t k M;refine(Yfnp s _ _ _ _ _ _ _ _ r t k);intros pc ls rt(args & A & L & _)st.
destruct(Yj0R s args A)as(u & d & ->);rewrite(proj1 M)in L.
destruct(Yk1G _ _ _ _ _ _ _ _ Yj0J L)as(-> & Len).
split;[exact(Yj0T st(n2w 8)M Len ltac:(reflexivity))|].
intros v z E;apply YbST;[exact Tail|exact(YP _ st z _ E M)].
Qed.
Fixpoint literal_sites(p:prog 64):Prop:=match p with
|Seq _ b|Dec _ _ _ b=>literal_sites b
|DecCall _ _ f args b=>if YeOH p then f=strlit "digits_divmod" /\ args=YbLA else literal_sites b
|_=>True end.
Lemma YlEU {F} p n : literal_sites p -> u256_quote p=Some n -> @Ycm F YI p n.
Proof.
revert n;induction p;intros price Check Q;cbn[u256_quote]in Q;
try solve[apply Ye7 with(callee:=YaZ YbX7);[exact YepB|exact Q]].
- destruct(u256_quote p)as[n|]eqn:N;[injection Q as <-|discriminate].
intros st r t k M E NT W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V u o h;exact(IHp n Check eq_refl(set_var m v st)o u h M).
- destruct(wrapper_quote p1)as[a|]eqn:A,(u256_quote p2)as[b|]eqn:B;try discriminate.
injection Q as <-;intros st r t k M;refine(Ys3 st _ _ _ _(YbST st p1 a A M)_ r t k).
intros u Run o fin h;exact(IHp2 b Check eq_refl u o fin h(YP _ _ _ _ Run M)).
- cbn[literal_sites]in Check;destruct(YeOH _)eqn:Is in Check,Q.
+ destruct Check as(-> & ->);destruct(wrapper_quote p)as[b|]eqn:B;[injection Q as <-|discriminate].
apply Yju7,B.
+ destruct(YaZ YbX7 m0)as[a|]eqn:A,(u256_quote p)as[b|]eqn:B;try discriminate Q.
injection Q as <-;intros st r t k M;refine(YemE _ _ _ _ _ a b st(fun _=>True)M _ _ r t k).
* intros ps pc rt ls D;split;[|auto];intros o u h;exact(YepB _ _ _ _ _ D A(set_locals ls(dec_clock st))o u h M).
* intros u v Map _ o fin h;exact(IHp b Check eq_refl(set_var m v(set_locals(locals st)u))o fin h Map).
Qed.
Definition YlES:=u256_quote(Yh guestFn_u256_divmod).
Example u256_sites_checked:literal_sites(Yh guestFn_u256_divmod).
Proof. repeat split;reflexivity. Qed.
Definition YeOP:Yoa:=FEMPTY |+ (strlit "u256_divmod",39660499759751141276386).
Example u256_price_checked:YlES=Some 39660499759751141276386.
Proof. vm_compute;reflexivity. Qed.
Definition Ygyq:=List.fold_left YaS5 YdsJ YeOP.
Lemma YlVl {F}:@Ydk F(YaZ Ygyq).
Proof.
assert(D:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
assert(Seed:@Ydk F(YaZ YeOP)).
{ refine(@YmI F _ _ _ _ _ _ _ D(YlEU _ _ u256_sites_checked u256_price_checked)).
intros f ps p sh n L Q;apply(YaPI _ _ _ _ _ L);unfold YaZ in Q;rewrite FLOOKUP_EMPTY in Q;exact Q. }
unfold Ygyq;generalize Seed;generalize YeOP;induction YdsJ as[|f rest IH];intros table Env;[exact Env|apply IH,YbTq,Env].
Qed.
End QEG.

Module QB3.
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
Import SourceSemantics.
Import QgZ QeN QY Qid QaX Qak Qa7 QcZ QU QN QT QwK Qat Qrd Qbp Qdn QEG QbML QaH Qay QQ QrR QaC.
Open Scope N_scope.
Local Opaque evaluate Yi.



Definition YeRZ:=Comb[One;One;One;One].
Lemma YEh:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,YeRZ)).
Proof. vm_compute;reflexivity. Qed.

Definition Yiuv(p:prog 64):=match Ya4k p with Some(exist _(w,_)_)=>Some w|None=>None end.


Fixpoint stack_debit(p:prog 64) :option(word 64):=match p with
| DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then stack_debit q else None
| Seq _ _=>Yiuv p | _=>None end.














Definition YjrR(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64) :=
match YcZn leaf with Some(exist _ f _)=>
match FLOOKUP tab f with Some([],(p,One))=>stack_debit p|_=>None end |_=>None end.




Local Opaque YfR dispatcher YjrR.
End QB3.

Module Qq7.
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
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import QQK.
Import Qbjh QY9.
Import QFm QSU QbF QHG.
Import alignment.

Import Parameters SourceSemantics.
Import QZ Qap Qcc Qel.
Import Qbq.
Lemma YadK parent prev rest floor:
Yi9 parent prev rest ->floor<=w2n prev ->
YUg((parent,prev)::rest) (fun a=>floor<=w2n a).
Proof.
intros((Lo & Hi & Al) & Below & Tail)Low;change(w2n parent+280<=2965299200)in Hi.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros f[<-|In].
- split;cbn[fst snd];intros i I.
+ assert(i<=192)by(cbn[YaHy List.In]in I;intuition lia);rewrite Yq by lia;lia.
+ assert(i<=40)by(cbn[YasX List.In]in I;intuition lia);rewrite Yq by lia;lia.
- refine(YbeT _ _ _ _ Tail f In);intros a[_ H];lia.
Qed.
End Qq7.

Module QdS.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QZ.
Import QhY.
Import QWu QaJ Qap QiG QbF.
Import Qs9 QaF Qag Qat.

Import Qq7 Qc7.
Definition Ylg(lo size:N) (a:word 64):=w2n a<lo \/ lo+size<=w2n a.
Lemma Yh74(ws:list(word_lab 64))addr dom m m':
w2n addr+8*N.of_nat(List.length ws)<dimword 64 ->mem_stores addr ws dom m=Some m' ->
forall a,Ylg(w2n addr)(8*N.of_nat(List.length ws))a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m Room E a Out;cbn[mem_stores]in E;[injection E as <-;reflexivity|].
cbn[List.length]in Room,Out;rewrite Nat2N.inj_succ in Room,Out.
unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate E].
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8)by(change(w2n(addr+n2w 8)%w=w2n addr+8);apply Yq;lia).
rewrite(IH _ _ ltac:(rewrite Next;lia)E a);[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[unfold Ylg in Out;lia|reflexivity]|unfold Ylg in *;rewrite Next;lia].
Qed.
Lemma YKr {F} a e(s t:state 64 F)r dst size:
eval s a=Some(ValWord dst) ->w2n dst+size<dimword 64 ->
(forall v,eval s e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->
evaluate(Store a e,s)=(r,t) ->globals t=globals s /\
(forall x,Ylg(w2n dst)size x ->memory t x=memory s x).
Proof.
intros A Room Width E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;destruct(eval s e)as[v|]eqn:V in E;[|injection E as _ <-;auto].
cbn[ValWord]in E;destruct(mem_stores _ _ _ _)as[mem|]eqn:Write in E;injection E as _ <-;[|auto].
split;[reflexivity|intros x Out];apply(Yh74(flatten v)dst(memaddrs s) (memory s)mem ltac:(pose proof(Width v V);lia)Write);unfold Ylg in *;pose proof(Width v V);lia.
Qed.
Definition YaPO ev rec tail(base:word 64)count:=
w2n base+32*count<dimword 64 /\YUg((ev,rec)::tail) (Ylg(w2n base)(32*count)).
Lemma Ylpe {F} (s t:state 64 F)ev rec tail(base dst:word 64)count i a e r:
YaK s ev rec tail ->YaPO ev rec tail base count ->
i<count ->w2n dst=w2n base+32*i ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Store a e,s)=(r,t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)=Ygp s((ev,rec)::tail).
Proof.
intros(Ev & Cur & Ch) (Room & Cells)Range Addr A Width E.
destruct(YKr a e s t r dst 32 A ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)E)as(G & Write).
assert(Safe:forall x,Ylg(w2n base)(32*count)x ->memory t x=memory s x)by(intros x H;apply Write;unfold Ylg in *;lia).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|exact(Y4E _ _ _ _ Cells Safe)].
exact(YaEM _ _ _ _ _ _ Ch(fun f I=>proj2(Cells f I))Safe).
Qed.
End QdS.

Module QaI6.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Definition YaT5:list N:=[0;16;120;128].
Lemma YcLO i:List.In i YaT5 ->i<280 /\~List.In i YaHy.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];split;cbn[YaHy List.In];intuition lia. Qed.
Definition YbvY:=grant(strlit "pc_add")Yb3O.
Lemma YeRm {F} ev rec tail cap:Yi9 ev rec tail ->@Yef8 F ev rec tail cap YbvY.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold YbvY,grant in A;destruct(decide _)as[<-|Other].
- assert(Fn:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Q:cap_check Yb3O[]YaT5(Yh guestFn_pc_add)=true)by(vm_compute;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>exact(YcKJ ev rec tail cap Yb3O YaT5 Place YcLO(YeJN _ _ _ _ Place)_[]Q st t r M(fun k In=>False_rect _ In) (YcKK _ _ _ _ s st eq_refl Ch)Run)end.
- exact(YeJN _ _ _ _ Place _ _ _ _ _ _ _ _ A L M Ch Run).
Qed.
Lemma YdSQ {F} (s t:state 64 F)ev rec tail ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Run;destruct(Yj s ev 16)as[sp]eqn:Cell.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Yca _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(YDF s t ev sp ret(proj1 Ch) (YeC s ev 16 sp(proj1 Ch)D Cell)Run)as(G & _ & Writes).
exact(Yd3B s t ev rec tail 16 Ch Place ltac:(lia)ltac:(cbn[YaHy List.In];intuition lia)G Writes).
Qed.
Definition Yc2y p:=match Ya4k p with
|Some(exist _(w,q)_)=>if cap_check YbvY[]YaT5 q then Some w else None|None=>None end.
Fixpoint paid_body(p:prog 64):option(word 64):=match p with
|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then paid_body q else None
|Seq _ _=>Yc2y p|_=>None end.
Theorem Yj2u {F} p w:paid_body p=Some w ->forall(s t:state 64 F)ev rec tail ret,
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->YaK t ev rec tail /\
Ygp t((ev,rec)::tail)+w2n w<=Ygp s((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Run;try discriminate Q.
- change(Yc2y(Seq p1 p2)=Some w)in Q;unfold Yc2y in Q.
destruct(Ya4k(Seq p1 p2))as[[[amount q]Shape]|]eqn:S in Q;[|discriminate Q].
destruct(cap_check YbvY[]YaT5 q)eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;destruct(Ya5V _ _ _ _ _ q start fin ret(proj1 M) (Yagr w)Run)as(val & paid & Pay & Rest).
lazymatch type of Pay with evaluate(_,?st)=_=>destruct(YrG start st _ _ _ eq_refl Ch)as(Ce & Before);
destruct(YboS st paid ev rec tail w val M Ce Place eq_refl Pay)as(Cp & Debit)end.
set(cap:=Ygp paid((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(YcKJ ev rec tail cap YbvY YaT5 Place YcLO(YeRm _ _ _ _ Place)_[]Check st fin _(YP _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (YcKK _ _ _ _ paid st eq_refl(conj Cp(N.le_refl cap)))Rest)as(Cf & End)end.
unfold cap in End;split;[exact Cf|lia].
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then paid_body p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & z & u & _ & L & Pop & End & ->).
rewrite(proj1 M)in L;rewrite(lookup_body _ _ _ _ _ _ _ _ YEh L)in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(YrG start st _ _ _ eq_refl Ch)as(Cs & Initial);
destruct(YdSQ st z ev rec tail _ M Cs Place Pop)as(Cz & After)end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(YrG z st _ _ _ eq_refl Cz)as(Ce & Enter);
destruct(IHp Q st u ev rec tail _(YP _ _ _ _ Pop M)Ce Place End)as(Cu & Paid)end.
lazymatch goal with |-YaK ?last _ _ _ /\ _=>destruct(YrG u last _ _ _ eq_refl Cu)as(Cf & Final);split;[exact Cf|lia]end.
Qed.
End QaI6.

Module QGC.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Definition push_address:exp 64:=Op Add[Ya7(strlit "ev")8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition YbMM:prog 64:=match Yh guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition YgIG:prog 64:=match YbMM with Seq _ p=>p|_=>panLang.Skip end.
Example push_tail_shape:YbMM=Seq(Store push_address(Var Local(strlit "v")))YgIG.
Proof. reflexivity. Qed.
Lemma YeUA {F} (s:state 64 F)base sp:
eval s(Ya7(strlit "ev")8)=Some(ValWord base) ->Ya s(strlit "sp")sp ->
eval s push_address=Some(ValWord(base+n2w(32*w2n sp))%w).
Proof.
intros B Sp.
assert(P:eval s(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(sp*n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sp;reflexivity).
pose proof(QiG.Yapq s _ _ _ _ B P)as Sum.
rewrite <-(n2w_w2n sp)in Sum at 1;rewrite word_mul_n2w,N.mul_comm in Sum;exact Sum.
Qed.
Theorem Yguk {F} (s t:state 64 F)ev rec tail base count sp r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YaPO ev rec tail base count ->
Ya s(strlit "sp")sp ->w2n sp<count ->Yj s ev 8=panSem.Word base ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(YbMM,s)=(r,t) ->YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Region Sp Less Base Width E.
assert(D:memaddrs s(ev+n2w 8)%w)by(apply(Yca _ _ _ M(proj1 Place));vm_compute;congruence).
assert(A:=YeUA s base sp(YeC _ ev 8 base(proj1 Ch)D Base)Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;pose proof(proj1 Region);lia).
rewrite push_tail_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store push_address(Var Local(strlit "v")),s))as[o u]eqn:Put.
destruct(Ylpe s u ev rec tail base _ count(w2n sp)push_address(Var Local(strlit "v"))o Ch Region Less Addr A Width Put)as(Cu & W).
destruct o;[injection E as _ <-;split;[exact Cu|lia]|].
set(cap:=Ygp s((ev,rec)::tail)).
assert(Q:cap_check Yb3O[]YaT5 YgIG=true)by(vm_compute;reflexivity).
exact(YcKJ ev rec tail cap Yb3O YaT5 Place YcLO(YeJN _ _ _ _ Place)
_[]Q u t r(YP _ _ _ _ Put M) (fun k In=>False_rect _ In) (conj Cu(N.eq_le_incl _ _ W))E).
Qed.
End QGC.

Module Qa1G.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Definition YdxL:prog 64:=QfZ.copy_call(Var Local(strlit "ns")) (Ya7(strlit "ev")8)
(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]).
Definition YdxN:prog 64:=Seq YdxL(Seq(Store(Yfl(strlit "ev")8)(Var Local(strlit "ns")))
(Store(Yfl(strlit "ev")232)(Var Local(strlit "ncap")))).


Lemma YjAa ev rec tail base count:Yi9 ev rec tail ->w2n base+32*count<=w2n rec ->
YaPO ev rec tail base count.
Proof.
intros Place Low;split;[pose proof(w2n_lt rec);lia|].
refine(YbeT _ _ _ _(YadK _ _ _ _ Place(N.le_refl(w2n rec))));intros a A;right;lia.
Qed.
Lemma YcDN {F} (s:state 64 F)k w:Ya s k w ->
eval s(Panop Mul[Var Local k;panLang.Const(n2w 32)])=Some(ValWord(n2w(32*w2n w))).
Proof.
intros W;cbn[eval extra.OPT_MMAP];rewrite W;change(Some(ValWord(w*n2w 32)%w)=Some(ValWord(n2w(32*w2n w)))).
rewrite <-(n2w_w2n w)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem Yiae {F} (s t:state 64 F)ev rec tail ns sp capacity:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->Ya s(strlit "ns")ns ->
Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n ns+32*w2n capacity<=w2n rec ->
evaluate(YdxN,s)=(None,t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)=Ygp s((ev,rec)::tail) /\
Yj t ev 8=panSem.Word ns /\Yj t ev 232=panSem.Word capacity /\locals t=locals s /\globals t=globals s.
Proof.
intros M Ch Place Ns Sp Cap Bigger Limit Low Run.
destruct(Ya3 _ _ _ _ Run)as(u & Copy & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & Base & Size).
pose proof(proj1(Yag3 _ _ _ Place))as Room.
destruct(QfZ.copy_call_range s u(Var Local(strlit "ns")) (Ya7(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YcDN _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt rec);lia)Copy)as(Loc & Around).
pose proof(globals_check_sound _ YzT YdxL eq_refl s u _(proj1 M)Copy)as G.
pose proof(YadK ev rec tail(w2n rec)Place(N.le_refl _))as Cells.
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a A;apply Around;right;lia).
destruct Ch as(Ev & Cur & C).
assert(Cu:YaK u ev rec tail).
{ split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact(YaEM _ _ _ _ _ _ C(fun f I=>proj2(Cells f I))Keep)]]. }
pose proof(Y4E s u _ _ Cells Keep)as W.
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbE _ _ _ _ _ _(Ydy u _ ev 8(proj1 Cu)) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_ & New & O1).
destruct(Ybi _ _ _ _ Base)as(Lv & Gv).
destruct(Yd3B u v ev rec tail 8 Cu Place ltac:(lia)ltac:(cbn[YaHy List.In];intuition lia)Gv O1)as(Cv & W1).
assert(CapV:Ya v(strlit "ncap")capacity)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 232(proj1 Cv)) (CapV:eval v(Var Local(strlit "ncap"))=Some(ValWord capacity))Size)as(_ & NewCap & O2).
destruct(Ybi _ _ _ _ Size)as(Lt & Gt).
destruct(Yd3B v t ev rec tail 232 Cv Place ltac:(lia)ltac:(cbn[YaHy List.In];intuition lia)Gt O2)as(Ct & W2).
split;[exact Ct|split;[lia|split;[unfold Yj;rewrite O2;[exact New|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|split;[exact NewCap|split;congruence]]]].
Qed.
End Qa1G.

Module QOh.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Definition Ybfi:prog 64:=DecCall(strlit "ns")One(strlit "scratch_alloc")
[Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]]YdxN.
Lemma YaFG {F} key sh f es body(s t:state 64 F):
evaluate(DecCall key sh f es body,s)=(None,t) ->
exists vs b ls rt val u z,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\
evaluate(body,set_var key val(set_locals(locals s)u))=(None,z) /\ t=YcP s z key.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[o|]u]eqn:B;[destruct o|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(body,_))as[r z]eqn:Run;injection E as -> <-.
exists vs,b,ls,rt,v,u,z;auto.
Qed.
Lemma YbjV(lc:fmap mlstring(panSem.v 64))k v:
res_var(lc |+ (k,v)) (k,FLOOKUP lc k)=lc.
Proof. apply fmap_eq_flookup;intro x;rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence. Qed.
Import Qkw.
Definition YdxR {F} (s t:state 64 F)ev rec tail capacity:=
YaK t ev rec tail /\Ygp t((ev,rec)::tail)=Ygp s((ev,rec)::tail) /\
Yj t ev 232=panSem.Word capacity /\locals t=locals s /\
exists ns,Yj t ev 8=panSem.Word ns /\YaPO ev rec tail ns(w2n capacity) /\w2n ns+32*w2n capacity<=w2n rec /\child_arena t rec.
Theorem YhAX {F} (s t:state 64 F)ev rec tail sp capacity fp top:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(Ybfi,s)=(None,t) ->YdxR s t ev rec tail capacity.
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below Bigger Limit E.
destruct(YaFG _ _ _ _ _ s t E)as(vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(YcDN _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(Yya bytes entry u val(proj1 M)eq_refl B)as(p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=Ypx bytes top)in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
assert(Low:w2n ns+32*w2n capacity<=w2n rec)by lia.
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YP _ _ _ _ B M).
destruct Ch as(Ev & Cur & C).
assert(Chx:YaK x ev rec tail).
{ split;[change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev|split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G,FLOOKUP_UPDATE;exact Cur|]].
apply(YaEM s x ev rec _(fun _=>True)C);[intros f I i In;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a)Mem)]. }
assert(W:Ygp x((ev,rec)::tail)=Ygp s((ev,rec)::tail)).
{ apply(Y4E _ _ _(fun _=>True));[intros f In;split;intros i J;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a)Mem)]. }
assert(K:Ya x(strlit "sp")sp /\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(Yiae x z ev rec tail ns sp capacity Map Chx Place eq_refl(proj1 K) (proj2 K)Bigger Limit Low Install)
as(Cz & Wz & Base & Capacity & Loc & Gz).
lazymatch goal with |-YdxR _ ?final _ _ _ _=>destruct(YrG z final _ _ _ eq_refl Cz)as(Cf & Wf)end.
split;[exact Cf|split;[lia|split;[exact Capacity|split]]].
- unfold YcP;cbn[set_locals locals];rewrite Loc;apply YbjV.
- exists ns;split;[exact Base|split;[exact(YjAa _ _ _ _ _ Place Low)|split;[exact Low|]]].
exists fp,ns;change(globals(YcP s z(strlit "ns")))with(globals z);rewrite Gz;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption || lia.
Qed.
End QOh.

Module QHe.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Lemma YahE {F} k e b(s t:state 64 F)w r:
eval s e=Some(ValWord w) ->evaluate(Dec k One e b,s)=(r,t) ->
exists u,evaluate(b,set_var k(ValWord w)s)=(r,u) /\Yx t=Yx u.
Proof.
intros V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E.
assert(S:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite S in E.
destruct(evaluate(b,_))as[o u]eqn:B;injection E as -> <-;exists u;auto.
Qed.
Theorem Yli3 {F} (s t:state 64 F)ev rec tail base capacity sp r:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YaPO ev rec tail base(w2n capacity) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Room Limit Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M(proj1 Place));destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp r(YeC s ev 16 sp(proj1 Ch) (D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u capacity r(YeC x ev 232 capacity(proj1 Ch) (D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp /\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S & C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true)by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite S in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(sp=n2w 1024))eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity)in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
destruct(YrG s y ev rec tail eq_refl Ch)as(Cy & W).
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(Yguk y v ev rec tail base(w2n capacity)sp r M Cy Place Bank S Room Base Wid Body)as(Cv & Bound).
destruct(YrG v t ev rec tail(eq_trans Last End)Cv)as(Ct & Eq);split;[exact Ct|lia].
Qed.
End QHe.

Module QN4.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Definition Ybpa:prog 64:=If(Cmp Lower(panLang.Const(n2w 1024))(Var Local(strlit "ncap")))
(Assign Local(strlit "ncap")(panLang.Const(n2w 1024)))panLang.Skip.
Definition Yari:prog 64:=Dec(strlit "ncap")One(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq Ybpa Ybfi).
Definition Yyn(w:word 64):=N.min 1024(2*w2n w).
Lemma YehW {F} (s t:state 64 F)size:Ya s(strlit "ncap")(n2w size) ->size<dimword 64 ->
evaluate(Ybpa,s)=(None,t) ->
t=(if 1024<?size then set_var(strlit "ncap")(ValWord(n2w 1024))s else s).
Proof.
intros K Bound E;rewrite evaluate_eqn in E;cbn[Ybpa evaluate_body eval]in E;rewrite K in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 1024:word 64))with 1024 in E;rewrite w2n_n2w,N.mod_small in E by exact Bound.
destruct(1024<?size)eqn:C in *.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as <-;reflexivity|discriminate E].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;injection E as <-;reflexivity.
Qed.
Lemma YiWV {F} (s t:state 64 F)ev rec tail sp cap fp top:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(Yari,s)=(None,t) ->YdxR s t ev rec tail(n2w(Yyn cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo O Below At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[Yari evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq Ybpa Ybfi,x)with(o,u)=>(o,YcP s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq Ybpa Ybfi,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya3 _ _ _ _ B)as(y & Clamp & Alloc).
pose proof(YehW x y size eq_refl Fit Clamp)as Y.
set(n:=Yyn cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yyn;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yx y=Yx s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yyn;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq & My & Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
destruct(YrG s y _ _ _ Eq Ch)as(Cy & W).
assert(Keys:Ya y(strlit "sp")sp /\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
destruct(YhAX y u ev rec tail sp(n2w n)fp top My Cy Place(proj1 Keys) (proj2 Keys)
ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)O Below ltac:(rewrite Ncap;unfold n,Yyn;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)
as(Cu & Wu & New & Lu & Base).
lazymatch goal with |-YdxR _ ?final _ _ _ _=>destruct(YrG u final _ _ _ eq_refl Cu)as(Cf & Wf)end.
split;[exact Cf|split;[lia|split;[exact New|split;[|exact Base]]]].
unfold YcP;cbn[set_locals locals];rewrite Lu,Loc;apply YbjV.
Qed.
End QN4.

Module QUN.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Definition push_address:exp 64:=Op Add[Ya7(strlit "ev")8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Import QGC.
Theorem YcwO {F} (s t:state 64 F)ev base sp cap ret:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->Ya s(strlit "sp")sp ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<w2n cap ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(YbMM,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\Yj t ev 8=panSem.Word base /\Yj t ev 232=panSem.Word cap /\Yj t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Frame Ev B C Sp Gap Space Width R.
assert(Valid:memaddrs s(ev+n2w 8)%w)by(apply(Yca _ _ _ M Frame);vm_compute;congruence).
assert(D:=YeUA s base sp(YeC _ ev 8 base Ev Valid B)Sp).
pose proof(w2n_lt ev)as EV.
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;lia).
rewrite push_tail_shape in R;destruct(YcM _ _ _ _ _ _ R)as(u & Put & Rest).
destruct(YKr push_address(Var Local(strlit "v"))s u None _ 32 D ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)Put)as[Gu Keep].
destruct(Ybi _ _ _ _ Put)as[Lu _].
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Su:Ya u(strlit "sp")sp)by(unfold Ya;rewrite Lu;exact Sp).
destruct(YcM _ _ _ _ _ _ Rest)as(z & Write & End).
assert(Plus:eval u(Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)])=Some(ValWord(sp+n2w 1)%w))by(apply Ybc;exact Su).
destruct(YbE u z _ _ _ _(Ydy u _ ev 16 Eu)Plus Write)as(_ & Cell & Other).
destruct(Ybi _ _ _ _ Write)as(_ & Gz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
assert(Room:w2n ev+280<=dimword 64)by(destruct Frame as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[exact(eq_trans Gz Gu)|split;[|split;[|exact Cell]]].
all:unfold Yj;change(memory(empty_locals z))with(memory z);rewrite Other;[rewrite Keep|];try assumption;
try solve[intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];
right;rewrite Addr;rewrite Yq by lia;lia.
Qed.
End QUN.

Module Qpu.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Definition YayF:prog 64:=match Yh guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq test _))=>test|_=>panLang.Skip end.
Definition Ybng:prog 64:=match Yh guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Lemma YbZ4 {F} (s t:state 64 F)sp cap r:
Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->
w2n sp=w2n cap ->w2n cap<1024 ->evaluate(YayF,s)=(r,t) ->
evaluate(Yari,s)=(r,t).
Proof.
intros S C At Small E;rewrite evaluate_eqn in E;cbn[YayF Yh guestFn_stack_push body evaluate_body eval]in E;rewrite S,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,At,N.ltb_irrefl in E;cbn[negb]in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
change(w2n(n2w 1024:word 64))with 1024 in E;apply N.ltb_lt in Small;rewrite Small in E;cbn[negb]in E.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.
Lemma Ycgt {F} (s t:state 64 F)sp r:
Ya s(strlit "sp")sp ->w2n sp<1024 ->evaluate(Ybng,s)=(r,t) ->evaluate(YbMM,s)=(r,t).
Proof.
intros S Small E;rewrite evaluate_eqn in E;cbn[Ybng Yh guestFn_stack_push body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite S in E;cbn[ValWord word_cmp]in E.
destruct(bool_decide(sp=n2w 1024))eqn:Eq in E.
{ apply bool_decide_spec in Eq;subst sp;change(1024<1024)in Small;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.
Import QUN Qkw.
Theorem YiXI {F} (s t:state 64 F)ev rec tail sp cap fp top ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail) /\
exists base,YaPO ev rec tail base(Yyn cap) /\w2n base+32*Yyn cap<=w2n ev /\child_arena t rec /\
Yj t ev 8=panSem.Word base /\Yj t ev 16=panSem.Word(sp+n2w 1)%w /\Yj t ev 232=panSem.Word(n2w(Yyn cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M(proj1 Place));destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp _(YeC s ev 16 sp(proj1 Ch) (D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u cap _(YeC x ev 232 cap(proj1 Ch) (D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp /\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YayF Ybng,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YayF,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbZ4 y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yih Yari eq_refl y v _ R). }
rename Body into After.
destruct(YrG s y _ _ _ eq_refl Ch)as(Cy & W).
destruct(YiWV y mid ev rec tail sp cap fp top M Cy Place(proj1 K) (proj2 K)Hi Lo Ordered Below At Range(YbZ4 y mid sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test))as(Cm & WM & New & Loc & ns & Base & Bank & BelowRec & Arena).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(Ycgt mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Sz:w2n(n2w(Yyn cap):word 64)=Yyn cap).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yyn;change(dimword 64)with 18446744073709551616;lia]. }
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(Yguk mid v ev rec tail ns _ sp _(YP _ _ _ _ Test(M:mapped y))Cm Place Bank Sm ltac:(rewrite Sz;unfold Yyn;lia)Base Wid Tail)as(Cv & Bound).
assert(Gap:w2n ns+32*w2n(n2w(Yyn cap):word 64)<=w2n ev)by(destruct Place as(_ & RR & _);lia).
destruct(YcwO mid v ev ns sp(n2w(Yyn cap))ret(YP _ _ _ _ Test(M:mapped y))
(proj1 Place) (proj1 Cm)Base New Sm Gap ltac:(rewrite Sz;unfold Yyn;lia)Wid Tail)as(Gv & Bv & Capv & Height).
pose proof(eq_trans Last End)as Mt;injection Mt as Mem Gl.
destruct(YrG v t _ _ _(eq_trans Last End)Cv)as(Ct & Eq);split;[exact Ct|split;[lia|]].
exists ns;rewrite Sz in Bank,Gap;split;[exact Bank|split;[exact Gap|split;[unfold child_arena in *;rewrite Gl,Gv;exact Arena|]]].
unfold Yj in *;rewrite Mem;auto.
Qed.
Theorem YiXH {F} (s t:state 64 F)ev rec tail sp cap fp top ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
destruct(YiXI s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E)as(Ct & Bound & _);auto.
Qed.
End Qpu.

Module QjE.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QHe.
Theorem Yaap {F} (s t:state 64 F)ev sp capacity r:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->
1024<=w2n capacity ->w2n capacity<=w2n sp ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->
(r=Some(Exception(strlit "EvmErr")(ValWord(n2w 3))) \/r=Some Error) /\Yx t=Yx s.
Proof.
intros M Frame Ev Sp Cap Limit Full E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp r(YeC s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u capacity r(YeC x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp /\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S & C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=false)by(apply N.ltb_ge;exact Full);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
change(w2n(n2w 1024:word 64))with 1024 in Body.
assert(K:(w2n capacity<?1024)=false)by(apply N.ltb_ge;exact Limit);rewrite K in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Raise _ _))in Body;cbn[evaluate_body eval]in Body.
destruct(FLOOKUP _ _)in Body;[destruct(_ && _)%bool in Body|];injection Body as <- <-;split;[auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)].
Qed.
End QjE.

Module QbcV.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import Qpu QjE.
Theorem YkQ9 {F} (s t:state 64 F)ev rec tail base sp cap fp top ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
YaPO ev rec tail base(w2n cap) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width E.
destruct(N.lt_ge_cases(w2n sp) (w2n cap))as[Room|Full].
- exact(Yli3 s t ev rec tail base cap sp _ M Ch Place Bank Base Sp Cap Room(proj2 Range)Width E).
- destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Limit].
+ exact(YiXH s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below ltac:(lia)ltac:(lia)Width E).
+ destruct(Yaap s t ev sp cap _ M(proj1 Place) (proj1 Ch)Sp Cap Limit Full E)as([H|H] & _);discriminate H.
Qed.
End QbcV.

Module QaI7.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QX9 Qkp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Avoid.
Variable tag:mlstring.
Variable calls:funname->bool.
Fixpoint avoids_exception(p:prog 64):bool:=
match p with
|Seq x y|If _ x y=>avoids_exception x && avoids_exception y
|Dec _ _ _ q=>avoids_exception q
|DecCall _ _ f _ q=>calls f && avoids_exception q
|Call(Some(None,None))f _=>calls f
|Raise label _=>bool_decide(label<>tag)
|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Definition YVT {F} p:=forall(s t:state 64 F)err,code s=Yi ->
evaluate(p,s)<>(Some(Exception tag err),t).
Hypothesis contracts:forall {F} f(vs:list(panSem.v 64))b ls rt,calls f=true ->
lookup_code Yi f vs=Some(b,(ls,rt)) ->@YVT F b.
Lemma YRC {F} p:avoids_exception p=true ->@YVT F p.
Proof.
induction p;cbn[avoids_exception];intros Q st t err C E;
try solve[exact(YbKD(_,st)Q tag err t E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:R;injection E as -> _;eapply(IHp Q);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:R.
+ injection E as -> <-;exact(IHp1 A _ _ _ C R).
+ exact(IHp2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)E).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 B _ _ _ C E)].
- destruct o as[[[[k name]|] [h|]]|];try discriminate Q.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
+ destruct(negb _);discriminate E.
+ injection E as -> -> <-;eapply(contracts _ _ _ _ _ Q L);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as[A B];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
+ destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> _;eapply(IHp B);[|exact T];exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
+ injection E as -> -> <-;eapply(contracts _ _ _ _ _ A L);[|exact R];exact C.
- case_evals E;repeat match type of E with context[match ?v with Some _ => _ | None => _ end]=>destruct v;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
- apply bool_decide_spec in Q;destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(_ && _)%bool;[injection E as Eq _ _;contradiction|discriminate E].
- case_evals E;unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Avoid.
End QaI7.

Module QbV0.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QX9 Qkp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaI7 QN4 QhP.
Lemma Yffw {F}:@YVT(strlit "EvmErr")F(Yh guestFn_trap_with).
Proof.
apply(YRC _(fun _=>false));[intros F0 f vs b ls rt H L;discriminate H|vm_compute;reflexivity].
Qed.
Lemma Yk3I {F}:@YVT(strlit "EvmErr")F(Yh guestFn_scratch_alloc).
Proof.
apply(YRC _(fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L;rewrite YLJ in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply Yffw|discriminate L].
- vm_compute;reflexivity.
Qed.
Theorem YiX8 {F}:@YVT(strlit "EvmErr")F Yari.
Proof.
apply(YRC _(fun f=>(bool_decide(f=strlit "scratch_alloc") || bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+ rewrite YyY in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply Yk3I|discriminate L].
+ rewrite(proj2 scan_code_lookup)in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t err _;exact(Ygoh s t _ err).
- vm_compute;reflexivity.
Qed.
End QbV0.

Module Qgb.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import Qpu QbV0 QX9 QjE.
Lemma Ye2M {F} (s:state 64 F)sp cap:
Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->w2n sp<w2n cap ->
evaluate(YayF,s)=(None,s).
Proof.
intros S C Room;rewrite evaluate_eqn;cbn[YayF Yh guestFn_stack_push body evaluate_body eval];rewrite S,C;cbn[ValWord word_cmp];rewrite word_lo_w2n;apply N.ltb_lt in Room;rewrite Room;cbn[negb].
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Theorem YNP {F} (s t:state 64 F)ev sp cap err:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->w2n cap<=1024 ->
evaluate(Yh guestFn_stack_push,s)=(Some(Exception(strlit "EvmErr")err),t) ->
w2n sp=1024 /\ err=ValWord(n2w 3) /\ Yx t=Yx s.
Proof.
intros M Frame Ev Sp Cap Height Limit E.
destruct(N.eq_dec(w2n sp)1024)as[Full|Below].
{ destruct(Yaap s t ev sp cap _ M Frame Ev Sp Cap ltac:(lia)ltac:(lia)E)as([H|H] & Mem);[injection H as ->;auto|discriminate H]. }
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp _(YeC s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u cap _(YeC x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp /\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YayF Ybng,y)=(Some(Exception(strlit "EvmErr")err),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YayF,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|At].
- rewrite(Ye2M y sp cap(proj1 K) (proj2 K)Room)in Test;discriminate Test.
- exfalso;exact(YiX8 y v err(proj1 M) (YbZ4 y v sp cap _(proj1 K) (proj2 K)ltac:(lia)ltac:(lia)Test)). }
assert(Sm:Ya mid(strlit "sp")sp).
{ unfold Ya;rewrite(Ybl(strlit "sp")YayF eq_refl y mid None Test I);apply K. }
exfalso;exact(YbKD(YbMM,mid)eq_refl _ err v(Ycgt mid v sp _ Sm ltac:(lia)Body)).
Qed.
End Qgb.

Module Qcpy.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QaHi Qayg Qbq QwK QaFd QrR QgZ QcZ.
Import QaI6 QWu Qag Qcv Qeq.
Lemma YfVe {F} k sh f es q b ls rt(s t:state 64 F)vs tag err:
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->
evaluate(DecCall k sh f es q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\Yx t=Yx u) \/
(exists v u z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_var k v(set_locals(locals s)u))=(Some(Exception tag err),z) /\Yx t=Yx z).
Proof.
intros A L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:Run;[destruct res|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[r z]eqn:Body;injection E as -> <-.
right;exists v,u,z;auto.
- injection E as -> -> <-;left;exists u;auto.
Qed.
Lemma YerD {F} f w b ls rt q(s t:state 64 F)tag err:
lookup_code(code s)f[ValWord w]=Some(b,(ls,rt)) ->
evaluate(Yafq f w q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\Yx t=Yx u) \/
(exists v u,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_locals(locals s)u)=(Some(Exception tag err),t)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[Yafq evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP eval option.OPTION_BIND]in E.
rewrite L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try discriminate E.
- destruct(negb _)in E;[discriminate E|right;exists v,u;auto].
- injection E as -> -> <-;left;exists u;auto.
Qed.
End Qcpy.

Module QiY.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QaHi Qayg Qbq QwK QaFd QrR QgZ QcZ.
Import QaI6 QWu Qag Qcv Qeq.
Lemma YNo {F} (s t:state 64 F)tag err:
code s=Yi ->evaluate(Yh guestFn_stack_pop,s)=(Some(Exception tag err),t) ->Yx t=Yx s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[Yh guestFn_stack_pop body evaluate_body]in E.
destruct(eval s _)as[v|]in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st)in E;destruct(evaluate(p,entry))as[o u]eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry))as[[res|]v1]eqn:Guard in Run;
[injection Run as -> <-;exact(Yf6 _ YgZ guard eq_refl entry v1 _ C Guard)|]end.
exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>destruct(evaluate(Store a e,st))as[[res|]v2]eqn:Put in Run;
[injection Run as -> <-;exact(YcCQ a e st _ _ _ Put)|]end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[destruct(_<=?_)in Run|];discriminate Run.
Qed.
Lemma YgD8 {F} (s t:state 64 F)ev rec tail ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->YgO t ev rec=YgO s ev rec.
Proof.
intros M Ch Place Run;destruct(Yj s ev 16)as[sp]eqn:R.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Yca _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(YDF s t ev sp ret(proj1 Ch) (YeC _ ev 16 sp(proj1 Ch)D R)Run)as(_ & _ & Keep).
destruct(Yag3 _ _ _ Place)as(Room & Head & _).
unfold YgO,Ybh,Yj.
rewrite(Keep(rec+n2w 32)%w(YSA ev _ 16(Head 32 ltac:(cbv[YasX List.In];tauto))Room ltac:(lia))).
rewrite(Keep(ev+n2w 104)%w);[reflexivity|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
Qed.
End QiY.

Module Qa2I.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 Qcpy QiY.
Definition YbGx {F} (s t:state 64 F)ev rec tail:=
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+YgO s ev rec<=Ygp s((ev,rec)::tail)+YgO t ev rec.
Lemma YbeE {F} (s t:state 64 F)ev rec tail:Yx t=Yx s ->YaK s ev rec tail ->YbGx s t ev rec tail.
Proof.
intros Eq Ch;destruct(YrG _ _ _ _ _ Eq Ch)as(Ct & W).
pose proof(f_equal fst Eq)as Mem;change(memory t=memory s)in Mem.
assert(Bit:YgO t ev rec=YgO s ev rec)by(unfold YgO,Ybh,Yj;rewrite Mem;reflexivity).
split;[exact Ct|lia].
Qed.
Lemma Yj4U {F} p w:paid_body p=Some w ->0<w2n w ->forall(s t:state 64 F)ev rec tail tag err,
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->
evaluate(p,s)=(Some(Exception tag err),t) ->YbGx s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail tag err M Ch Place Run;try discriminate Q.
- change(Yc2y(Seq p1 p2)=Some w)in Q;unfold Yc2y in Q.
destruct(Ya4k(Seq p1 p2))as[[[amount q]Shape]|]eqn:S in Q;[|discriminate Q].
destruct(cap_check YbvY[]YaT5 q)eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;assert(L:=Yagr w);rewrite <-(proj1 M)in L.
destruct(YerD _ _ _ _ _ _ start fin tag err L Run)as[(u & Failed & End)|(v & u & Pay & Rest)].
+ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(Yafp st u tag err(proj1 M)Failed)as Same end.
exact(YbeE start fin ev rec tail(eq_trans End Same)Ch).
+ lazymatch type of Pay with evaluate(_,?st)=_=>destruct(YrG start st _ _ _ eq_refl Ch)as(Cs & W);
destruct(YboS st u ev rec tail w v M Cs Place eq_refl Pay)as(Cu & Debit)end.
set(cap:=Ygp u((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(YcKJ ev rec tail cap YbvY YaT5 Place YcLO(YeRm _ _ _ _ Place)_[]Check st fin _(YP _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (YcKK _ _ _ _ u st eq_refl(conj Cu(N.le_refl cap)))Rest)as(Cf & End)end.
unfold cap in End;assert(B:YgO start ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia).
split;[exact Cf|lia].
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then paid_body p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(Yh guestFn_stack_pop,(FEMPTY,YeRZ))).
{ unfold lookup_code;rewrite(proj1 M),YEh;match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(YfVe _ _ _[]_ _ _ _ start fin[]tag err eq_refl L Run)as[(u & Bad & End)|(v & u & z & Pop & Body & End)].
+ lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(YNo st u tag err(proj1 M)Bad)as Same end.
exact(YbeE start fin ev rec tail(eq_trans End Same)Ch).
+ lazymatch type of Pop with evaluate(_,?st)=_=>destruct(YrG start st _ _ _ eq_refl Ch)as(Cs & W);
destruct(YdSQ st u ev rec tail v M Cs Place Pop)as(Cu & EqW);
pose proof(YgD8 st u ev rec tail v M Cs Place Pop)as Bit;
change(YgO st ev rec)with(YgO start ev rec)in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YrG u st _ _ _ eq_refl Cu)as(Ce & Enter);
destruct(IHp Q Pos st z ev rec tail tag err(YP _ _ _ _ Pop M)Ce Place Body)as(Cz & Paid);
change(YgO st ev rec)with(YgO u ev rec)in Paid end.
destruct(YbeE z fin ev rec tail End Cz)as(Cf & Final).
split;[exact Cf|lia].
Qed.
End Qa2I.

Module QbIN.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QRS QaF QY.
Import Qid QbD QdQ.
Import QbF.
Section KeptOffset.
Variable i:N.
Definition release_slot(e a:word 64):= w2n e+280<=dimword 64 /\ i<280 /\ a=(e+n2w i)%w.
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros(Room & Small & ->);rewrite Yq by lia;lia. Qed.
Definition tail_keeps_marks {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280 /\w2n off<>i) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
@tail_keeps_marks F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Store & Tail).
destruct(Yuk _ _ _ _ Store)as(v & V).
destruct(Ycah _ _ _ _ K Empty Field V)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ _ off Ptr)V Store)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Store)as(L & G).
rewrite(Next u t fp e a ret(YP _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybd;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;destruct Sep as(Room & Small & ->);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;subst off;destruct Off as[_ Diff];apply Diff;rewrite w2n_n2w;apply N.mod_small;lia.
Qed.

Lemma returned_mark_field_tail {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v :
k<>strlit "e" ->@YaBc F f args ->@tail_keeps_marks F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->release_slot e a ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty(slot_above _ _ Sep)V L B)as(Au & Eu & Mem & w & ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in *.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YP _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma bind_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YaBc F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YaBc F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(YlT c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition YbhN:=i=8 \/ i=16 \/ i=232 \/ i=128.
Theorem YiQx {F}:YbhN ->@tail_keeps_marks F[strlit "msg"]after_bitmap.
Proof.
unfold YbhN;intro Protected.
apply(bind_mark_field_tail _(strlit "logs")_ _ _ ltac:(discriminate) (@YeFS F)).
do 3(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "del")_ _ _ ltac:(discriminate) (@Yfdk F)).
do 3(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YbEA F _)).
apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto|].
apply(assign_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YbEA F _)).
do 4(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YLD in Run;subst;reflexivity.
Qed.
End KeptOffset.
End QbIN.

Module QcfH.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import QbbD.
Import QbMF QbIN.
Theorem Yf6u {F} (s t:state 64 F)e msg sm fm ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "mem_mark")fm ->Yj s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->
evaluate(YcQ4,s)=(Some(panSem.Return ret),t) ->
exists u last,Yj u e 208=panSem.Word sm /\Yj u e 224=panSem.Word fm /\
(forall i,YbhN i ->Yj u e i=Yj s e i) /\(mapped s ->mapped u) /\Ya u(strlit "e")e /\Ya u(strlit "msg")msg /\Ycow s u /\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
t=YcP s last(strlit "mem") /\evaluate(YY0,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Stack Bounds E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
apply YdI1 in Call;[|exact C];destruct Call as(p & q & -> & Prev & M & Gl & sp & High & Order).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "mem_mark")fm /\ Ya entry(strlit "mem")p)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0 & Sr0 & Mk & Mp).
destruct(YcM _ _ _ _ _ _ Body)as(v & Put & T1).
destruct(Ybi _ _ _ _ Put)as[Lv Gv].
destruct(YbE entry v _(local_arg "mem_mark")_ fm(Ybc _ _ _(n2w 224)De0)Mk Put)as(_ & W224 & Ov).
assert(Dev:Ya v(strlit "e")e /\ Ya v(strlit "mem")p)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev & Pv).
destruct(YaVY 24(local_arg "mem")_ _ _ e p ret Dev Pv T1)as(w & Lw & Gw & Ow & T2).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;rewrite Lw;exact Dev).
destruct(YaVY 40(panLang.Const(n2w 1024))_ _ _ e(n2w 1024)ret Dew eq_refl T2)as(y & Ly & Gy & Oy & T3).
assert(Keys:Ya y(strlit "e")e /\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
change(evaluate(Ycjg,y)=(Some(panSem.Return ret),last))in T3;rewrite YdgJ in T3.
destruct(YdGD Ya4N YY0 y last e msg ret DeY SrY T3)as(u & Lu & Gu & Mu & Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia).
assert(C208:Yj y e 208=panSem.Word sm).
{ unfold Yj in *;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 208)%w=panSem.Word sm);rewrite M;exact Stack. }
assert(C224:Yj y e 224=panSem.Word fm).
{ unfold Yj;rewrite Oy,Ow by(apply DistinctSlots;lia);exact W224. }
assert(K:forall j,j=208 \/j=224 \/YbhN j ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;unfold YbhN in J;rewrite Mu;apply YcMb;intros d i In.
cbn[Ya4N List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as <- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros[Code Dom];rewrite Finish in Ct,Dt;change(code last=code s)in Ct;change(memaddrs last=memaddrs s)in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail)as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Ld;split;congruence. }
assert(Change:Ycow s u)by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a).
{ intros a Outside;assert(Diff:forall n,n<=224 ->a<>(e+n2w n)%w)by(intros n Lim Eq;subst a;rewrite Off in Outside by lia;lia).
rewrite Mu,YcMb.
- rewrite Oy,Ow,Ov by(apply Diff;lia);exact(f_equal(fun m=>m a)M).
- intros d i In;cbn[Ya4N List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as <- <-;apply Diff;lia. }
exists u,last;repeat first[assumption|split];try solve[unfold Ya;rewrite Lu;assumption].
- unfold Yj;rewrite K by auto;exact C208.
- unfold Yj;rewrite K by auto;exact C224.
- intros i In;unfold Yj;rewrite K by auto;unfold YbhN in In;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m(e+n2w i)%w)M).
Qed.
End QcfH.

Module QcBI.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRS.
Definition Yb9e {F} p:=forall(s t:state 64 F)fp ceiling ret,
mapped s ->scratch_below s fp ceiling ->evaluate(p,s)=(Some(panSem.Return ret),t) ->scratch_below t fp ceiling.
Lemma Yd0g {F} a v p:@Yb9e F p ->@Yb9e F(Seq(Store a v)p).
Proof.
intros Safe s t fp ceiling ret M A Run;destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Tail).
destruct(Ybi _ _ _ _ Put)as[_ G];apply(Safe u t fp ceiling ret(YP _ _ _ _ Put M));[unfold scratch_below;rewrite G;exact A|exact Tail].
Qed.
Lemma Yec5 {F} key shape f args p:@Ych2 F f args ->@Yb9e F p ->
@Yb9e F(DecCall key shape f args p).
Proof.
intros Call Safe s t fp ceiling ret M A Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct(Call s u vs pc ls sh fp ceiling ceiling v M A(N.le_refl _)V L B)as[Au _].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(Safe st last fp ceiling ret(YP _ _ _ _ B M)Au Tail)end.
Qed.
Lemma Yib8 {F} k args tail : @Yb9e F tail ->
@Yb9e F(Seq(Call(Some(Some(Local,k),None)) (strlit "htab_count")args)tail).
Proof.
intros Safe s t fp e ret M A Run.
set(p:=Call(Some(Some(Local,k),None)) (strlit "htab_count")args:prog 64)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[ex|]u]eqn:Call.
{ injection Run as -> ->;exfalso;exact(YlT p eq_refl _ _ _ Call). }
assert(Eq:Yx u=Yx s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[vs|]in Call;try discriminate Call;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L in Call;try discriminate Call.
destruct(clock s=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct(evaluate(b,_))as[[res|]z]eqn:Body in Call;[destruct res|];try discriminate Call.
destruct(negb _)in Call;try discriminate Call;destruct(is_valid_value _ _ _ _)in Call;try discriminate Call;injection Call as <-.
rewrite(proj1 M)in L;exact(Ya7O _ _(@YgZ F)_ YdoG _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yi)Body). }
pose proof(f_equal snd Eq)as G;change(globals u=globals s)in G.
assert(Au:scratch_below u fp e)by(unfold scratch_below;rewrite G;exact A).
exact(Safe u t fp e ret(YP _ _ _ _ Call M)Au Run).
Qed.
Theorem Yfvh {F}:@Yb9e F after_bitmap.
Proof.
apply(Yec5 _ _ _ _ _(@YehI F));do 3 apply Yd0g.
apply(Yec5 _ _ _ _ _(@Ydm3 F));do 3 apply Yd0g.
apply(Yec5 _ _ _ _ _(@YcMr F _));apply Yd0g;apply Yib8;do 4 apply Yd0g.
intros s t fp ceiling ret M A R;apply YLD in R;subst;exact A.
Qed.
End QcBI.

Module Qajz.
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
Import QT QN QU QQ Qb7W QbRn Qbtd Qbhr QcE Qag6 Qdr Qat QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yk2r {F}(s t:state 64 F)len pc r:mapped s ->Ya s(strlit "pc")pc ->Ya s(strlit "n")len ->
evaluate(Yaaz,s)=(r,t) ->(r=None \/ exists v,r=Some(panSem.Return v)) ->
r=None /\w2n len<=w2n pc+33*Yadi s.
Proof.
remember(Yadi s)as rank eqn:R;revert s pc R.
induction rank as[k IH]using(well_founded_induction N.lt_wf_0);intros s pc R M P N Run Flow.
change(evaluate(While YaOV YPl,s)=(r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s YaOV)as[[[flag]| | ]|]eqn:G;try solve[injection Run as <- <-;destruct Flow as[H|[v H]];discriminate H].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ apply bool_decide_spec in Z;subst flag;injection Run as <- <-;split;[reflexivity|].
cbn[YaOV eval]in G;rewrite P,N in G;change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0);[injection Run as <- <-;destruct Flow as[H|[v H]];discriminate H|].
destruct(evaluate(YPl,dec_clock s))as[[exit|]u]eqn:E.
{ pose proof(Yih YPl eq_refl _ _ _ E)as F0.
destruct exit;try contradiction;injection Run as <- <-;destruct Flow as[H|[returned H]];discriminate H. }
pose proof(YeCr(dec_clock s)u M E)as Drop.
change(Yadi u<Yadi s)in Drop.
destruct(YdBJ(dec_clock s)u pc P E)as(d & Width & Next).
pose proof(Yor(strlit "n")YPl 0 eq_refl(dec_clock s)len N)as Same;rewrite E,(proj1 WORD_ADD_0)in Same.
destruct(IH(Yadi u)ltac:(lia)u(pc+d)%w eq_refl(YP _ _ _ _ E M)Next Same Run Flow)as(Done & Bound).
split;[exact Done|];unfold word_add in Bound;rewrite w2n_n2w in Bound.
pose proof(N.mod_le(w2n pc+w2n d)(dimword 64)ltac:(discriminate));lia.
Qed.
Theorem Yc6t {F}(s t:state 64 F)len ret:mapped s ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros M N Run;rewrite Ydn0 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv & u & last & _ & _ & Alloc & Body & ->).
pose proof(YP _ _ _ _ Alloc M)as Mu.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Ne:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Yp5 _ _ _ entry last _ Body)as(args & b & lc & rt & value & z & _ & _ & Clear & Scan).
pose proof(YP _ _ _ _ Clear(Mu:mapped(set_locals lc(dec_clock entry))))as Mz.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init & end_ & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in Loop end.
assert(P:Ya start(strlit "pc")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Len:Ya start(strlit "n")len)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
change(evaluate(Seq Yaaz YcI0,start)=(Some(panSem.Return ret),end_))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(Yaaz,start))as[r mid]eqn:E.
assert(Flow:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Loop as -> _;right;eauto|auto]. }
destruct(Yk2r start mid len(n2w 0)r Mz P Len E Flow)as(_ & Bound).
assert(K:Yadi start<=heapEnd)by(unfold Yadi;destruct(eval start Ybtl)as[[[w]| | ]|];lia).
change(w2n(n2w 0:word 64))with 0 in Bound;change heapEnd with 33806089704 in K;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import QbD QJ.
Lemma Yaqc {F}(s t:state 64 F)xs b ls sh v:mapped s ->
QJ.entry_call s(strlit "compute_jumpdests")xs b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists len,b=Yh guestFn_compute_jumpdests /\ Ya(set_locals ls(dec_clock s))(strlit "n")len /\ w2n len+63<dimword 64.
Proof.
intros M(vs & _ & Look & _)Run;unfold lookup_code in Look;rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
rewrite Fn in Look;destruct(_ && _)%bool eqn:Ok;[|discriminate Look].
apply andb_true_iff in Ok as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|k a ks vs' A Tail];subst;inversion Tail as[|k' n ks' rest Sh End_];subst;inversion End_;subst.
destruct(Ye4 n(eq_sym Sh))as[len ->];injection Look as <- <- <-.
assert(N:Ya(set_locals(FUPDATE_LIST FEMPTY[(strlit "code",a);(strlit "n",ValWord len)]) (dec_clock s))(strlit "n")len)by reflexivity.
exists len;split;[reflexivity|split;[exact N|eapply Yc6t;[|exact N|exact Run];exact M]].
Qed.
End Qajz.

Module QbV1.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import Qag6 Qbtd Qbhr.
Definition after_bitmap:=match YY0 with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Import Qcpt QbF QRS.
Import QbIN QcBI.
Import Qajz.
Theorem YgV2 {F} (s t:state 64 F)e msg fp sp ret :
mapped s ->Ybd s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->
scratch_below t fp sp /\ forall i,YbhN i ->Yj t e i=Yj s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybc s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(Yc6t entry z len rv Map eq_refl Call)as Fit.
destruct(Y2X entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e /\ Ya next(strlit "msg")msg /\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(YbE next u _(local_arg "jd")_ bm(Ybc next _ _(n2w 80)En)Jd Put)as(_ & New & Other).
destruct(Ybi _ _ _ _ Put)as(Lu & Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
assert(Em:Ybd u).
{ destruct Empty as[v V];exists v;rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;exact V. }
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(K:word_locals[strlit "msg"]u)by(intros k[<-|[]];exists msg;unfold Ya;rewrite Lu;exact Mn).
assert(MapU:mapped u)by(exact(YP _ _ _ _ Put(YP _ _ _ _ Call Map:mapped next))).
split.
{ assert(Ceiling:scratch_below u fp sp).
{ exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
exact(Yfvh u last fp sp ret MapU Ceiling End). }
intros i I;assert(Small:i<280 /\ i<>80)by(unfold YbhN in I;lia).
assert(Slot:QbIN.release_slot i e(e+n2w i)%w)by(repeat split;try lia).
unfold Yj;change(memory last(e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(YiQx i I u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QbV1.

Module Qb1B.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbMF Qb1v QbF.
Import Qb72.
Import QaDg QaES QcfH QbV1 QbIN.
Lemma fresh_frame_zero_words {F} (s z:state 64 F)base pc ls sh value:
code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->YalQ z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,YX1 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(YbBu 280 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room E).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem Yjdq {F} (s t:state 64 F)e msg sm fm ret:
mapped s ->Ybd s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->
evaluate(YaHk,s)=(Some(panSem.Return ret),t) ->
exists base,w2n base+1024<=w2n e /\child_arena t base /\Yj t e 8=panSem.Word base /\Yj t e 16=panSem.Word(n2w 0) /\Yj t e 232=panSem.Word(n2w 32) /\Yj t e 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map)as C.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct(Y2T s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz & Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as <-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YyY in L2.
destruct(_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(Yya(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set(stack:=Ypx(n2w 1024)hi)in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\
Ya entry(strlit "mem_mark")fm /\ Ya entry(strlit "stack_mark")sm /\ Ya entry(strlit "stk")stack)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(YcM _ _ _ _ _ _ Stores)as(x & Put & T1).
destruct(Ybi _ _ _ _ Put)as[Lx Gx].
destruct(YbE entry x _(local_arg "stack_mark")_ sm(Ybc _ _ _(n2w 208)De0)Sm0 Put)as(_ & W208 & Ox).
assert(Kx:Ya x(strlit "e")e /\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YcM _ _ _ _ _ _ T1)as(y & Put8 & T2).
destruct(Ybi _ _ _ _ Put8)as(Ly & Gy).
destruct(YbE x y _(local_arg "stk")_ stack(Ybc _ _ _(n2w 8)Ex)Sx Put8)as(_ & W8 & Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YcM _ _ _ _ _ _ T2)as(w & Put232 & Tail).
destruct(Ybi _ _ _ _ Put232)as(Lw & Gw).
destruct(YbE y w _(panLang.Const(n2w 32))_(n2w 32) (Ybc _ _ _(n2w 232)Ey)eq_refl Put232)as(_ & W232 & Ow).
assert(Keys:Ya w(strlit "e")e /\ Ya w(strlit "msg")msg /\ Ya w(strlit "mem_mark")fm)
by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew & Sw & Fw).
assert(Cell:Yj w e 208=panSem.Word sm).
{ unfold Yj;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Mw:mapped w)by(exact(Ybg6 _ _ _ _ Tail(YP _ _ _ _ E Map))).
destruct(Yf6u _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as(u & last & R208 & R224 & Keep & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as(f & p & Fp & Sp & Ord & Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as <-;injection Low as <-;specialize(Cap Ord);change(w2n stack+1024<=w2n p)in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as(oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:Ybd u).
{ destruct Empty as[v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;exact V0. }
destruct Au as(lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W16:Yj w e 16=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:Yj w e 128=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(YgV2 _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End)as[FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(Yj last e 8=panSem.Word stack /\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0)).
rewrite !K,!Keep by(unfold YbhN;auto).
repeat split;[unfold Yj;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
End Qb1B.

Module QbqG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qb7S QazW.
Import QaHf QaOu QaMC QaQh Qcpj QaVN.
Lemma YgHb a b ds last :
List.length a=8%nat -> List.length b=8%nat -> YuF a*YuF b<YAi*YgS ->
YaT6 a b=(ds,last) -> List.length ds=7%nat /\ last<base32 /\ YuF ds+base32^7*last<2*YgS /\
equivalent(YAi*YaTJ(YuF ds+base32^7*last)) (YuF a*YuF b).
Proof.
intros A B Product;unfold YaT6;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;intro U.
destruct(YeH1 a b 8 0[]0 m c eq_refl ltac:(lia)L)as(ms & -> & Len & Small & T).
destruct(YfgY a b ms 7 8 c ds last ltac:(lia)U)as[Out High].
assert(Eq:YuF a*YuF b+YuF ms*YgS=YAi*(YuF ds+base32^7*last)).
{ apply YevF;try assumption.
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YfeF;[exact T|exact High]. }
pose proof(Yeoz _ Small)as M;rewrite Len in M;change(YuF ms<YAi)in M.
assert(P:2*YgS<YAi)by(vm_compute;reflexivity).
assert(Ubound:YuF ds+base32^7*last<2*YgS).
{ assert(YuF ms*YgS<YAi*YgS)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
nia. }
split;[exact Out|split;[|split;[exact Ubound|]]].
-
change YAi with(base32^7*base32)in P;assert(0<base32^7)by(vm_compute;reflexivity);nia.
- pose proof(f_equal(fun n=>n mod YgS)Eq)as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
set(raw:=YuF ds+base32^7*last)in *;unfold equivalent,YaTJ;destruct(N.ltb_spec raw YgS);[symmetry;exact Cong|].
replace(YAi*raw)with(YAi*(raw-YgS)+YAi*YgS)in Cong by nia;rewrite N.Div0.mod_add in Cong;symmetry;exact Cong.
Qed.
Theorem Yhv6 {F} (s t:state 64 F)a b v :
code s=Yi -> Ybq7 s a b 0 -> List.length a=8%nat -> List.length b=8%nat ->
YuF a*YuF b<YAi*YgS ->
evaluate(accumulator,s)=(Some(panSem.Return v),t) -> number v(YaCw a b).
Proof.
intros C Entry A B Product E;pose proof(Ygmq 8 s 0 a b[]0 ltac:(lia)eq_refl Entry ltac:(intros i I;lia))as Low.
unfold YaCw;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct Low as(u & Eu & Fu & Rl).
pose proof(Yhme 7 u 8 a b m[]c ltac:(lia)eq_refl Eu Fu ltac:(intros i I;lia))as High.
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U;destruct High as(z & (_ & _ & _ & Carry & _) & Out & Rh).
assert(Code:code z=Yi)by(rewrite(YdT4 _ u z Rh),(YdT4 _ s u Rl);exact C).
assert(Calc:YaT6 a b=(ds,last))by(unfold YaT6;rewrite L;exact U).
destruct(YgHb a b ds last A B Product Calc)as(Len & Small & _).
destruct(Ygyt z ds last Len Small Out Carry)as(raw & V & Num).
rewrite Yf45 in E;change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7)in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact(Ygw0 z t raw _ v Code V Num E).
Qed.
Theorem YiPv {F} (s t:state 64 F)a b c d e f g h v :
let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in code s=Yi ->
YhX s(strlit "a")xs -> YhX s(strlit "b")ys ->
limbs_value xs*limbs_value ys<YAi*YgS ->
evaluate(Yh guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->
number v(bn_mul(limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B Product E;rewrite YfCB in E.
set(st:=setup_state xs ys YaRK s).
assert(Hx:split_digits 8(limbs_value xs)=Yagq xs).
{ rewrite <-Yb2B;exact(YdYu _(YcWb xs)). }
assert(Hy:split_digits 8(limbs_value ys)=Yagq ys).
{ rewrite <-Yb2B;exact(YdYu _(YcWb ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine(Yg52 YaRK accumulator s a b c d e f g h
(fun ret=>number ret(YaCw(Yagq xs) (Yagq ys)))YfCA A B _ _ _ E).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply(Yhv6 st u(Yagq xs) (Yagq ys));[unfold st;rewrite Yg5I;exact Code|apply Yg5L|reflexivity|reflexivity|rewrite !Yb2B;exact Product|exact Run].
Qed.

Lemma Yh6q a b ds last:YaT6 a b=(ds,last) ->YaCw a b=YaTJ(YuF ds+base32^7*last).
Proof.
unfold YaT6,YaCw;destruct(lower_columns a b 0 8[]0)as[m c];destruct(upper_columns a b m 8 7 c);intros[= <- <-];reflexivity.
Qed.
Local Opaque YaT6 YaCw.
Lemma Yiuc a b:List.length a=8%nat ->List.length b=8%nat ->YuF a*YuF b<YAi*YgS ->
YaCw a b<YgS /\equivalent(YAi*YaCw a b)(YuF a*YuF b).
Proof.
intros A B Product;destruct(YaT6 a b)as[ds last]eqn:E.
destruct(YgHb _ _ _ _ A B Product E)as(_ & _ & Bound & Cong).
rewrite(Yh6q _ _ _ _ E);split;[|exact Cong].
set(raw:=YuF ds+base32^7*last)in *;unfold YaTJ;destruct(N.ltb_spec raw YgS);lia.
Qed.
Theorem YhM3 a b:a<YAi ->b<YAi ->a*b<YAi*YgS ->
bn_mul a b<YgS /\equivalent(YAi*bn_mul a b)(a*b).
Proof.
intros A B Product;unfold bn_mul;pose proof(Yiuc _ _(YdYt 8 a)(YdYt 8 b))as W.
rewrite(split_value 8 a A),(split_value 8 b B)in W;exact(W Product).
Qed.
Lemma YgpQ a b:a<YAi ->b<YAi ->(a<YgS \/ b<YgS) ->
a*b<YAi*YgS.
Proof. intros A B[R|R];[rewrite N.mul_comm|];apply N.mul_lt_mono;assumption. Qed.
Local Opaque bn_mul.
Theorem YcgK a b:a<YAi ->b<YAi ->(a<YgS \/b<YgS) ->
bn_mul a b<YgS /\equivalent(bn_mul a b)(a*b*YHa).
Proof.
intros A B One;destruct(YhM3 a b A B(YgpQ a b A B One))as(Bound & H).
split;[exact Bound|];pose proof(Ya3Y _ _ YHa H)as Scaled.
rewrite <-N.mul_assoc,(N.mul_comm(bn_mul a b)YHa),N.mul_assoc in Scaled.
unfold equivalent in *;rewrite <-Scaled,N.Div0.mul_mod.
change((YAi*YHa)mod YgS)with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
End QbqG.

Module Qbtf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qb7S QazW.
Import QaHf QaOu QaMC QaQh Qcpj QaVN.
Import QbqG QaWy Q9g Qa1C.
Local Opaque bn_mul.
Theorem YiTs top lead inv :
top<YAi -> lead<YAi -> inv<YgS -> equivalent(inv*lead)1 ->
bn_mul(bn_mul top(bn_mul inv YZC))lead=top mod YgS.
Proof.
intros T L I Unit.
assert(S:YZC<YgS)by(vm_compute;reflexivity).
pose proof(proj1(YbbQ _ _ I S))as IS.
assert(P:YgS<YAi)by(vm_compute;reflexivity).
destruct(YcgK top(bn_mul inv YZC)T ltac:(lia) (or_intror IS))as(QS & Inner).
destruct(YcgK _ _ ltac:(exact(N.lt_trans _ _ _ QS P))L(or_introl QS))as(Reduced & Outer).
assert(Eq:equivalent(bn_mul(bn_mul top(bn_mul inv YZC))lead)top).
{ eapply eq_trans;[exact Outer|].
pose proof(Ya3Y _ _(lead*YHa)Inner)as Q.
replace(bn_mul top(bn_mul inv YZC)*lead*YHa)with(bn_mul top(bn_mul inv YZC)*(lead*YHa))by ring.
eapply eq_trans;[exact Q|].
pose proof(Ya3Y _ _(top*YHa*lead*YHa) (Ydkg _ _ I S))as C.
replace(top*bn_mul inv YZC*YHa*(lead*YHa))with
(bn_mul inv YZC*(top*YHa*lead*YHa))by ring.
eapply eq_trans;[exact C|].
replace(inv*YZC*YHa*(top*YHa*lead*YHa))with
((inv*lead)*(YZC*YHa^3*top))by(change(YHa^3)with(YHa*YHa*YHa);ring).
eapply eq_trans;[exact(Ya3Y _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(Ya3Y(YZC*YHa^3)1 top ltac:(vm_compute;reflexivity))as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite N.mod_small in Eq at 1 by exact Reduced;exact Eq.
Qed.

Definition Yadn top:=top-top mod YgS.
Lemma Yghd top:Yadn top=(top/YgS)*YgS.
Proof.
unfold Yadn;pose proof(N.div_mod top YgS ltac:(vm_compute;discriminate));nia.
Qed.
Lemma Yghc top:Yadn(Yadn top)=Yadn top.
Proof.
unfold Yadn at 1;rewrite Yghd,N.Div0.mod_mul,N.sub_0_r;reflexivity.
Qed.
Lemma Yljb top inverse:top<YAi ->inverse<YgS ->top mod YgS=0 ->
bn_mul top inverse=0.
Proof.
intros T I Z;assert(P:YgS<YAi)by(vm_compute;reflexivity).
destruct(YcgK top inverse T ltac:(lia) (or_intror I))as(B & E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact B.
rewrite N.Div0.mul_mod in E;rewrite(N.Div0.mul_mod top inverse YgS),Z in E;exact E.
Qed.
End Qbtf.

Module QbvK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qb7S QazW.
Import QaHf QaOu QaMC QaQh Qcpj QaVN.
Import QbqG QaWy Q9g Qa1C.
Local Opaque bn_mul.
Import Qbtf QaGO QaER.
Lemma YcZo v n:number v n ->n<YAi.
Proof. intros(a & b & c & d & _ & <-);exact(Yaj6[a;b;c;d]). Qed.
Lemma YjIq:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_fq_mul,YgM)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Yh guestFn_fq_mul.
Lemma YeKy {F} (s t:state 64 F)q b pc ls sh v av bv:
number av q ->number bv b ->(q<YgS \/b<YgS) ->code s=Yi ->
lookup_code(code s)(strlit "fq_mul")[av;bv]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) -> number v(bn_mul q b).
Proof.
intros A B One C L Run;pose proof(YgpQ _ _(YcZo _ _ A)(YcZo _ _ B)One)as Product.
destruct A as(a1 & a2 & a3 & a4 & -> & <-);destruct B as(b1 & b2 & b3 & b4 & -> & <-).
unfold lookup_code in L;rewrite C,YjIq in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
eapply(YiPv entry t a1 a2 a3 a4 b1 b2 b3 b4 v C);[reflexivity|reflexivity|exact Product|exact Run].
Qed.
Theorem YgcR lead top inverse:YamW lead inverse ->top<YAi ->lead<YAi ->
exists k,number inverse k /\k<YgS /\bn_mul(bn_mul top k)lead=top mod YgS /\
bn_mul(Yadn top)k=0.
Proof.
intros(x & (X & Inv) & Value)T L;exists(bn_mul x YZC);split;[exact Value|].
assert(K:bn_mul x YZC<YgS)by(exact(proj1(YbbQ x YZC X ltac:(vm_compute;reflexivity)))).
split;[exact K|split;[apply YiTs;try assumption;rewrite N.mul_comm;exact Inv|]].
apply Yljb;[unfold Yadn;lia|exact K|rewrite Yghd;apply N.Div0.mod_mul].
Qed.
End QbvK.

Module QcBJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import Qa7 Qcfp QaGN QaGO QaFx QadL QaHg.
Import QaDf QbvK Qbtf QbqG.
Lemma YjIk {F} (s t:state 64 F)x y v:
code s=Yi -> Yn4 s(strlit "a")x -> Yn4 s(strlit "b")y ->
y<YgS -> evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
number v(Y0t x y YgS).
Proof.
intros C X Y B Run;destruct(N.ltb_spec x y)as[Less|Ge].
- apply(YfZ9 s t x y v C X Y ltac:(lia)B Run).
- unfold Y0t;
replace(x <? y)with false by(symmetry;apply N.ltb_ge;exact Ge).
exact(Yeta s t x y v C X Y Ge Run).
Qed.
Theorem YjII {F} (s t:state 64 F)x y base shift i :
code s=Yi -> Yn4 s(strlit "ai")x -> Yn4 s(strlit "p")y -> y<YgS ->
Ya s(strlit "a")base -> Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
shift+i<13 -> evaluate(Yd0x,s)=(None,t) ->
YuR t base(shift+i) (Y0t x y YgS).
Proof.
intros C(av & A & An) (pv & P & Pn)Yb Base Sh Id Bound E.
destruct(Ya3 _ _ _ _ E)as(mid & Sub & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & Store & Inc).
destruct(Yauf _ _ _ _ _ Sub)as(args & p & ls & shape & ret & done_ & Args & Look & R & Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_fq_sub,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:number ret(Y0t x y YgS))by
(apply(YjIk entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Yb|exact R])end.
assert(V:eval mid(Var Local(strlit "ai"))=Some ret)by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaR6=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YcaS;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@Yf6 F _ YgZ YdbI eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(YYL z t);[exact(f_equal fst End)|exact(YfbH mid z YaR6(Var Local(strlit "ai"))base(shift+i)_ ret Bound At V Z Store)].
Qed.
Theorem YgpT {F} (s t:state 64 F)dst src shift i quotient lead top :
code s=Yi -> Ya s(strlit "a")dst -> Ya s(strlit "b")src ->
Ya s(strlit "s") (n2w shift) -> Ya s(strlit "i") (n2w i) ->
Yn4 s(strlit "q")quotient -> YuR s src i lead -> YuR s dst(shift+i)top ->
quotient<YgS -> shift+i<13 ->
evaluate(snd YIU,s)=(None,t) ->
YuR t dst(shift+i) (Y0t top(bn_mul quotient lead)YgS).
Proof.
intros C A B Sh I(q & Q & Qn)Lead Top Qb Bound Run.
destruct(YdH _ _ _ _ _ _ Run)as(bi & u & Read & Bind & ->).
set(sb:=set_var(strlit "bi")bi s)in *.
assert(Bi:number bi lead).
{ eapply(Ya5X s Ybpk src i lead bi);[|exact Lead|exact Read].
unfold Ybpk;rewrite(Yud _ _ _ _ _ 32 B I);unfold Ygh;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & p & ls & sh & prod & z & last & Vs & Look & Mul & Decl & ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as <-.
pose proof(YeKy sb z quotient lead p ls sh prod q bi Qn Bi(or_introl Qb)C Look Mul)as Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YbG7 F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in *.
destruct(YdH _ _ _ _ _ _ Decl)as(ai & fin & Ai & Write & ->).
set(sa:=set_var(strlit "ai")ai sp)in *.
assert(Local: Ya sp(strlit "a")dst /\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da & Ss & Ii).
assert(Num:number ai top).
{ apply(Ya5X sp YaR6 dst(shift+i)top ai(YcaS sp dst shift i Da Ss Ii));[apply(YYL s);assumption|exact Ai]. }
change(YuR fin dst(shift+i) (Y0t top(bn_mul quotient lead)YgS)).
apply(YjII sa fin top(bn_mul quotient lead)dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | |exact(proj1(YcgK quotient lead(YcZo _ _ Qn) (YcZo _ _ Bi) (or_introl Qb)))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.
End QcBJ.

Module QbBZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import Qa7 Qcfp QaGN QaGO QaFx QadL QaHg.
Import QaDf QbvK Qbtf QbqG.
Import QcBJ QaER.
Import Logic.Classical_Pred_Type.
Lemma YfUz(xs ys:list(word 64)):length xs=length ys ->limbs_value xs=limbs_value ys ->xs=ys.
Proof.
revert ys;induction xs as[|a xs IH];intros[|b ys]Size Eq;try discriminate Size;[reflexivity|].
cbn[limbs_value]in Eq.
assert(A:=w2n_lt a);assert(B:=w2n_lt b);change(dimword 64)with 18446744073709551616 in A,B.
assert(W:w2n a=w2n b).
{ pose proof(f_equal(fun n=>n mod 18446744073709551616)Eq)as M;cbn beta in M.
rewrite !(N.mul_comm 18446744073709551616),!N.Div0.mod_add in M;rewrite !N.mod_small in M by assumption;exact M. }
assert(a=b)by(rewrite <-(n2w_w2n a),<-(n2w_w2n b);rewrite W;reflexivity).
f_equal;[assumption|apply IH;[injection Size;auto|lia]].
Qed.
Lemma YkX2 {F} (s t:state 64 F)base i x:
YuR s base i x ->YuR t base i x ->
forall k,k<4 ->YsR t base i k=YsR s base i k.
Proof.
intros(a & b & c & d & V & A & B & C & D)(e & f & g & h & U & E & G & H & I).
pose proof(YfUz[a;b;c;d] [e;f;g;h]eq_refl(eq_trans V(eq_sym U)))as L.
injection L as <- <- <- <-;intros k K;assert(Cases:k=0 \/ k=1 \/ k=2 \/ k=3)by lia;destruct Cases as[->|[->|[->| ->]]];congruence.
Qed.
Lemma YlUd b:b<YAi -> bn_mul 0 b=0.
Proof.
intro B;assert(Z:0<YgS)by(vm_compute;reflexivity).
destruct(YcgK 0 b ltac:(vm_compute;reflexivity)B(or_introl Z))as(Bound & E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact Bound;exact E.
Qed.
Theorem YlUv {F} (s t:state 64 F)dst src shift i lead top:
division_args s dst src shift 0 -> Ya s(strlit "i") (n2w i) ->
YuR s src i lead ->YuR s dst(shift+i)top ->shift+i<13 ->
evaluate(snd YIU,s)=(None,t) -> memory t=memory s.
Proof.
intros(Code & A & B & Sh & Q)I Lead Top Cap Run.
assert(L:lead<YAi).
{ destruct Lead as(a & b & c & d & <- & _);exact(Yaj6[a;b;c;d]). }
pose proof(YgpT s t dst src shift i 0 lead top Code A B Sh I Q Lead Top ltac:(vm_compute;reflexivity)Cap Run)as Updated.
rewrite(YlUd _ L)in Updated;unfold Y0t in Updated.
replace(top <? 0)with false in Updated by(symmetry;apply N.ltb_ge;lia);rewrite N.sub_0_r in Updated.
apply functional_extensionality;intro addr;destruct(classical_dec(YaCK dst addr(shift+i)))as[Out|Inside].
- exact(YcCV s t dst shift i Code A Sh I Run addr Out).
- unfold YaCK in Inside;apply Classical_Pred_Type.not_all_ex_not in Inside;destruct Inside as[k K].
assert(Kb:k<4)by(apply NNPP;intro N;apply K;contradiction).
assert(At:addr=(dst+n2w(32*(shift+i)+8*k))%w)by(apply NNPP;intro N;apply K;auto).
subst addr;exact(YkX2 s t dst(shift+i)top Top Updated k Kb).
Qed.
End QbBZ.

Module QbIO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import Qa7 Qcfp QaGN QaGO QaFx QadL QaHg.
Import QaDf QbvK Qbtf QbqG.
Import QcBJ QaER.
Import Logic.Classical_Pred_Type.
Import QbBZ Q9g.
Definition YdDi {F} (orig:state 64 F)dst src shift n q lead top i(s:state 64 F) :=
division_args s dst src shift q /\ YuR s src n lead /\
(if i<=?n then YuR s dst(shift+n)top else
YuR s dst(shift+n) (Y0t top(bn_mul q lead)YgS)) /\
forall j k,shift+n<j<13 -> k<4 -> YsR s dst j k=YsR orig dst j k.
Lemma YiTK {F} (orig s t:state 64 F)dst src shift n q lead top i :
shift+n<13 -> Yzn dst src -> q<YgS ->
i<=n -> Ya s(strlit "i") (n2w i) -> YdDi orig dst src shift n q lead top i s ->
evaluate(snd YIU,dec_clock s)=(None,t) -> YdDi orig dst src shift n q lead top(i+1)t.
Proof.
intros Cap Disjoint Q Active I(Args & Src & Top & High)Run.
pose proof(YdbJ _ _ _ _ _ _ Args Run)as Args'.
destruct Args as(C & A & B & Sh & Qn).
pose proof(YcCV(dec_clock s)t dst shift i C A Sh I Run)as Frame.
rewrite(proj2(N.leb_le _ _)Active)in Top.
split;[exact Args'|];split.
- apply(YatO s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+ destruct(N.leb_spec(i+1)n)as[Earlier|Last].
* apply(YatO s);[intros k K;apply Frame,YcOM;lia|exact Top].
* assert(i=n)by lia;subst i;exact(YgpT(dec_clock s)t dst src shift n q lead top C A B Sh I Qn Src Top Q Cap Run).
+ intros j k J K;rewrite <- (High j k J K);apply Frame,YcOM;lia.
Qed.
Theorem YiTL {F} (s t:state 64 F)dst src shift n q lead top ret :
division_args s dst src shift q -> Ya s(strlit "db") (n2w n) ->
YuR s src n lead -> YuR s dst(shift+n)top -> shift+n<13 -> Yzn dst src ->
q<YgS ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
YuR t dst(shift+n) (Y0t top(bn_mul q lead)YgS) /\
(forall j k,shift+n<j<13 -> k<4 -> YsR t dst j k=YsR s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q E.
set(P:=YdDi s dst src shift n q lead top).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ unfold P,YdDi;destruct Args as(C & A & B & Sh & v & V & Val).
split;[unfold division_args,Ya,Yn4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite(proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct(YcCW n P s t ret ltac:(lia)D Start
(fun i u v=>YiTK s u v dst src shift n q lead top i Cap Disjoint Q)E)as(last & Post & Mem).
destruct Post as(_ & _ & Zero & High);rewrite(proj2(N.leb_gt(n+1)n)ltac:(lia))in Zero.
split;[exact(YYL last t _ _ _ Mem Zero)|unfold YsR in *;rewrite Mem;exact High].
Qed.
End QbIO.

Module QbMM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Lemma YleN {F} (s:state 64 F)base j x:
YuR s base j x -> (YXu s base j <-> x=0).
Proof.
intros(a & b & c & d & V & A & B & C & D);split.
- intro Z;pose proof(Z 0 ltac:(lia))as Z0;pose proof(Z 1 ltac:(lia))as Z1;pose proof(Z 2 ltac:(lia))as Z2;pose proof(Z 3 ltac:(lia))as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;exact(eq_sym V).
- intro X;rewrite X in V.
assert(E:=YfUz[a;b;c;d] [n2w 0;n2w 0;n2w 0;n2w 0]eq_refl V).
injection E as -> -> -> ->;intros k K;assert(Cases:k=0 \/ k=1 \/ k=2 \/ k=3)by lia;destruct Cases as[->|[->|[->| ->]]];assumption.
Qed.
Lemma Yg1H {F} (s t:state 64 F)base d v x: d<13 ->
YuR s base d x -> YT8 s base(d+1) ->YcqJ s base v ->memory t=memory s ->
(x=0 /\ YXm t base d v) \/ (x<>0 /\v=ValWord(n2w d)).
Proof.
intros Cap Slot High K Mem;pose proof(YleN s base d x Slot)as Empty.
destruct(N.eq_dec x 0)as[Z|NZ].
- left;split;[exact Z|apply(Ygq0 s t base d v Mem);[|exact K]].
intros j k J B;destruct(N.eq_dec d j)as[<-|Diff];[apply(proj2 Empty Z);exact B|apply High;lia].
- right;split;[exact NZ|]. assert(Full:~YXu s base d)by(intro H;apply NZ;apply Empty;exact H).
destruct K as[(V & All)|(j & Bound & -> & Nonzero & Tail)].
+ exfalso;apply Full;intros k Kb;apply All;lia.
+ assert(j=d)by(destruct(N.lt_trichotomy j d)as[Less|[Same|More]];[exfalso;apply Full;intros k Kb;apply Tail;lia|exact Same|exfalso;apply Nonzero;intros k Kb;apply High;lia]).
subst j;reflexivity.
Qed.
End QbMM.

Module QbRD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Theorem YixB {F} (s t:state 64 F)dst src d n q lead top :
code s=Yi -> Ya s(strlit "r0")dst -> Ya s(strlit "r1")src ->
Ya s(strlit "d0") (n2w d) -> Ya s(strlit "d1") (n2w n) -> n<=d<13 ->
Yn4 s(strlit "cf")q -> YuR s src n lead ->YuR s dst d top ->
Yzn dst src ->YxS s dst ->q<YgS ->bn_mul q lead=top mod YgS ->
YT8 s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->
exists v,locals t=locals s |+ (strlit "d0",v) /\YuR t src n lead /\
YuR t dst d(Yadn top) /\ YT8 t dst(d+1) /\
((Yadn top=0 /\YXm t dst d v) \/ (Yadn top<>0 /\v=ValWord(n2w d))).
Proof.
intros C D S D0 D1 Bound Qn Lead Top Apart Access Q Product High E.
destruct(Ya3 _ _ _ _ E)as(u & Sub & Deg).
destruct(Yd0w s u dst src d n q C D S D0 D1(proj1 Bound)Qn Sub)as(ent & fin & ret & Args & Db & Me & Run & Mu & Loc).
assert(Sum:d-n+n=d)by lia.
assert(Lead':YuR ent src n lead)by(apply(YYL s);assumption).
assert(Top':YuR ent dst(d-n+n)top)by(rewrite Sum;apply(YYL s);assumption).
destruct(YiTL ent fin dst src(d-n)n q lead top ret Args Db Lead' Top' ltac:(lia)Apart Q Run)as(Val & Above).
rewrite Sum,Product in Val;unfold Y0t in Val;replace(top <? top mod YgS)with false in Val by(symmetry;apply N.ltb_ge,N.Div0.mod_le).
rewrite Sum in Above.
assert(HighU:YT8 u dst(d+1)).
{ intros j k J K;unfold YsR;rewrite Mu;change(YsR fin dst j k=panSem.Word(n2w 0)).
rewrite Above by lia;unfold YsR;rewrite Me;apply High;lia. }
assert(Lfin:YuR fin src n lead).
{ apply(YatO ent);[|exact Lead'];intros k K;apply(Ygxf ent fin dst src(d-n)n q ret _ Args Db ltac:(lia));[intros;apply Apart;lia|exact Run]. }
assert(Au:YxS u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YxS in *;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YcHR u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v & Slots & Mt & Know).
assert(U:YuR u dst d(Yadn top))by(apply(YYL fin);assumption).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[apply(YYL fin);[exact(eq_trans Mt Mu)|exact Lfin]|]].
split;[apply(YYL u);assumption|split;[unfold YT8,YsR in *;rewrite Mt;exact HighU|]].
exact(Yg1H u t dst d v _(proj2 Bound)U HighU Know Mt).
Qed.
End QbRD.

Module Qb1C.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Theorem Ydw7 {F} (s t:state 64 F)dst src qbase d n lead top inverse :
code s=Yi -> Ya s(strlit "r0")dst -> Ya s(strlit "r1")src ->
Ya s(strlit "q")qbase -> Ya s(strlit "d0") (n2w d) -> Ya s(strlit "d1") (n2w n) ->
FLOOKUP(locals s)(strlit "linv")=Some inverse -> YamW lead inverse ->
n<=d<13 -> YuR s src n lead -> YuR s dst d top ->
Yzn dst src -> Yzn qbase dst -> Yzn qbase src ->
YxS s dst -> YT8 s dst(d+1) ->
evaluate(division_iteration,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ YuR t src n lead /\YuR t dst d(Yadn top) /\YT8 t dst(d+1) /\
((Yadn top=0 /\YXm t dst d v) \/ (Yadn top<>0 /\v=ValWord(n2w d))) /\
exists k,number inverse k /\ bn_mul(Yadn top)k=0.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Top Apart Qd Qs Access High E.
assert(L:lead<YAi)by(destruct Lead as(a & b & c & e & <- & _);exact(Yaj6[a;b;c;e])).
assert(T:top<YAi)by(destruct Top as(a & b & c & e & <- & _);exact(Yaj6[a;b;c;e])).
destruct(YgcR lead top inverse Inv T L)as(x & X & Xb & Cancel & Stuck).
destruct(YdH _ _ _ _ _ _ E)as(tv & u & Read & Bind & ->).
assert(Tn:number tv top).
{ apply(Ya5X s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yud _ _ _ _ _ 32 D D0);unfold Ygh;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in *.
destruct(Yhj _ _ _ _ _ _ _ Bind)as(vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as <-.
pose proof(YeKy st z top x p ls sh cf tv inverse Tn X(or_intror Xb)C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YbG7 F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in *.
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & End).
assert(Inputs:Ya sc(strlit "q")qbase /\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc & Dc & Nc & Fc).
assert(Same:forall base,Yzn qbase base -> YaZG s mid base).
{ intros base Ab j k J K;rewrite(YeVp sc mid qbase d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold YsR;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaJ.Ybi _ _ _ _ Store)as(Lm & Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YxS mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm & _);destruct(evaluate_invariants _ _ _ _ Store)as(Ds & _).
unfold YxS in *;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst /\ Ya mid(strlit "r1")src /\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ Yn4 mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,Yn4;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md & Ms & M0 & M1 & Mn).
destruct(YixB mid fin dst src d n(bn_mul top x)lead top Cm Md Ms M0 M1 Bound Mn
(YatO s mid src n lead(fun k K=>Same src Qs n k ltac:(lia)K)Lead)
(YatO s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)
Apart Ac(proj1(YcgK top x T(YcZo _ _ X) (or_intror Xb)))Cancel
(YdfQ s mid dst(d+1) (Same dst Qd)High)End)as(v & Loc & Lf & Vf & Hf & Cases).
exists v;split;[|split;[exact Lf|split;[exact Vf|split;[exact Hf|split;[exact Cases|exists x;auto]]]]].
cbn[YcP set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb1C.

Module Qb1D.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Import QaSe Qb1C.
Definition Ybzt {F} (s:state 64 F)dst src qb d n lead top inverse:=
code s=Yi /\Ya s(strlit "r0")dst /\Ya s(strlit "r1")src /\
Ya s(strlit "q")qb /\Ya s(strlit "d0") (n2w d) /\Ya s(strlit "d1") (n2w n) /\
FLOOKUP(locals s)(strlit "linv")=Some inverse /\YuR s src n lead /\YuR s dst d top /\
YxS s dst /\YT8 s dst(d+1).
Theorem Yli9 {F} (s t:state 64 F)dst src qb d n lead top inverse:
n<=d<13 ->YamW lead inverse ->Yzn dst src ->Yzn qb dst ->Yzn qb src ->
Yadn top=top ->top<>0 ->Ybzt s dst src qb d n lead top inverse ->
evaluate(While YO4 division_iteration,s)=(None,t) ->False.
Proof.
intros Bound Inv Apart Qd Qs Fixed NZ.
remember(clock s)as fuel eqn:Fuel;revert s Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel(C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High)E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YdX7 s d n ltac:(lia)ltac:(lia)D0 D1)in E.
rewrite(proj2(N.leb_le n d)(proj1 Bound))in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(Yih division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction || discriminate E. }
destruct(Ydw7(dec_clock s)u dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as(v & D0' & Lead' & Top' & High' & Cases & _).
rewrite Fixed in Top',Cases;destruct Cases as[[Z _]|[_ ->]];[contradiction|].
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u eq_refl);[|exact E].
unfold Ybzt;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
repeat match goal with |- Ya _(strlit "d0")_ /\ _=>split;[exact D0'|]
| |- Ya _ ?key _ /\ _=>split;[unfold Ya;rewrite(Ybl key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybl(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YxS in *;rewrite Dom;exact Access.
Qed.
End Qb1D.

Module Qcpz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Import QaSe Qb1C.
Import Qb1D.
Theorem YkPW {F} (s t final:state 64 F)dst src qb d n lead top inverse:
n<=d<13 ->YamW lead inverse ->Yzn dst src ->Yzn qb dst ->Yzn qb src ->
Ybzt s dst src qb d n lead top inverse ->
evaluate(division_iteration,dec_clock s)=(None,t) ->
evaluate(While YO4 division_iteration,t)=(None,final) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\YXm t dst d v /\
YuR t src n lead /\YuR t dst d 0.
Proof.
intros Bound Inv Apart Qd Qs(C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High)Run Tail.
destruct(Ydw7(dec_clock s)t dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as(v & D0' & Lead' & Top' & High' & Cases & _).
destruct Cases as[[Zero Cert]|[NZ ->]].
- exists v;rewrite Zero in Top';auto.
- exfalso;apply(Yli9 t final dst src qb d n lead(Yadn top)inverse Bound Inv Apart Qd Qs(Yghc top)NZ);[|exact Tail].
unfold Ybzt;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
repeat match goal with |- Ya _(strlit "d0")_ /\ _=>split;[exact D0'|]
| |- Ya _ ?key _ /\ _=>split;[unfold Ya;rewrite(Ybl key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybl(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YxS in *;rewrite Dom;exact Access.
Qed.
End Qcpz.

Module QbMN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Import QaSe Qb1C.
Import Qb1D.
Import Qcpz QaxK QbRo Qb3 Qay QaH Qdx QQ.


Definition YaHt {F} (s:state 64 F)dst src qb n lead inverse :=
mapped s /\ Ya s(strlit "r0")dst /\ Ya s(strlit "r1")src /\ Ya s(strlit "q")qb /\
Ya s(strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse /\
YuR s src n lead /\ YxS s dst.
Lemma YcfJ {F} (s:state 64 F)base d :exists top,YuR s base d top.
Proof.
exists(limbs_value[YbtY s base d 0;YbtY s base d 1;YbtY s base d 2;YbtY s base d 3]).
do 4 eexists;split;[reflexivity|repeat split;apply Ydt8].
Qed.
End QbMN.

Module QcS4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QbIO QbBZ Qbtf QbvK QbqG QaER.
Import QbMM.
Import QbRD QYr.
Import QaSe Qb1C.
Import Qb1D.
Import Qcpz QaxK QbRo Qb3 Qay QaH Qdx QQ.
Import QbMN.
Theorem YiTl {F} (s t:state 64 F)dst src qb n lead inverse value :
n<13 -> YamW lead inverse -> Yzn dst src -> Yzn qb dst -> Yzn qb src ->
YaHt s dst src qb n lead inverse -> FLOOKUP(locals s)(strlit "d0")=Some value -> YXm s dst 13 value ->
evaluate(While YO4 division_iteration,s)=(None,t) ->
YaHt t dst src qb n lead inverse /\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ YXm t dst n v.
Proof.
intros Cap Inv Apart Qd Qs;remember(clock s)as fuel eqn:Fuel;revert s value Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as(M & D & S & Q & D1 & LX & Lead & Ac).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct Cert as[(-> & Zero)|(d & Db & -> & NZ & High)].
- rewrite(Ye6j s n Cap D0 D1)in E;change((@None(result 64),s)=(None,t))in E;injection E as <-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead Ac)))))))|eexists;split;[exact D0|left;auto]].
- rewrite(YdX7 s d n Db Cap D0 D1)in E;destruct(N.leb_spec n d)as[Active|Exit].
2:{ change((@None(result 64),s)=(None,t))in E;injection E as <-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead Ac)))))))|exists(ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(Yih division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction || discriminate E. }
destruct(YcfJ s dst d)as(top & Top).
assert(Context:Ybzt s dst src qb d n lead top inverse)by(unfold Ybzt;repeat first[assumption|exact(proj1 M)|split]).
destruct(YkPW s u t dst src qb d n lead top inverse(conj Active Db)Inv Apart Qd Qs Context Run E)
as(v & V & Next & Lu & Cleared).
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u v eq_refl);[|exact V|apply(YgKP u dst d 13 v);[lia|exact Next]|exact E].
split;[exact(YP _ _ _ _ Run M)|].
repeat match goal with |- Ya _ ?key _ /\ _ =>split;[unfold Ya;rewrite(Ybl key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybl(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _);unfold YxS;rewrite Dom;exact Ac.
Qed.
End QcS4.
