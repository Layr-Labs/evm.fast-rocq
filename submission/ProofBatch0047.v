From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0024 ProofBatch0001 ProofBatch0025 ProofBatch0013 ProofBatch0026 ProofBatch0006 ProofBatch0035 ProofBatch0039 ProofBatch0029 ProofBatch0038 ProofBatch0023 ProofBatch0036 ProofBatch0021 ProofBatch0028 ProofBatch0003 ProofBatch0018 ProofBatch0009 ProofBatch0002 ProofBatch0044 ProofBatch0045 ProofBatch0046 ProofBatch0011 ProofBatch0034 ProofBatch0022 ProofBatch0040 ProofBatch0005 ProofBatch0032 ProofBatch0037 ProofBatch0041 ProofBatch0010 ProofBatch0017 ProofBatch0004 ProofBatch0042 ProofBatch0014 ProofBatch0020 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0027 ProofBatch0043.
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
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.

Module QYB.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY.
Definition YcSR:=strlit "system_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition YcSS k sh e:=match sh with One=>bool_decide(k=YcSR) &&Yb5Q e output_scratch|_=>false end.
Definition YcST(e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=YcSR) &&bool_decide(w=n2w 0)|_=>false end.
Lemma YcSU e:YcST e=true ->e=Ya6j YcSR.
Proof.
unfold YcST;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as(A&B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive system_phase:=unseen|captured|guarded.
Definition YcSV phase k:=if bool_decide(k<>YcSR/\k<>strlit "out")then phase else unseen.
Definition YcSW phase p:=if framed YcSR p&&framed(strlit "out")p then phase else unseen.
Definition capture_phase phase k sh e:=if YcSS k sh e then captured else YcSV phase k.
Definition guard_phase phase e:=match phase with captured=>if YcST e then guarded else unseen|_=>unseen end.
Definition YcSX phase f(args:list(exp 64)):=match args with[Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=YcSR)then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint YcSY phase(p:prog 64):=match p with
|Dec k sh e q=>YcSY(capture_phase phase k sh e)q
|If g a b=>YcSY(guard_phase phase g)a&&YcSY unseen b
|Seq a b=>YcSY phase a&&YcSY(YcSW phase a)b
|While _ q=>YcSY unseen q
|DecCall _ _ f args q=>YcSX phase f args&&YcSY unseen q
|panLang.Call(Some(_,Some(_,(_,q))))f args=>YcSX phase f args&&YcSY unseen q
|panLang.Call _ f args=>YcSX phase f args
|_=>true end.
Definition system_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=YcSY unseen(fst(snd(snd d))).
Example all_system_releases_guarded:forallb system_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YcSZ {F} (s:state 64 F)f args b ls sh:code s=Yi ->
QJ.entry_call s f args b ls sh ->YcSY unseen b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_system_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with unseen=>True|_=>
exists out w capture sh q,reached root start(Dec YcSR sh output_scratch q)capture/\
Ya capture(strlit "out")out/\Yj capture out 80=panSem.Word w/\Ya s(strlit "out")out/\Ya s YcSR w/\(phase=guarded ->w<>n2w 0)end.
Lemma YcSa phase(s u:state 64 F):
FLOOKUP(locals u)YcSR=FLOOKUP(locals s)YcSR ->
FLOOKUP(locals u)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->observed phase s ->observed phase u.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros L O(out&w&st&sh&q&At&K&Cell&Out&M&N);
exists out,w,st,sh,q;unfold Ya in*;rewrite L,O;auto 8.
Qed.
Lemma YcSb phase k sh e q(s:state 64 F)v:
reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed phase s ->
observed(capture_phase phase k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold capture_phase;destruct(YcSS k sh e)eqn:Q.
- destruct sh;try discriminate Q;apply andb_true_iff in Q as(Key&ReadExpr);apply bool_decide_spec in Key;apply Yb5R in ReadExpr;subst k e.
destruct(Ye9 v(eq_sym Sh))as(w& ->);destruct(YIq _ _ _ _ V)as(out&O&Cell).
exists out,w,s,One,q;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
- unfold YcSV;destruct(bool_decide _)eqn:Good;[apply bool_decide_spec in Good|exact I].
apply(YcSa phase s _);try exact Old;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Lemma YcSc phase g(s:state 64 F)w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->
observed phase s ->observed(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On(out&mark&capture&sh&q&R&K&Cell&O&M&_).
unfold guard_phase;destruct(YcST g)eqn:Q;[|exact I];apply YcSU in Q;subst g.
exists out,mark,capture,sh,q;split;[exact R|split;[exact K|split;[exact Cell|split;[exact O|split;[exact M|intros _ Z;subst mark]]]]].
cbn[Ya6j eval]in G;rewrite M in G;injection G as<-;discriminate On.
Qed.
Theorem YcSd p s:code start=Yi ->reached root start p s ->
exists phase,YcSY phase p=true/\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(phase&Check&Ob);pose proof(YP _ _ C _ _ Site)as Code;destruct H;cbn[YcSY]in Check.
+exists(capture_phase phase x sh e);split;[exact Check|eapply YcSb;eassumption].
+exists phase;apply andb_true_iff in Check;tauto.
+exists(YcSW phase p);apply andb_true_iff in Check;split;[tauto|].
unfold YcSW;destruct(_&&_)%bool eqn:Kept;[apply andb_true_iff in Kept as(K&O)|exact I].
apply(YcSa phase s u);[exact(Ybk _ _ K _ _ _ H I)|exact(Ybk _ _ O _ _ _ H I)|exact Ob].
+apply andb_true_iff in Check as(A&B);destruct(negb _)eqn:On.
*exists(guard_phase phase g);split;[exact A|exact(YcSc _ _ _ _ H On Ob)].
*exists unseen;exact(conj B I).
+exists unseen;split;[exact(YcSZ s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact(YcSZ s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
End Observed.
Theorem YcSe {F} (start s:state 64 F)scratch frame:
code start=Yi ->reached QG.entry_call start(Y1P(strlit "scratch_release")(Yb5O system_pair))s ->
pair_words system_pair s scratch frame ->scratch<>n2w 0/\
exists out capture sh q,reached QG.entry_call start(Dec YcSR sh output_scratch q)capture/\
Ya capture(strlit "out")out/\Yj capture out 80=panSem.Word scratch/\Ya s(strlit "out")out/\Yj s out 88=panSem.Word frame.
Proof.
intros C Site(M&out&O&Fm);destruct(YcSd start _ s C Site)as(phase&Q&Ob).
destruct phase;try discriminate Q;destruct Ob as(p&mark&st&sh&q&At&K&Cell&P&Local&NZ).
unfold Ya in M,O,P,Local;change(FLOOKUP(locals s)YcSR=Some(ValWord scratch))in M;rewrite M in Local;injection Local as<-.
rewrite O in P;injection P as<-;split;[exact(NZ eq_refl)|exists out,st,sh,q;auto 7].
Qed.
End QYB.

Module QaNa.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbE QmA QbH QDm QaD0 QYB Qky QY QDC.
Open Scope N_scope.
Local Opaque evaluate Yi.

Example system_mark_definition:
YoH=Dec(strlit "system_mark")One output_scratch YbfC.
Proof. vm_compute;reflexivity. Qed.
Example system_len_definition:
YbfA=Dec(strlit "system_ret_n")One(panLang.Load One(YbiS 48))Ybf4.
Proof. vm_compute;reflexivity. Qed.
Example system_guard_definition:
exists g,YbfB=If g YbfA panLang.Skip.
Proof. eexists;vm_compute;reflexivity. Qed.
Example system_guard_sequence:
exists q,YbfC=Seq YbfB(panLang.Return q).
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma YcSf {F} key sh e p(s t:state 64 F):
child_run(Dec key sh e p)s p t ->
exists value,eval s e=Some value/\t=set_var key value s.
Proof. intro Edge;inversion Edge;subst;eauto. Qed.
Lemma YcSg {F} g l r p(s t:state 64 F):
child_run(If g l r)s p t ->t=s.
Proof. intro Edge;inversion Edge;reflexivity. Qed.
Local Opaque YoH YbfC YbfB YbfA Ybf4.
End QaNa.

Module QaNb.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbE QmA QbH QDm QaD0 QYB Qky QY QDC.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaNa QbO Qe0 Qbv QaP Qam.
Local Opaque YoH Yfc YbfF YbfG Ybf.

Lemma YcSh {F} key shape f args tail(s t:state 64 F)p:
child_run(DecCall key shape f args tail)s p t ->
(exists ls rt,QJ.entry_call s f args p ls rt/\t=set_locals ls(dec_clock s)) \/
(exists body ls rt value returned,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),returned) /\
p=tail/\ t=set_var key value(set_locals(locals s)returned)).
Proof.
intro Step;inversion Step;subst;[left;do 2 eexists;split;[eassumption|reflexivity]|right;do 5 eexists;repeat split;try eassumption;reflexivity].
Qed.
Example system_tail_distinct_from_wrapper:YbfF<>Ybf.
Proof. vm_compute;discriminate. Qed.
End QaNb.

Module QaNc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaDk QaNa QaNb QbO QaD0 Qky QaP.

Example retention_keeps_scratch_mark:framed(strlit "system_mark")Ybf5=true.
Proof. vm_compute;reflexivity. Qed.
End QaNc.

Module QY8.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbE QmA QbH QDm QaD0 QYB Qky QY QDC QaNa QbO Qe0 Qbv QaP Qam.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab QaDk QbO QaD0 Qky QaP QaNa QaNc QaNb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YcSi {F} (start before:state 64 F)out scratch:
code start=Yi ->reached QG.entry_call start Ybf4 before ->
Ya before(strlit "out")out ->Ya before(strlit "system_mark")scratch ->
exists captured,reached QG.entry_call start YoH captured/\
clock before=clock captured/\ memory before=memory captured/\Ya captured(strlit "out")out/\Yj captured out 80=panSem.Word scratch.
Proof.
intros Code At O S;destruct system_mark_ancestry as(Len&Guard&SeqC&Declaration).
destruct(Yki _ _ _ _ _ Len Code At eq_refl)as(a&PA&XA).
destruct(Yki _ _ _ _ _ Guard Code PA eq_refl)as(b&PB&XB).
destruct(Yki _ _ _ _ _ SeqC Code PB eq_refl)as(c&PC&XC).
destruct(Yki _ _ _ _ _ Declaration Code PC eq_refl)as(d&PD&XD).
rewrite system_len_definition in XA.
rewrite system_mark_definition in XD.
destruct system_guard_definition as(g&B);rewrite B in XB.
destruct system_guard_sequence as(q&D);rewrite D in XC.

destruct(YcSf _ _ _ _ _ _ XA)as(len&_& ->).
pose proof(YcSg _ _ _ _ _ _ XB)as Same;subst a.
destruct(seq_child_cases _ _ _ _ _ XC)as[[_ ->]|[Impossible _]].
2:{ rewrite B in Impossible;discriminate. }
destruct(YcSf _ _ _ _ _ _ XD)as(mark&Read& ->).
unfold Ya in O,S;cbn[set_var set_locals locals]in O,S;rewrite !FLOOKUP_UPDATE in O,S;injection S as Mark;subst mark.
destruct(YIq _ _ _ _ Read)as(ptr&Ptr&Field).
change(FLOOKUP(locals d)(strlit "out")=Some(ValWord out))in O.
unfold Ya in Ptr;rewrite O in Ptr;injection Ptr as Eq;subst ptr.
exists d;split;[exact PD|split;[reflexivity|split;[reflexivity|split;[exact O|exact Field]]]].
Qed.

Theorem YcSj {F} (start mark:state 64 F)out:
code start=Yi ->reached QG.entry_call start YoH mark ->
Ya mark(strlit "out")out ->
exists entry returned before,
reached QG.entry_call start Ybf entry/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached QG.entry_call start Yfc before/\
Ya before(strlit "out")out/\ clock before=clock returned/\
evaluate(Ybo,before)=(None,mark) /\memory before=memory returned/\globals before=globals returned.
Proof.
intros C At Out;destruct system_output_ancestry as(Inc&SeqC&Bind).
destruct(Yki _ _ _ _ _ Inc C At eq_refl)as(before&P0&X0).
destruct(Yki _ _ _ _ _ SeqC C P0 eq_refl)as(cont&P1&X1).
destruct(Yki _ _ _ _ _ Bind C P1 eq_refl)as(call&P2&X2).
rewrite system_incorporate_shape in X0;destruct(seq_child_cases _ _ _ _ _ X0)as[[Bad _]|[_ Incorporated]].
{ unfold Ybo in Bad;rewrite system_mark_definition in Bad;discriminate Bad. }
assert(IncAt:reached QG.entry_call start Ybo before).
{ rewrite system_incorporate_shape in P0;eapply reached_child;[exact P0|apply seq_left_run]. }
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1)as[[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct system_binding_shape as(args&Shape);rewrite Shape in X2.
pose proof(YP _ _ C _ _ P2)as CallCode.
destruct(YcSh _ _ _ _ _ _ _ _ X2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
{ destruct Entry as(vs&_&L&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl L)as Eq.
exact(False_rect _(system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl Look)as ->.
unfold Ya in Out;rewrite(Ybk(strlit "out")Ybo eq_refl _ _ _ Incorporated Logic.I)in Out.
cbn[set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as Eq;subst value.
exists(set_locals ls(dec_clock call)),returned,(set_var(strlit "out")(ValWord out)(set_locals(locals call)returned)).
repeat split;try assumption;try reflexivity.
rewrite Shape in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
Qed.
Theorem YcSk {F} (start s:state 64 F)scratch frame:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Ybev system_pair)s ->
YD QG.entry_call start(clock s+1) ->
YC QG.entry_call start(clock s+1) ->
eval s(Yb5O system_pair)=Some(ValWord scratch) ->
eval s(Yb5P system_pair)=Some(ValWord frame) ->

exists out entry returned incorporated finish,
reached QG.entry_call start Ybf entry/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached QG.entry_call start Yfc incorporated/\
Ya incorporated(strlit "out")out/\clock s<=clock finish/\clock incorporated=clock returned/\
evaluate(Ybo,incorporated)=(None,finish) /\
memory incorporated=memory returned/\globals incorporated=globals returned/\
Yj finish out 80=panSem.Word scratch/\Yj finish out 88=panSem.Word frame.
Proof.
intros M B At Prior Saved S Fm.
destruct(Ybiw start s M B At Prior Saved)
as(before&out&entry&returned&Entry&Run&Time&Parent&CopySite&Copy&Out&OutS&Keep).
destruct(Yb5X system_pair s scratch frame S Fm)as(Mark&p&P&Cell).
unfold Ya in P,OutS;rewrite OutS in P;injection P as Eq;subst p.
assert(SavedMark:Ya before(strlit "system_mark")scratch).
{ unfold Ya in Mark|-*;rewrite<-(Ybk _ _ retention_keeps_scratch_mark _ _ _ Copy Logic.I);exact Mark. }
pose proof(evaluate_clock _ _ _ _ Copy)as CopyClock.
destruct(YcSi start before out scratch(proj1 M)Parent Out SavedMark)
as(finish&Cap&Tm&Mem&OutFinish&Field).
destruct(YcSj start finish out(proj1 M)Cap OutFinish)
as(en&ret&inc&En&Body&IncAt&BoundOut&SameClock&IncRun&Memory&Globals).
exists out,en,ret,inc,finish;repeat split;try assumption;try lia.
unfold Yj in*;rewrite<-Mem,<-(Keep 88(or_intror eq_refl));exact Cell.
Qed.
End QY8.

Module Qjw.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf QJ Qbu QbX QaO QaT Qqu Qco QbO Qay Qap Qaa.

Import QdT QfF.
Local Opaque evaluate Yi.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).

Import Qax.
Local Abbreviation YcSl:= (Yh guestFn_update_builder_from_tx).
Definition YcSm:=map strlit["htab_item";"memeq";"u256_eq"].


Definition Yv7(names:list mlstring)f:=existsb(fun name=>bool_decide(f=name))names.




Example builder_decl:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(YcSl,One)).
Proof. vm_compute;reflexivity. Qed.
End Qjw.

Module QZl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qah QjD QbO ProtectedGlobal.
Open Scope N_scope.
Definition incorporation_functions:=Eval vm_compute in
grow_preparation 24[strlit "incorporate_tx_into_block"].
End QZl.

Module QvJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfI Qag Qac QfF QJ Qaf QN QT QG QaO QgV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YcSn(p:prog 64):=match p with panLang.Break|panLang.Continue=>true|_=>false end.
Lemma YcSo {F} root(s:state 64 F)a p:YcSn p=true ->YbkA root s a p.
Proof.
destruct p;cbn[YcSn];try discriminate;intros _ u t r At Call _;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;injection Call as<- <-;reflexivity.
Qed.
Section FrameChecker.
Variable writer:funname->bool.
Fixpoint returning_tree(depth:nat)(name:funname):bool:=
if writer name then true else match depth with
|O=>false
|S k=>match FLOOKUP Yi name with
|Some(_,(body,_))=>effect_body YcSn(fun _ _=>false)(returning_tree k)body
|None=>false end end.
Lemma YcSp {F} root(s:state 64 F)a:
code s=Yi ->YbkB root s a writer ->
forall depth,YbkB root s a(returning_tree depth).
Proof.
intros C Frontier depth;induction depth as[|d IH];intros f vs body ls rt Allowed Lookup u t ret At Call;
cbn[returning_tree]in Allowed;destruct(writer f)eqn:W.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- discriminate Allowed.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Decl in Allowed;[|discriminate Allowed].
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YbkD root s a C YcSn(fun _ _=>false)(returning_tree d)
IH(YcSo root s a)ltac:(intros;discriminate)p Allowed u t _ At Call I).
Qed.
End FrameChecker.
Import QdT Qrg.
End QvJ.

Module QdQ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap.
Definition YlX {F}(s:state 64 F)frame:=
exists sp fp,Yj s frame 208=panSem.Word sp/\Yj s frame 224=panSem.Word fp/\
w2n sp<=scratchEnd/\aligned 3 sp/\YWC sp fp.
Local Opaque guestAst.
End QdQ.

Module Qe3.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbI Qfa QwM Q1W QvI Qai QbH Qav QjW QA4 QdQ Qfc QVi QiT QbF QY QbE QcI QCW QU QZ QaL QbD QlR QdG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgp.
Definition opened_child_layout {F}(t:state 64 F)child:=
YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Theorem Y1p input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->YlX t child/\ opened_child_layout t child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yfs en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWn en t _ Run)as Strict.
pose proof(Y3l start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Site),Y9X in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye9 v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&msg&Arg&Msg).
destruct(YbdW start x msg C Site Arg)as(proc&Clock&At&Ptr&_).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YcSO start proc msg(lower+1)M(YLH start(lower+1)M B U P)
ltac:(lia)At Ptr)as Extent.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yj en msg 120)as[len]eqn:L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YGi en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Length.
destruct(Yayn en t parent(n2w 0)msg fp sp len g bank _ Me Empty Ev Cur Kind Msg Fp Sp
Order(or_introl Gap)Room L Length G Bank Run)as(rec&E&Active&X&Y).
injection E as<-;split;[exists sp,fp;unfold YWC;auto 7|].
assert(Arena0:YbQH en)by(exists fp,sp;auto 7).
destruct(YbQI en t _(proj1 Me)Arena0 Run)as(f&Eq&Record);injection Eq as<-.
destruct(YS1 en t parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap)Room L Length G Bank Run)as(f&_&Eq&_&_&_&_&_&Rec).
injection Eq as<-;split;[exact Record|split;assumption].
Qed.
End Qe3.

Module Qr6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QbD Qap QcI QCW Qdu Qi2 Qaf Qe3 QdQ Qaa Qaj Qai QbH QaL Qfa QjW Qfc Qac.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
Lemma YcSq {F}(s t:state 64 F)p name args ps callee tail child:
code s=Yi ->
prefix_target(Yn0 name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP Yi name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->
evaluate(p,s)=(Some(panSem.Return(ValWord child)),t) ->
exists caller ls rt opened after last,
reached p s(DecCall(strlit "child")One name args tail)caller/\
QJ.entry_call caller name args callee ls rt/\
reached p s callee(set_locals ls(dec_clock caller)) /\
evaluate(callee,set_locals ls(dec_clock caller))=(Some(panSem.Return(ValWord child)),opened) /\
reached p s tail after/\Yl after=Yl opened/\Ya after(strlit "child")child/\
evaluate(tail,after)=(Some(panSem.Return(ValWord child)),last) /\memory t=memory last.
Proof.
intros C Prefix D Check Run;destruct(YgF _ _ _ _ Prefix _ _ _ _ _(reached_root p s)Run)
as(b&z&Path&At&_&E).
destruct(Yrs _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(eq_trans(Yll _ _ _ _ At)C)as Cb.
pose proof(Yai _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(Ye9 v(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQF 12(strlit "child")tail Check after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(YZU _ _ _ _ _ _ _ _ E);lia).
exists b,ls,sh,mid,after,last;split;[exact At|split;[exists vs;auto|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Ptr|split;[exact Exec|]]]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory z)in M;rewrite M.
exact(YbRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
Definition YcSr {F}(start:state 64 F)lower tail:=
forall s t frame,
reached QG.entry_call start tail s ->Ya s(strlit "child")frame ->
YlX s frame ->evaluate(tail,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->YlX t frame.
Lemma YcSs {F}(s t:state 64 F)frame:
memory t=memory s ->YlX s frame ->YlX t frame.
Proof. intros M(sp&fp&X&Y&Bound&A&O);exists sp,fp;unfold Yj in*;rewrite M;auto. Qed.
Definition YcSt {F}(start:state 64 F)lower:=
forall s t frame,reached QG.entry_call start Yax s ->Ya s(strlit "child")frame ->
opened_child_layout s frame ->YlX s frame ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->YlX t frame.
Theorem YcSu input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
YcSt start lower ->
forall s t frame,reached QG.entry_call start Ych s ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->YlX t frame.
Proof.
intros D start Prior Saved ProcessTail.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
intros s t frame At Run Time.
destruct(YcSq s t _ _ _ _ _ _ frame(YP _ _ C _ _ At)
process_open_site Y9X(proj2 child_return_checks)Run)
as(b&ls&rt&mid&after&last&Visit&Enter&Open&Body&Post&M&Ptr&Tail&Last).
pose proof(YA5 _ _ _ _ Open)as Before;rewrite Run,Body in Before;cbn[snd]in Before.
pose proof(YA5 _ _ _ _ Post)as After;rewrite Run,Tail in After;cbn[snd]in After.
destruct(Y1p input ctxt s0 k b ls rt mid frame lower D Prior Saved
(Yn _ _ _ _ _ _ At Visit)Enter Body ltac:(lia))as(Packet&Layout).
apply(YcSs last t frame Last).
exact(ProcessTail after last frame(Yn _ _ _ _ _ _ At Post)Ptr
ltac:(change(opened_child_layout(Yl after)frame);rewrite M;exact Layout)
(YcSs mid after frame(f_equal(@memory _ _)M)Packet)Tail ltac:(lia)).
Qed.
End Qr6.

Module QeL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.


Example system_entry_after_state_init:
forallb(cut_entry Yd3 YHr YMJ)(functions guestAst)=true/\
Ye7 Yd3 YHr YMJ QG.entry_call=true/\
Ye7 Yd3 YHr YMJ(Yh guestFn_process_unchecked_system_transaction)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.




Theorem YcSv {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yem st ->
exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\YaJ(w2n buf+64)(globals st).
Proof.
intros M Base Site.
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcPr start _ last v M Base E Run)as(buf&Key&Floor).
exists buf;auto.
Qed.



Import Qpy Q41 Qw5 QaL Qdn Qbx Qac Qr6.
End QeL.

Module QcB.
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
Import alignment.
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import QaKS Qjb ProtectedGlobal Qah Qax QcG Ql3 Qeq QaS Qdx QcY.
Definition YaH:=strlit "mpt_nib_scratch".
Definition YcSw:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32)].
Definition YcSx:=Seq YcEk(Seq YcEl YcEj).
Theorem YcSy {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcSw(Seq(Ylk YaH 64)YcSx),s)=(Some(panSem.Return ret),t))in E.
pose proof(YcEh YcSw _ s t hp ret eq_refl C H Hi E)as First.
destruct(allocation_result YcSw hp(globals s))as[buf gs].
destruct First as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaD(Ylk YaH 64)YcSx u t ret eq_refl Tail)as(b&Alloc&Rest).
destruct(Ysj u b YaH 64 buf Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(nh:=Yab buf(n2w 64))in*.
assert(Hb:Yo b nh)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaD YcEk _ b t ret eq_refl Rest)as(v&Hash&Next).
destruct(Ysj b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh&Vh&_&Gv).
set(kh:=Yab nh(n2w 40))in*.
assert(Hv:Yo v kh)by(unfold Yo;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cb)as Cv.
destruct(YaD YcEl _ v t ret eq_refl Next)as(z&Key&End).
destruct(Ysj v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk&Zk&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEj=true ->
FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(YbG k _(Ybx k 6)_ Q z t _ Cz End)).
exists buf;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
exists(Yab kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QcB.

Module Qfz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ QaEk QaHV QaHW QpD QMG Qc9 QGz QaN7 QaN8 QY QQ7 QcX QJ Qa0B QaN9.
Import alignment.
Import QaNE Qae Qad QaEe QaNF Qa3K QbK Qav Qgh QlA QaS Qdo Qa3 Qc2 QaNG QaNH QFN Qfq Qbl Qax Qf9 Qm1 Qay Qa1 QaNO QG QfC QcS QaP Qag Qac QcD.
Definition YxJ:=YcQB(strlit "hdr").
End Qfz.

Module Qc8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import QeL QaT Qc1 QcB QdS.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")Ydj)(functions guestAst)=true/\keeps_key(strlit "bs")Ydj Yem=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qfz Qek QaP Qdi QcD QaN9 QcS Qf9 Qfs Qac Qag QfC Qla QdY Qaf.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
End Qc8.

Module Qdm.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK.

Import QDd Qc8 Qey Qa9 Qan Qab Qdi QaS.
Example initialized_block_key_frame:keeps_key(strlit "bs")Ydj YAZ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcSz {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YcRw start u YN7 M Base eq_refl Visit)as(bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Ylk(strlit "bs")80)YAZ u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysj u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[|exact Low];rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YAZ,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End Qdm.

Module QaNd.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib QbK Qbd QrM QY QDD QDE Qcb Qf2 Qby QcG.
Lemma YcT0 {F}(s t:state 64 F)buf ret:
mapped s ->Yo s buf ->w2n buf<=w2n Yz ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)sk_key=Some(ValWord buf).
Proof.
intros M H Hi E;change(evaluate(Seq Ybnr YcPp,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD Ybnr YcPp s t ret eq_refl E)as(mid&A&Tail).
destruct(Ysj s mid sk_key 64 buf(proj1 M)H Hi eq_refl A)as(_&_&_&G).
rewrite(Yap _ _ sk_alloc_callees(YcPp,mid) (proj1(YQ _ _ _ _ A M))eq_refl _ _ Tail).
change(FLOOKUP(globals mid)sk_key=Some(ValWord buf));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcT1 {F}(s t:state 64 F)base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yz ->
evaluate(Ybnf,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)sk_key=Some(ValWord buf) /\records_in_order t base hp buf[YaF].
Proof.
intros M G Hp Al Low Room Limit Run;destruct(YcO _ _ _ _ _ _ Run)as(u&W1&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(v&W2&Last).
destruct(YcRp s u base 56 G W1)as(G1&_).
destruct(YcRp u v base 64 ltac:(rewrite G1;exact G)W2)as(G2&_).
destruct(Ybnc(strlit "bs")80[YaF]journal_tail v t base hp ret(or_intror eq_refl)eq_refl
(YQ _ _ _ _ W2(YQ _ _ _ _ W1 M))ltac:(rewrite G2,G1;exact G)
ltac:(unfold Yo;rewrite G2,G1;exact Hp)Al Low Room Limit Last)
as(mid&buf& (Ptr&Abuf&Bounds&Row&_) &Map&_&Bind&Tail).
exists buf;split;[exact(YcT0 mid t buf ret Map Ptr(proj2 Bounds)Tail)|].
destruct(Ybnh mid t base buf ret Map Bind Ptr Abuf ltac:(lia)ltac:(lia) (proj2 Bounds)Tail)as(stop&H&A&End&Rows&Frame).
apply(YcRr mid t base hp buf[YaF]80(fun _=>True)Row Room(proj1(evaluate_invariants _ _ _ _ Tail))).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a Bound _;apply(Frame a Bound);intros r[].
Qed.
End QaNd.

Module QaNe.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE Qab QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK Qey QaNd Qby Qdm.
Theorem YcT2 {F}(s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base lo buf,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord buf) /\
w2n base+80<=w2n lo/\records_in_order t base lo buf[YaF].
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)
as(u&last&Path&At&_&Whole).
destruct(YfH _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(YvZ _ YcQt(before_mark YHz root)
ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaL in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaD(Ylk(strlit "bs")80)YAZ u last ret eq_refl Whole)
as(mid&Alloc&Init).
destruct(Ysj u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yab base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yo mid h)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YQ _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yap _ _ block_state_unchanged_by_tables(YAZ,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(YcO _ _ _ _ _ _ Init)as(y&Store&Tail).
destruct(Ybj _ _ _ _ Store)as(_&Gy).
destruct(Ybnc(strlit "bs")80 block_rows Ybnf y last base h ret(or_intror eq_refl)block_rows_checked
(YQ _ _ _ _ Store Mm)ltac:(rewrite Gy;exact B)ltac:(unfold Yo;rewrite Gy;exact H)Al ltac:(lia)Room High Tail)as(q&lo& (PtrLo&AlLo&Bounds&_) &Mq&_&Gq&Extra).
destruct(YcT1 q last base lo ret Mq Gq PtrLo AlLo ltac:(lia)ltac:(lia) (proj2 Bounds)Extra)as(buf&Kbuf&Table).
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd Keep)as G2;change(globals t=globals last)in G2.
pose proof(YQ _ _ _ _ Run M)as Mt;pose proof(YQ _ _ _ _ Whole Mu)as Ml.
assert(Dom:memaddrs t=memaddrs last)by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,lo,buf;split;[rewrite G2;exact Binding|split;[rewrite G2;exact Kbuf|split;[lia|]]].
apply(YcRr last t base lo buf _ 80(fun _=>True)Table ltac:(lia)Dom).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End QaNe.

Module QaNf.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad.
Import alignment.
Import QiZ QdI QaAn Qxy Qdo QaCn QlV.
Theorem YcT3 {F} (s t:state 64 F)tab nodes cap ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "ncap") (n2w cap) ->
Yo s nodes ->w2n tab+88<=w2n nodes ->w2n nodes<=w2n Yz -> (cap+1)*32<dimword 64 ->
evaluate(YaZM,s)=(Some(panSem.Return ret),t) ->
Yo t(Yab(Yab nodes(n2w((cap+1)*32))) (n2w((cap+1)*8))).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YbcV _ _ _ _ _ _ _ _ C Hp Fit(YaZL _ _ 32 Cap)E)
as(u&final&order&OrderExact&Lu&Mu&Cu&Ou&Room&Limit&Run&Out&Gout).
assert(Tu:Ya u(strlit "t")tab/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu&Nu&Capu).
destruct(YcO _ _ _ _ _ _ Run)as(v&Put&Tail).
destruct(YbH _ _ _(Var Local(strlit "nodes"))_ _(Ybd u _ _(n2w 40)Tu)Nu Put)as(_&Node&Other).
destruct(Ybj _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yo v order)by(unfold Yo;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YbcV _ _ _ _ _ _ _ _ Cv Ov Limit(YaZL v cap 8 Kv)Tail)as(w&z&stop&StopExact&Lw&Mw&Cw&Hstop&OrdRoom&End&Init&Mfinal&Gfinal).
assert(W:Ya w(strlit "t")tab/\ Ya w(strlit "order")order/\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw&Ow&Kw).
destruct(YaAU w w z _ _ _ YaZN ret eq_refl(YaZP _ _ _ _ Tw Ow Kw)Init)as(-> &_&Writes).
assert(G:globals z=globals w)by(exact(globals_check_sound _ YAF YaZN eq_refl w z _ Cw Init)).
unfold Yo;rewrite<-Gout,<-Gfinal,G;rewrite<-OrderExact,<-StopExact;exact Hstop.
Qed.
End QaNf.

Module QaNg.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad Qgs QaZ QaAo QaAn QaCn QvH QaNf QlV.
Import alignment.
Definition YcT4 nodes cap:=Yab(Yab nodes(n2w((cap+1)*32))) (n2w((cap+1)*8)).
Definition YcT5 tab len raw:=YcT4(initial_node_array tab len raw) (N.max 2(w2n raw)).
Theorem YcT6 {F} (s t:state 64 F)tab keys len stride raw cap ret:
aligned 3 keys ->code s=Yi ->Yo s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yz ->
Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->
Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(YaZY,s)=(Some(panSem.Return ret),t) ->Yo t(YcT4(Yab keys(n2w(cap+1)*stride)%w)cap).
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YaZV(YaZZ len stride raw)).
{ unfold YaZV,YaZZ;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZU s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZW=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZW eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(YbcV _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)
as(v&last&nodes&Exact&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End&GE).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(YcO _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbH _ _ _(Var Local(strlit "keys"))_ _(Ybd v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybj _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)as Cz.
pose proof(YcT3 z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as Result.
unfold Yo;rewrite<-GE,<-Exact;exact Result.
Qed.
Theorem YcT7 {F} (s t:state 64 F)tab len raw ret:
code s=Yi ->Yo s tab ->w2n tab<=w2n Yz ->
Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
Yo t(YcT5 tab len raw).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbcV _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)
as(entry&final&keys&Exact&L&M&Cu&Hu&Room&Limit&Tail&End&GE).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
assert(Le:Ya entry(strlit "key_len")len)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn[eval extra.OPT_MMAP]in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v)in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:Yo z(YcT4(Yab keys(n2w(N.max 2(w2n raw)+1)*table_stride len)%w) (N.max 2(w2n raw)))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(YcT6 _ _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YcT6 before _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold Yo,YcT5,initial_node_array;rewrite<-GE,<-Exact;exact Result.
Qed.
End QaNg.

Module QaNh.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QrM QfV Qak QaB QaQ Qd2 QbQ QaNg Qub QcF QDp.
Definition row_end(hp:word 64)(r:record_table):=YcT5 hp(n2w(record_key_size r)) (n2w(2*record_half r)).
Definition YbAF(rows:list record_table)(hp:word 64):=List.fold_left row_end rows hp.
Lemma YcT8 {F}(s t:state 64 F)hp size half:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->(N.max 2(w2n(n2w(2*half):word 64))+1)*32<dimword 64 ->
evaluate(YbnK size half,s)=(None,t) ->Yo t(YcT5 hp(n2w size) (n2w(2*half))).
Proof.
intros M Hp Lim Small Run;destruct(Yc1 s t(Some(strlit "t"))_ _ Run)as(p&ls&sh&ret&fin& (vs&A&Lookup&Tick) &E&Frame&Loc).
cbn[YGv extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
change(Yo(Yl t)(YcT5 hp(n2w size)(n2w(2*half))));rewrite Frame;lazymatch type of E with evaluate(_,?en)=_=>exact(YcT7 en fin hp(n2w size)(n2w(2*half))ret(proj1 M)Hp Lim eq_refl eq_refl Small E)end.
Qed.
Theorem YcT9 {F}name rows tail(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
(forall r,List.In r rows ->(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64) ->
evaluate(fold_right(YbnR name)tail rows,s)=(Some(panSem.Return ret),t) ->
exists mid,mapped mid/\Yo mid(YbAF rows hp) /\w2n(YbAF rows hp)<=w2n Yz/\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction rows as[|r more IH];intros s hp M Hp Lim Small E;[exists s;auto|].
change(evaluate(YbnR name r(fold_right(YbnR name)tail more),s)=(Some(panSem.Return ret),t))in E.
unfold YbnR in E;destruct(YaD(YbnK _ _)_ s t ret eq_refl E)as(u&A&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(v&Put&Next).
pose proof(YcT8 s u hp _ _ M Hp Lim(Small r(or_introl eq_refl))A)as End.
pose proof(YQ _ _ _ _ A M)as Mu;destruct(Ybj _ _ _ _ Put)as(_&G).
assert(Hi:w2n(row_end hp r)<=w2n Yz).
{ destruct(Y14 s u(YbnK _ _)None(w2n hp)eq_refl M ltac:(exists hp;split;[exact Hp|lia])A(or_introl eq_refl))as(q&Q&_&Bound).
change(Yo u(row_end hp r))in End;unfold Yo in Q,End;rewrite End in Q;injection Q as<-;exact Bound. }
apply(IH v(row_end hp r) (YQ _ _ _ _ Put Mu)ltac:(unfold Yo;rewrite G;exact End)Hi(fun a H=>Small a(or_intror H))Next).
Qed.
End QaNh.

Module Qaz.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE Qab QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK Qey QaNd Qby Qdm QaNh.
Definition YE(base:word 64):=YbAF[YaF] (YbAF block_rows(Yab base(n2w 80))).
Lemma YcTA r:List.In r(block_rows++[YaF]) ->
(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64.
Proof. cbn[block_rows List.app List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
Theorem YcTB {F}(s t:state 64 F)ret:
mapped s ->Y8 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord(YE base)).
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)
as(u&last&Path&At&_&Whole).
destruct(YfH _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(YvZ _ YcQt(before_mark YHz root)
ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaL in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaD(Ylk(strlit "bs")80)YAZ u last ret eq_refl Whole)
as(mid&Alloc&Init).
destruct(Ysj u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yab base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yo mid h)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YQ _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yap _ _ block_state_unchanged_by_tables(YAZ,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(YcO _ _ _ _ _ _ Init)as(y&Store&Tail).
destruct(Ybj _ _ _ _ Store)as(_&Gy).
destruct(YcT9(strlit "bs")block_rows Ybnf y last h ret(YQ _ _ _ _ Store Mm)
ltac:(unfold Yo;rewrite Gy;exact H)High(fun r In=>YcTA r(List.in_or_app _ _ _(or_introl In)))Tail)as(q&Mq&Hq&Hiq&Extra).
destruct(YcO _ _ _ _ _ _ Extra)as(v&Z1&Rest);destruct(YcO _ _ _ _ _ _ Rest)as(w&Z2&One).
destruct(Ybj _ _ _ _ Z1)as(_&G1);destruct(Ybj _ _ _ _ Z2)as(_&G2).
destruct(YcT9(strlit "bs") [YaF]journal_tail w last(YbAF block_rows h)ret
(YQ _ _ _ _ Z2(YQ _ _ _ _ Z1 Mq))ltac:(unfold Yo;rewrite G2,G1;exact Hq)Hiq
(fun r In=>YcTA r(List.in_or_app _ _ _(or_intror In)))One)as(end_&Me&He&Hie&J).
pose proof(YcT0 end_ last _ ret Me He Hie J)as Buf.
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G2';change(globals t=globals last)in G2'.
exists base;rewrite G2';exact(conj Binding Buf).
Qed.
End Qaz.

Module QcE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QaNe Qaz.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=
Yzt s hp tab 20 24 YzV/\w2n tab+88<=w2n(YE bs) /\
Yzt s(YE bs)tab 20 24 YzV.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:
bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E&Bound&Tight)Grow Dom Cells;split;[exact(YNo _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(YNo _ _ _ _ _ _ _ _ Tight(N.le_refl _)Dom Cells)]].
Qed.
Definition Ycz {F}(s:state 64 F)(hp:word 64):=exists bs tab,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\
w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\bounded_empty_read s hp bs tab.
Lemma Yp6 {F}(s t:state 64 F)(hp next:word 64):
Ycz s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycz t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow G Dom Mem.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Theorem YcTC input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->
exists hp,Yo st hp/\w2n hp<=w2n Yz/\Ycz st hp.


Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcRu _ _ _(path_mapped _ _ _ _ M E) (YbKz input ctxt s0 k D _ E)Run)as(owner&hp&G&OwnerLow&H&_&Limit&Rows).
destruct(YcSz start _ _ _ M(Yae _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
pose proof(YbKz input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(YcT2 _ _ _ Mi Ar Run)as(bs&lo&buf&B2&Key&Old&block&frontier&Below& (Slot&Room&Table) &Bound&_).
rewrite G in B2;injection B2 as<-.
destruct(YcTB _ _ _ Mi Ar Run)as(bs&B2&Address);rewrite G in B2;injection B2 as<-.
rewrite Key in Address;injection Address as Eq.
destruct(YcPr start _ _ _ M(Yae _ _ _ D)E Run)as(w&K&stop&Ptr&Floor&Fits);change(FLOOKUP(globals last)sk_key=Some(ValWord w))in K;rewrite Key in K;injection K as<-.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp;split;[exact H|split;[lia|]];exists owner,block;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]].
split;[apply(YNo _ _ _ hp _ _ _ _ Table ltac:(lia)eq_refl);reflexivity|].
rewrite<-Eq;split;[lia|apply(YNo _ _ _ buf _ _ _ _ Table Bound eq_refl);reflexivity].
Qed.

Import Qfz QaT Qbk QeL QbE.
End QcE.

Module QHj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE.
Definition YED {F}(s:state 64 F)(hp bs tab:word 64):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\
w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\
(Yzt s hp tab 20 24 YzV \/YHe s hp tab 20 24).
End QHj.

Module Q7D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno QcE Qek Qan QHj.
Theorem YcTD {F}(s t:state 64 F)hp bs tab ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 72 tab ->
w2n YG<=w2n bs ->w2n bs+80<=w2n tab ->w2n tab+88<=w2n hp ->
Yzt s hp tab 20 24 YzV ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\YED t hp bs tab.
Proof.
intros M B Slot Low Gap Fit Initial Run.
destruct(YcPa s t bs tab hp 20 24 ret M B Slot Initial Run)as(G&Live&_).
split;[exact G|split;[rewrite G;exact B|split]].
- destruct(YoQ s t bs tab ret(proj1 M)B Slot Run)as(en&fin&v&key&Entry&Exit&_&T&K&V&Body).
change(Yzt(Yl s)hp tab 20 24 YzV)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell.
change(memory(Yl t)(bs+n2w 72)%w=memory(Yl s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
refine(YbcK en fin tab(n2w 1)20 24 ks ns ord(n2w 0)(2*half)_ v Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Body _ _).
left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Low(conj Gap(conj Fit(or_intror Live)))).
Qed.
End Q7D.

Module Q8B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2.
Theorem YcTE {F}(s t:state 64 F)bs tab hp key ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 72 tab ->
88<=w2n bs ->w2n bs+80<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
YHe s hp tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->
(forall ks ns ord cap pos next,YvD s tab ks ns ord 20 24 cap pos next ->YoP tab hp ks ns ord cap 24 key 20) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yan t bs 72 tab/\YHe t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Q Run.
destruct(YoQ s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&v&actual&Entry&Exit&Addr&T&K&V&Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YHe(Yl s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,YvD en tab ks ns ord 20 24 cap pos next ->YoP tab hp ks ns ord cap 24 key 20).
{ intros ks ns ord cap pos next R;apply(Q ks ns ord cap pos next);change(YvD(Yl s)tab ks ns ord 20 24 cap pos next);rewrite<-Entry;exact R. }
destruct(Yblc en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold Yky;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yap(strlit "bs")setter_member(proj1(YcQz _(or_intror eq_refl))) (Yh guestFn_record_pre_state_read,s) (proj1 M) (proj2(YcQz _(or_intror eq_refl)))_ _ Run);exact Bs.
- split;[|change(YHe(Yl t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell;change(memory(Yl t)(bs+n2w 72)%w=memory(Yl s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yble en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v bs 80 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold Yky;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YnB,YU;repeat split;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q8B.

Module Q73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL.
Definition YcTF {F}(s:state 64 F)hp tab key:=forall ks ns ord cap pos next,
YvD s tab ks ns ord 20 24 cap pos next ->YoP tab hp ks ns ord cap 24 key 20.
Lemma YcTG {F}(s:state 64 F)hp tab key:w2n key+27<=w2n tab ->w2n tab<=w2n hp ->YcTF s hp tab key.
Proof.
intros Older Fit ks ns ord cap pos next Ready;pose proof Ready as((Layout&_) &_);pose proof Layout as(_&Gap&_).
split;[apply Ybkx;lia|split;[lia|apply(Ybkz s tab ks ns ord pos 20 24 cap key Layout);[apply Ybkx;lia|lia]]].
Qed.
Theorem YcTH {F}(s t:state 64 F)hp bs tab key ret:
mapped s ->YED s hp bs tab ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Ya s(strlit "addr")key ->YcTF s hp tab key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\YED t stop bs tab.
Proof.
intros M(B&S&Low&Gap&Fit& [Empty|Live])Hp A Hi K Q Run.
- destruct(YcTD s t hp bs tab ret M B S Low Gap Fit Empty Run)as(G&L).
exists hp;split;[unfold Yo;rewrite G;exact Hp|split;[exact A|split;[lia|exact L]]].
- assert(88<=w2n YG/\ sourceBase<=w2n YG)by(vm_compute;split;discriminate).
destruct(YcTE s t bs tab hp key ret M B S ltac:(lia)Gap ltac:(lia)Fit Live Hp A Hi K Q Run)as(stop&P&Al&Lim&Bt&St&Lt).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|unfold YED;split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[lia|right;exact Lt]]]]]]]].
Qed.
End Q73.

Module QkZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qio Qlb QkH Qc1 QdS Qaf Qav QHj QcE Qbc QdI Qan.
Definition Yx4 {F}(s:state 64 F)(hp bs tab:word 64)(owns:word 64->N->Prop):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\
w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\
(forall base bytes,owns base bytes ->YU base bytes bs 80) /\
(Yzt s hp tab 20 24 owns \/YGN s hp tab 20 24(YvH owns tab 24)).
Lemma YcTI {F}(s t:state 64 F)base bytes seg len a:
YdH s t(w2n base)bytes ->YU base bytes seg len ->
YB seg len a ->memory t a=memory s a.
Proof. intros Keep[A|B] [Low High];apply Keep;lia. Qed.
Theorem YcTJ {F}(s t:state 64 F)hp bs tab owns base bytes:
Yx4 s hp bs tab owns ->owns base bytes ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n base)bytes ->
Yx4 t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Outside&Shape)Member G Dom End Keep.
assert(Cell:forall ptr off len,YU base bytes ptr len ->off+8<=len ->w2n ptr+len<=w2n hp ->
Yj t ptr off=Yj s ptr off).
{ intros ptr off len Away Bound Room;unfold Yj;apply(YcTI _ _ _ _ _ _ _ Keep Away).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|rewrite(Cell bs 72 80(Outside _ _ Member)ltac:(lia)ltac:(lia));exact Slot]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Sep&Ready&Count&Twice&Min&Ak&An&Ao&Hi)].
- left;pose proof Empty as(ks&ns&ord&half&_&_&_&_&_&_&_&_&Sep).
apply(YNo s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;apply(Cell tab off 88(proj1(Sep _ _ Member)));lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Yblm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold Yky;lia)Dom End).
destruct(Sep _ _ Member)as(A&Bk&C&O);intros seg len a Segment In.
apply(YcTI _ _ _ _ seg len _ Keep);[destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption|exact In].
Qed.
Theorem YcTK {F}(s t:state 64 F)hp bs tab owns buf ret:
Yx4 s hp bs tab owns ->owns buf 64 ->mapped s ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
Yx4 t hp bs tab owns.
Proof.
intros Layout Member M G Room Run;destruct(Yjp s t buf ret(proj1 M)G ltac:(lia)Run)as(Gl&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&End&_).
apply(YcTJ s t hp bs tab owns buf 64 Layout Member);[rewrite Gl;reflexivity|exact D|exact End|].
intros a[A|B];apply Keep;lia.
Qed.
Lemma YcTL {F}(s:state 64 F)limit hp(owns:word 64->N->Prop):
Ycz s limit ->w2n limit<=w2n hp ->
(forall b n,owns b n ->w2n limit<=w2n b) ->exists bs tab,Yx4 s hp bs tab owns.
Proof.
intros(bs&tab&Bs&Slot&Low&Gap&Fit& (ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_) &_)Grow Above.
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split]]]]].
- intros b n Member;right;specialize(Above _ _ Member);lia.
- left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros b n Member;specialize(Above _ _ Member);pose proof Lay as((_&Nend&_) &_&Kend&_).
unfold YnB;repeat split;right;lia.
Qed.
End QkZ.

Module Q4K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ.
Lemma YcTM {F}(s:state 64 F)hp bs tab owns:
Yx4 s hp bs tab owns ->YED s hp bs tab.
Proof.
intros(B&S&Lo&Gap&Fit&_&Shape);split;[exact B|split;[exact S|split;[exact Lo|split;[exact Gap|split;[exact Fit|]]]]].
destruct Shape as[(ks&ns&ord&h&Lay&Head&Zero&Min&Ak&An&Ao&End&_)|(ks&ns&ord&h&pos&next&_&Live)].
- left;exists ks,ns,ord,h;split;[exact Lay|split;[exact Head|split;[exact Zero|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n H;contradiction.
- right;exists ks,ns,ord,h,pos,next;exact Live.
Qed.
Theorem YcTN {F}(s t:state 64 F)hp bs tab key ret owns:
mapped s ->Yx4 s hp bs tab owns ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
Ya s(strlit "addr")key ->YcTF s hp tab key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\Yx4 t stop bs tab owns.
Proof.
intros M L Hp Ah Hi Bounds Key Query Run.
destruct(YcTH s t hp bs tab key ret M(YcTM _ _ _ _ _ L)Hp Ah Hi Key Query Run)as(stop&Ptr&Al&Span&Bt&St&Low&Gap&Fit&_).
destruct L as(B&Slot&_&_&_&Outside&Table).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Span|split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[exact Outside|right]]]]]]]]].
destruct(YoQ s t bs tab ret(proj1 M)B Slot Run)as(en&fin&v&actual&Entry&Exit&Addr&T&K&V&Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
assert(Hf:Yo fin stop)by(change(Yo(Yl t)stop)in Ptr;rewrite Exit in Ptr;exact Ptr).
change(YGN(Yl t)stop tab 20 24(YvH owns tab 24));rewrite Exit.
destruct Table as[Empty|Live].
- change(Yzt(Yl s)hp tab 20 24 owns)in Empty;rewrite<-Entry in Empty.
destruct(Ybln en fin tab hp 20 24 owns key(n2w 1)v Empty Bounds He Hi Me T K V Body)as(P&R&_).
unfold Yo in P,Hf;rewrite Hf in P;injection P as<-;exact R.
- change(YGN(Yl s)hp tab 20 24(YvH owns tab 24))in Live;rewrite<-Entry in Live.
assert(Base:sourceBase<=w2n tab)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yblb en fin tab hp key(Word(n2w 1))v 20 24 3 _ Live
ltac:(intros ks ns ord cap ns' ord' Sep Nodes Order b len H;destruct(Sep b len H)as(Header&_);destruct(Bounds b len H)as(_&_&End);split;[exact Header|split;[left;lia|split;left;lia]])
He Ah Hi Base ltac:(unfold Yky;lia)eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(Query ks ns ord cap pos next);change(YvD(Yl s)tab ks ns ord 20 24 cap pos next);rewrite<-Entry;exact Ready)
Me T K V Body)as(q&P&_&_&R).
unfold Yo in P,Hf;rewrite Hf in P;injection P as<-;exact R.
Qed.
End Q4K.

Module QaNi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Q73 Qeb.
Definition YcTO(lo hi:word 64) (keys nodes order:word 64)(cap:N):=w2n order+(cap+1)*8<=w2n lo \/w2n hi<=w2n keys.
Theorem YcTP {F}(s t:state 64 F)owner tab frontier hp key ct ce:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 8 tab ->
sourceBase<=w2n tab ->w2n tab+88<=w2n frontier ->w2n frontier<=w2n ct ->w2n ct+88<=w2n ce ->w2n ce<=w2n hp ->
YHe s frontier tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(YdX 8 "addr",s)=(None,t) ->
exists stop,Yo t stop/\YGN t stop tab 20 24(YcTO ct ce).
Proof.
intros M Ts Slot Base Fit Older Ct Limit Live Hp Ah Hi K Old Run.
destruct(Yk9 s t _ _ owner tab key(proj1 M)Ts Slot K Run)as(en&fin&v&T&Key&Value&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YHe(Yl s)frontier tab 20 24)in Live;rewrite<-Entry in Live.
assert(Owned:YGN en hp tab 20 24(YcTO ct ce)).
{ destruct Live as(ks&ns&ord&half&pos&next&R&N&Twice&Min&Ak&An&Ao&End).
exists ks,ns,ord,half,pos,next;split;[left;lia|split;[exact R|split;[exact N|split;[exact Twice|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]]]. }
destruct(Yblb en fin tab hp key(Word(n2w 1))v 20 24 3(YcTO ct ce)Owned
ltac:(intros;right;lia)He Ah Hi Base ltac:(unfold Yky;lia)eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(YcTG en hp tab key Old ltac:(lia)ks ns ord cap pos next Ready))
Me T Key Value Body)as(stop&H&Al&Bounds&Out).
exists stop;split;[change(Yo(Yl t)stop)|change(YGN(Yl t)stop tab 20 24(YcTO ct ce))];rewrite Exit;assumption.
Qed.
End QaNi.

Module Q8C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qio Qlb QkH Qc1 QdS Qaf Qav QHj QcE QaNi.
Lemma YcTQ {F}(s t:state 64 F)tab hp P:
YGN s hp tab 20 24 P ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YGN t hp tab 20 24 P.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)Dom Byte Keep.
exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Yblm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Range)Ak eq_refl ltac:(unfold Yky;lia)Dom Byte).
intros seg bytes a Member(Start&Last);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)hp Lay End seg bytes Member)as Z.
pose proof Lay as((NF&NE&_) &KF&KE&_);apply Keep;destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Q8C.

Module QaNj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C.
Definition YcTR(low high b:word 64)(bytes:N):=88<=w2n b/\24<=bytes/\w2n low<=w2n b/\w2n b+bytes<=w2n high.




Lemma YcTS {F}(s t:state 64 F)hp bs tab owns:
Yx4 s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yx4 t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YNo s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcTQ s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End QaNj.

Module Qa5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj Qio Qlb.
Import alignment.
Import QcC QdM QcN QaQ Qfj Qdj QaH.
Record table_arrays:={array_keys:word 64;array_nodes:word 64;array_order:word 64;array_half:N}.
Definition YcZ a:=2*array_half a.
Definition YJQ tab stride a:=YtE tab(array_keys a)(array_nodes a)(array_order a)(YcZ a)stride.
Definition YYq {F}(s:state 64 F)(hp tab:word 64)size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcZ a in
1<=array_half a/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n hp/\
((YdE s tab ks ns ord(n2w 0)size stride cap/\Ydf s tab(n2w 0)(n2w 1)cap stride/\Yd6 s tab) \/
exists pos next,YvD s tab ks ns ord size stride cap pos next/\0<w2n next<=cap/\w2n next=2*w2n pos).
Lemma Yha {F}(s:state 64 F)hp tab size stride a:
YYq s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,YJQ tab stride a b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Low Str.
assert(L:exists pos,YdE s tab(array_keys a)(array_nodes a)(array_order a)pos size stride(YcZ a)).
{ destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcZ in*;repeat split;nia.
Qed.
Lemma YfF {F}(s t:state 64 F)hp stop tab size stride lanes a:
YYq s hp tab size stride a ->w2n hp<=w2n stop ->Yky size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,YJQ tab stride a b n ->YB b n cell ->memory t cell=memory s cell) ->
YYq t stop tab size stride a.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Grow Width Lanes Dom Byte Same.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]].
destruct Shape as[(Layout&Head&Empty)|(p&q&Ready&Range&Twice)].
- left;pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Cell:forall i,i<=80 ->Yj t tab i=Yj s tab i).
{ intros i B;unfold Yj;apply(Same tab 88 _(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt(array_nodes a));lia);lia. }
assert(Slot:forall i v,i<=80 ->Yan s tab i v ->Yan t tab i v).
{ intros i v B[D V];split;[now rewrite Dom|now rewrite Cell]. }
split.
+pose proof(proj1 Layout)as R;unfold YdE;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+split;[intros i v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head i v Cases)]|unfold Yd6;rewrite Cell by lia;exact Empty].
- right;exists p,q;split;[exact(Yblm s t tab _ _ _ size stride lanes _ p q Ready(proj2 Range)Ak Lanes Width Dom Byte Same)|auto].
Qed.
End Qa5.

Module QsT.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC QO0 QaCN Qsp QxG QgP.
Definition YrG(slots:list(word 64)):=hd(n2w 0)slots.
Fixpoint pool_links {F}(s:state 64 F)nodes(slots:list(word 64)):Prop:=
match slots with[]=>True|i::rest=>Yfq s nodes i 0(YrG rest) /\pool_links s nodes rest end.
Definition Yu9 {F}(s:state 64 F)tab nodes(frontier:word 64) (live:word 64->Prop)slots:=
Yan s tab 72(YrG slots) /\NoDup slots/\
Forall(fun i:word 64=>0<w2n i<w2n frontier/\~live i)slots/\pool_links s nodes slots.
Definition Ytz(count frontier:word 64)(slots:list(word 64)):=
w2n frontier=(if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots).
Lemma YcTT {F}(s t:state 64 F)nodes slots:
pool_links s nodes slots ->(forall i,List.In i slots ->memory t(YbO nodes i(n2w 0))=memory s(YbO nodes i(n2w 0))) ->
pool_links t nodes slots.
Proof.
induction slots as[|i rest IH];intros L Frame;[exact I|].
destruct L as(Head&Tail);split;[unfold Yfq in*;rewrite Frame by(now left);exact Head|].
apply IH;[exact Tail|intros j J;apply Frame;now right].
Qed.
Theorem YcTU {F}(s t:state 64 F)tab nodes frontier live i rest cap ret:
Yu9 s tab nodes frontier live(i::rest) ->Yvc tab nodes cap ->w2n frontier<=cap+1 ->
Yan s tab 40 nodes ->memaddrs s(YbO nodes i(n2w 0)) ->code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i/\globals t=globals s/\ ~List.In i rest/\ ~live i/\
Yu9 t tab nodes frontier live rest/\forall a,a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros([D H] &Dist&All&Link&Tail)Sep N Ns Access Code T Run.
inversion Dist as[|? ? Fresh Unique];subst.
inversion All as[|? ? [Inside Dead]Other];subst.
assert(NZ:i<>n2w 0)by(intro E;subst i;change(0<0<w2n frontier)in Inside;lia).
destruct(YbVx s t tab i ret T D H NZ Run)as(-> &Frame).
destruct(YbbR s t tab nodes i(YrG rest)_ Code Ns(conj Link Access)T D H NZ Run)as(G&Top).
split;[reflexivity|split;[exact G|split;[exact Fresh|split;[exact Dead|split;[|exact Frame]]]]].
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|exact Top]|].
split;[exact Unique|split;[exact Other|]];apply(YcTT s t nodes rest Tail).
intros j J;rewrite Forall_forall in Other;specialize(Other j J);apply Frame;intro E.
apply(Yy7 tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E.
Qed.
End QsT.

Module QSf.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC QO0 QaCN Qsp QxG QgP QsT QRX.
Lemma YcTV(m:word 64->word_lab 64)addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Fixpoint check_pool_nodes(m:word 64->word_lab 64)(nodes frontier:word 64)(live:word 64->bool)(slots:list(word 64)):bool:=
match slots with[]=>true|i::rest=>
(0<?w2n i) && (w2n i<?w2n frontier) &&negb(live i) &&
negb(existsb(fun j=>bool_decide(i=j))rest) &&
bool_decide(theWord(m(YbO nodes i(n2w 0)))=YrG rest) &&
check_pool_nodes m nodes frontier live rest end.
Lemma YcTW(i:word 64)rest:
negb(existsb(fun j=>bool_decide(i=j))rest)=true<->~List.In i rest.
Proof.
rewrite Bool.negb_true_iff;split.
- intros No In;assert(Yes:existsb(fun j=>bool_decide(i=j))rest=true)
by(apply existsb_exists;exists i;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
- intros Not;destruct(existsb _ rest)eqn:E;[|reflexivity];apply existsb_exists in E as(j&J&Eq).
apply bool_decide_spec in Eq;subst j;contradiction.
Qed.
Theorem YcTX {F}(s:state 64 F)nodes frontier live slots:
check_pool_nodes(memory s)nodes frontier live slots=true<->
NoDup slots/\Forall(fun i:word 64=>0<w2n i<w2n frontier/\~(live i=true))slots/\pool_links s nodes slots.
Proof.
induction slots as[|i rest IH];cbn[check_pool_nodes pool_links].
- split;[intros;split;[constructor|split;constructor]|reflexivity].
- rewrite !Bool.andb_true_iff,YcTW,!N.ltb_lt,Bool.negb_true_iff,IH.
split.
+intros(Ch&Uni&Safe&Links);destruct Ch as[[[[L U]Dead]Fresh]Link].
apply bool_decide_spec in Link;split;[now constructor|split;[constructor;[split;[lia|congruence]|exact Safe]|]].
split;[unfold Yfq;rewrite<-(Link);apply YcTV|exact Links].
+intros(Uni&Safe&Lk&More);inversion Uni as[|? ? Fresh Unique];subst;inversion Safe as[|? ? [[L U]Dead]Valid];subst.
assert(B:live i=false)by(destruct(live i);auto;contradiction).
assert(Link:bool_decide(theWord(memory s(YbO nodes i(n2w 0)))=YrG rest)=true)
by(apply bool_decide_spec;unfold Yfq in Lk;rewrite Lk;reflexivity).
tauto.
Qed.
Definition YcTY(m:word 64->word_lab 64)(tab nodes count frontier:word 64)live slots:=
bool_decide(theWord(m(tab+n2w 72)%w)=YrG slots) &&
(w2n frontier=? (if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots)) &&
check_pool_nodes m nodes frontier live slots.
Theorem YcTZ {F}(s:state 64 F)tab nodes count frontier live slots:
memaddrs s(tab+n2w 72)%w ->
(YcTY(memory s)tab nodes count frontier live slots=true<->
Yu9 s tab nodes frontier(fun i=>live i=true)slots/\Ytz count frontier slots).
Proof.
intro D;unfold YcTY;rewrite !Bool.andb_true_iff,N.eqb_eq,YcTX.
split.
- intros(Pair&Unique&Ok&Links);destruct Pair as[Head Bal];apply bool_decide_spec in Head.
split;[split;[split;[exact D|unfold Yj;rewrite<-Head;apply YcTV]|auto]|exact Bal].
- intros(([Domain H] &Unique&Ok&Links) &Bal);split;[split;[apply bool_decide_spec;unfold Yj in H;rewrite H;reflexivity|exact Bal]|auto].
Qed.
End QSf.

Module Qfi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj Qio Qlb.
Import alignment.
Import QcC QaQ Qfj QaH Qa5 QBa QJn QsT QSf QfK QdM QcN Qlj Qdj.
Definition YYd {F}(s:state 64 F)(hp tab:word 64)size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcZ a in
1<=array_half a/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n hp/\
exists pos next live slots,YdE s tab ks ns ord pos size stride cap/\Ydf s tab(YrG slots)next cap stride/\
Yu9 s tab ns next live slots/\Ytz pos next slots/\0<w2n next<=cap/\
(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0/\Yd6 s tab/\forall i,~live i) \/(0<w2n pos/\exists root tag,YuM s tab ns ord root size pos cap live tag(fun i=>Qlj.slot_address ks i stride))).
Lemma YcTa {F}(s:state 64 F)tab ns next cap stride live:
Ydf s tab(n2w 0)next cap stride ->Yu9 s tab ns next live[].
Proof.
intros H;split;[exact(H 72 _(or_introl eq_refl))|split;[constructor|split;constructor]].
Qed.
Theorem YJg {F}(s:state 64 F)hp tab size stride a:
YYq s hp tab size stride a ->YYd s hp tab size stride a.
Proof.
intros(Min&Ak&An&Ao&End&Shape);split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(Layout&Head&Empty)|(pos&next& ((Layout&Head) &root&live&tag&Idx&Bound) &Range&Twice)].
- exists(n2w 0),(n2w 1),(fun _:word 64=>False),([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YcTa;exact Head|split;[reflexivity|]]]].
split;[change(0<1<=2*array_half a);lia|split;[intros i Bad;contradiction|left;auto]].
- exists pos,next,live,([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YcTa;exact Head|]]].
assert(P:0<w2n pos)by lia;assert(Nz:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);split;[unfold Ytz;rewrite Nz;change(w2n next=2*w2n pos+0);lia|].
split;[exact Range|split;[exact Bound|right;split;[exact P|exists root,tag;exact Idx]]].
Qed.
Lemma YcTb {F}(s:state 64 F)hp tab size stride a:
YYq s hp tab size stride a ->Yj s tab 72=panSem.Word(n2w 0).
Proof.
intros(_&_&_&_&_& [(L&Head&_)|(p&q& ((_&Head) &_) &_)]);
exact(proj2(Head 72 _(or_introl eq_refl))).
Qed.
Lemma YcTc {F}(s:state 64 F)hp tab ns size stride a next live leaf slots:
leaf<>n2w 0 ->Yu9 s tab ns next live(leaf::slots) ->~YYq s hp tab size stride a.
Proof.
intros Nz((D&H) &_)Fresh;pose proof(YcTb s hp tab size stride a Fresh)as Old;rewrite Old in H;injection H as Eq;apply Nz;exact(eq_sym Eq).
Qed.
End Qfi.

Module QSI.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import Qlb QeT QcC QO0 QaCN Qsp QxG QgP QsT QRX.
Theorem YcTd {F}(s t:state 64 F)tab nodes root bytes cap next slots:
Yu9 s tab nodes next(fun i=>i=root)slots ->Ytz(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap+1 ->Yvc tab nodes cap ->
code s=Yi ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->
Yan s tab 40 nodes ->Yan s tab 56 root ->Yan s tab 24(n2w 1) ->
YqV s nodes(bytes*n2w 8)%w(fun i=>i=root)(fun _=>(bytes*n2w 8)%w) ->
Yfq s nodes root 16(n2w 0) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yan t tab 24(n2w 0) /\Yan t tab 56(n2w 0) /\
Yu9 t tab nodes next(fun _=>False)(root::slots) /\Ytz(n2w 0)next(root::slots).
Proof.
intros(Free&Unique&All&Links)Bal Iroot Max Sep C T Len Nodes Root Count Tree Back Run.
destruct(YbWy s t tab nodes root bytes(YrG slots)cap C T Sep ltac:(lia)Len Nodes Root Count Free Tree Back Run)
as(Zero&Empty&Head&Link&Frame).
split;[exact Zero|split;[exact Empty|split]].
- split;[exact Head|].
rewrite Forall_forall in All;split.
+constructor;[intro H;exact(proj2(All root H)eq_refl)|exact Unique].
+split.
*constructor;[split;[exact Iroot|auto]|rewrite Forall_forall;intros j J;split;[exact(proj1(All j J))|auto]].
*split;[exact Link|apply(YcTT s t nodes slots Links)].
intros j J;destruct(All j J)as(R&Diff);apply Frame.
1:exact(fun E=>Yy7 tab nodes cap j(n2w 0)24 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>Yy7 tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>Yy7 tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
intro E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
destruct Sep as(_&Safe&_);rewrite(Yq7 nodes j(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity)),(Yq7 nodes root(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity))in E;lia.
- unfold Ytz in*;change(w2n next=2+N.of_nat(length slots))in Bal.
change(w2n next=1+N.of_nat(S(length slots)));lia.
Qed.
End QSI.

Module QhZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj Qio Qlb.
Import alignment.
Import QcC QdM QcN QaQ Qfj Qdj QaH Qa5.
Definition YcTe(owns:word 64->N->Prop)tab stride a:=
YvH owns tab stride(array_keys a)(array_nodes a)(array_order a)(YcZ a).
Lemma YcTf {F}(s:state 64 F)hp tab size stride owns:
YGN s hp tab size stride(YvH owns tab stride) ->
exists a,YYq s hp tab size stride a/\YcTe owns tab stride a.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Range&Twice&Min&Ak&An&Ao&End).
exists(Build_table_arrays ks ns ord half);split;[|exact Sep];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;auto]]]]].
Qed.
Theorem YcTg {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
YYq s hp tab size stride a ->YcTe owns tab stride a ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycy key size cell ->exists b n,owns b n/\YB b n cell) ->
w2n key+size<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n tab ->
Yky size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YYq t stop tab size stride new/\YcTe owns tab stride new/\
forall b n cell,owns b n ->YB b n cell ->memory t cell=memory s cell.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay&Head&Empty)|(p&q&Ready&Range&Twice)].
- assert(E:Yzt s hp tab size stride owns).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj Lay(conj Head(conj Empty(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))). }
destruct(Ybln s t tab hp size stride owns key value ret E Bounds H High M T K V Run)as(Ht&R&Frame).
destruct(YcTf _ _ _ _ _ _ R)as(new&Post&S).
exists hp,new;exact(conj Ht(conj A(conj(conj(N.le_refl _)High)(conj Post(conj S Frame))))).
- assert(L:YGN s hp tab size stride(YvH owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
destruct(Ybli s t tab hp key value ret size stride lanes owns L Bounds Query Fit H A High Base Width Str M T K V Run)
as((stop&P&Al&Span&R) &Frame).
destruct(YcTf _ _ _ _ _ _ R)as(new&Post&S);exists stop,new;exact(conj P(conj Al(conj Span(conj Post(conj S Frame))))).
Qed.
End QhZ.

Module Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj Qio Qlb.
Import alignment.
Import QcC QdM QcN QaQ Qfj Qdj QaH Qa5 QhZ.
Record table_instance:={Yx:word 64;Yau:N;table_lanes:N;table_arrays_at:table_arrays}.
Definition table_stride r:=8*table_lanes r.
Definition YZ r:=YJQ(Yx r)(table_stride r)(table_arrays_at r).
Definition YaB {F}(s:state 64 F)hp r:=
sourceBase<=w2n(Yx r) /\Yky(Yau r) /\8<=table_stride r/\
YYq s hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r).
Definition Yav(F:word 64->N->Prop)r:=forall b n c k,F b n ->YZ r c k ->YU b n c k.
Lemma Yfg owns r:Yav owns r<->YcTe owns(Yx r)(table_stride r)(table_arrays_at r).
Proof.
split.
- intros A b n Own;unfold YnB;repeat split;apply(A b n _ _ Own);unfold YZ,YJQ,YtE;auto 6.
- intros A b n c k Own Seg;destruct(A b n Own)as(Head&Keys&Nodes&Ord);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
Lemma YDt r q:Yav(YZ r)q ->Yav(YZ q)r.
Proof. intros A b n c k B C;destruct(A c k b n C B);unfold YU;auto. Qed.
Definition YdP {F}(s:state 64 F)hp(owns:word 64->N->Prop)rows:=
(forall r,List.In r rows ->YaB s hp r/\Yav owns r) /\
forall r q,List.In r rows ->List.In q rows ->Yx r<>Yx q ->Yav(YZ q)r.
Definition YmT(owns:word 64->N->Prop)rows(b:word 64)(n:N):Prop:=
owns b n \/exists r,List.In r rows/\YZ r b n.
Definition YdA r a:=Build_table_instance(Yx r)(Yau r)(table_lanes r)a.
Theorem YcTh {F}(s t:state 64 F)hp owns r rows key value ret:
YdP s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycy key(Yau r)cell ->exists b n,YmT owns rows b n/\YB b n cell) ->
w2n key+Yau r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YdP t stop owns(YdA r new::rows) /\
forall b n a,YmT owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros(Items&Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as((Base&Width&Wide&Rep) &Sep).
assert(Full:Yav(YmT owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,YmT owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(Yha _ _ _ _ _ _ R B Str b n Seg). }
destruct(YcTg s t hp(Yx r)(Yau r)(table_stride r)(table_lanes r)(table_arrays_at r)(YmT owns rows)key value ret
Rep(proj1(Yfg _ _)Full)Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop&a&P&Al&Span&New&S&Frame).
set(fresh:=YdA r a).
assert(Apart:Yav(YmT owns rows)fresh)by(apply(proj2(Yfg _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[|exact Frame]]]].
split.
- intros q[<-|In].
+split;[exact(conj Base(conj Width(conj Wide New)))|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(YfF s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YDt;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Qas.

Module QTf.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Theorem YcTi {F}(s t:state 64 F)hp tab a size stride root next slots:
let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let cap:=YcZ a in
1<=array_half a ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
YdE s tab keys nodes order(n2w 1)size stride cap ->
Ydf s tab(YrG slots)next cap stride ->
Yu9 s tab nodes next(fun i=>i=root)slots ->Ytz(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap ->Yan s tab 56 root ->
YqV s nodes(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) ->
Yfq s nodes root 16(n2w 0) ->code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YYd t hp tab size stride a/\
YcTY(memory t)tab nodes(n2w 0)next(fun _=>false)(root::slots)=true/\
~YYq t hp tab size stride a.
Proof.
intros keys nodes order cap Min Ak An Ao End(R&KL&KR&_&Width&Len&Str&Keys&Ns&Count&Ord)
H Pool Bal Range Limit Root Tree Back Code T Run.
assert(Sep:Yvc tab nodes cap)by(destruct R as(Lo&NR&OR);pose proof(w2n_lt order);unfold Yvc;split;[lia|split;[lia|auto]]).
destruct(YcTd s t tab nodes root(n2w size)cap next slots Pool Bal Range ltac:(lia)Sep Code T Len Ns Root Count Tree Back Run)
as(Zero&Empty&New&Balanced).
destruct(YbWy s t tab nodes root(n2w size)(YrG slots)cap Code T Sep ltac:(lia)Len Ns Root Count(proj1 Pool)Tree Back Run)
as(_&_&Free&_&Frame).
assert(Keep:forall off w,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Low D24 D56 D72[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Valid|unfold Yj;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply Ydn in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity].
exact(Yy7 tab nodes cap root(n2w 0)off Sep ltac:(lia)ltac:(reflexivity)Low). }
split.
- split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),next,(fun _:word 64=>False),(root::slots);split.
+change(YdE t tab keys nodes order(n2w 0)size stride cap).
unfold YdE;repeat first[assumption|solve[change(0<=cap);lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
+split.
*intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact Free|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply H;auto 8]].
*split;[exact New|split;[exact Balanced|split;[change(0<w2n next<=cap);lia|split;[intros i Bad;contradiction|left;split;[reflexivity|split;[exact(proj2 Empty)|tauto]]]]]].
- split.
+apply(proj2(YcTZ t tab nodes(n2w 0)next(fun _=>false)(root::slots)(proj1 Free))).
split;[|exact Balanced];destruct New as(Head&Unique&All&Links);split;[exact Head|split;[exact Unique|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros i[Bounds _];split;[exact Bounds|discriminate].
+eapply YcTc;[|exact New];intro Eq;rewrite Eq in Range;change(w2n(n2w 0:word 64))with 0 in Range;lia.
Qed.
End QTf.

Module QaV.
Import Base.
Import panSem.
Import QJ QfW.
Open Scope N_scope.
Lemma YaO {F} root(start:state 64 F)body entry:
reached root start body entry ->clock(snd(evaluate(root,start)))<=clock(snd(evaluate(body,entry))).
Proof. induction 1;[reflexivity|eapply N.le_trans;[exact IHreached|apply YD2;assumption]]. Qed.
End QaV.

Module Qf6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QdR QaB QQ7 Qb0 Qc5 QaN Qam QcS Qa7 QT Qaa QJ QN QY Q5L QU.
Open Scope N_scope.
Local Opaque Yi.
Definition constructor_tail:=match find_binding(strlit "hdr")attempt_body with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qf6.

Module QeD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition YUQ f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_general_purpose_requests";"process_checked_system_transaction";"process_unchecked_system_transaction"]).
Example header_excludes_system:forallb(YaG YHr YUQ)(functions guestAst)=true/\excludes_site YHr YUQ Yf0=true.
Proof. vm_compute;split;reflexivity. Qed.
End QeD.

Module Qgc.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad Qae QaS QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QaP QY QaK QaHK Qa7.
Definition YOr:=Seq(Yb8x 104 88)(Seq(Yb8x 112 96)copy_tail).
Definition YcTj(p:prog 64):=forall F(s t:state 64 F)hdr ret,
mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached p s YOr pre/\evaluate(YOr,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hdr/\FLOOKUP(locals pre)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\forall a,w2n a<w2n hdr ->memory pre a=memory s a.
Lemma YcTk:YcTj YOr.
Proof. intros F s t h ret M H B E;exists s,t;split;[apply reached_root|];auto. Qed.
Lemma YcTl addr val off q:Yyi(strlit "h")addr=Some off ->off<248 ->YcTj q ->
YcTj(Seq(Store addr val)q).
Proof.
intros Offset Small Tail F s t h r M H B E.
destruct(YcO _ _ _ _ _ _ E)as(u&S&R).
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite(proj1(Ybj _ _ _ _ S));exact H).
destruct(Tail F u t h r(YQ _ _ _ _ S M)Hu B R)as(pre&last&At&Run&Hp&Pl&Kept).
exists pre,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|].
split;[exact Run|];split;[exact Hp|];split;[rewrite Pl,(proj1(Ybj _ _ _ _ S));reflexivity|];intros a Lo;rewrite Kept by exact Lo.
exact(proj1(record_store _ 248 addr val off Offset Small F s u None h a M H B Lo S)).
Qed.
Lemma YcTm k sh args q:k<>strlit "h" ->k<>strlit "pl" ->YcTj q ->
YcTj(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne Npl Tail F s t h r M H B E.
destruct(Yyr _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&v&z&end_&Args&L&_&Call&Cont&Run).
rewrite(proj1 M)in L;pose proof(Ybn2 _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Run with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Hb:Ya bound(strlit "h")h)by(apply Yat;[exact Ne|exact H]).
destruct(Tail F bound end_ h r(YQ _ _ _ _ Call M)Hb B Run)as(pre&last&At&Pay&Hp&Pl&Keep).
exists pre,last;split;[eapply Yn;eassumption|];split;[exact Pay|];split;[exact Hp|];split.
- rewrite Pl;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a Lo;rewrite Keep by exact Lo;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Definition YcTn:=match byte_tail with Seq _ q=>q|_=>panLang.Skip end.
Theorem YcTo:YcTj YcTn.
Proof.
unfold YcTn,byte_tail,marked_tail;cbn[prefix_target Yb8v Yf0 Yh guestFn_payload_header body].
repeat first[exact YcTk|eapply YcTl;[reflexivity|vm_compute;reflexivity|]|apply YcTm;[discriminate|discriminate|]].
Qed.
End Qgc.

Module QaNk.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad Qae QaS QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QY QaK QaHK Qa7 Qc5 Qgc Q3F Qbc Qa1 Qcb QQ7 Qm2 QcS QaP.
Definition YcTp:=match Yf0 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Definition YcTq:=match YcTp with Seq _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.




Definition YcTr(p:prog 64):=forall F(s t:state 64 F)hdr a,mapped s ->Ya s(strlit "h")hdr ->
w2n hdr+248<=dimword 64 ->w2n a+8<=w2n hdr ->evaluate(p,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\memory t a=memory s a.
Lemma YcTs:YcTr(YFg(loc "h")(panLang.Const(n2w 248))).
Proof.
intros F s t hdr a M H B Lo E.
destruct(YPd s t(loc "h")(panLang.Const(n2w 248))hdr 248(proj1 M)H eq_refl eq_refl B E)as(L&G&Mem).
exact(conj L(conj G(Mem a(or_introl Lo)))).
Qed.
Lemma YcTt addr val off:Yyi(strlit "h")addr=Some off ->off<248 ->YcTr(Store addr val).
Proof.
intros Offset Small F s t hdr a M H B Lo E;destruct(record_store _ 248 addr val off Offset Small F s t None hdr a M H B ltac:(lia)E)as(Mem&G).
exact(conj(proj1(Ybj _ _ _ _ E))(conj G Mem)).
Qed.
End QaNk.

Module QaNl.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad Qae QaS QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QaP QY QaK QaHK Qa7 Qc5 Qgc Q3F Qbc Qa1 Qcb QQ7.
Definition YcTu:=discard "keccak256"[loc "tmp";panLang.Const(n2w 1);loc "oh"].
Example ommers_hash_site:byte_tail=Seq YcTu YcTn.
Proof. reflexivity. Qed.
End QaNl.

Module QaNm.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad QaS QlA QbK Qdo Qa3 QcK QaB Qdd QZ QAK Qah QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QaP QY QaK QaHK Qa7 Qcb Qa1 Qis Qae QaI3 Qaj QaHX Qaw QaZ.
Lemma YcTv {F}(start s t:state 64 F)root key tail n hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->
reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail)s ->
evaluate(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
globals b=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w n))) /\
w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
evaluate(tail,b)=(Some(panSem.Return ret),fin).
Proof.
intros M Ptr Bound Small Path Run;destruct(Yyr _ _ _ _ _ _ _ _ _ _ Path Run)
as(vs&pc&ls&rt&val&z&fin&Args&Look&_&Call&Cont&Body).
injection Args as<-. unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w n)val(proj1 M)eq_refl Call)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
specialize(Room Bound);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end.
split;[exact Cont|];split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|].
split;[exact Gl|];auto.
Qed.
End QaNm.

Module QaNn.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad Qae QaS QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QY QaK QaHK Qa7 Qc5 Qgc Q3F Qbc Qa1 Qcb QQ7 Qm2 QcS QaP.

Import QaNk.
Definition YcTw(p:prog 64):=forall F(s t:state 64 F)ret hdr,
mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached p s YcTq u/\mapped u/\locals u=locals s/\globals u=globals s/\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\evaluate(YcTq,u)=(Some(panSem.Return ret),last).
Lemma YcTx:YcTw YcTq.
Proof. intros F s t ret hdr M H Lo Fit E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YcTy x q:falls_through x=true ->YcTr x ->YcTw q ->YcTw(Seq x q).
Proof.
intros Fall Frame Tail F s t ret hdr M H Lo Fit E;destruct(YaD x q s t ret Fall E)as(v&X&R).
destruct(Frame F s v hdr(n2w 0)M H Fit ltac:(exact Lo)X)as(L&G&_).
assert(Hv:Ya v(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F v t ret hdr(YQ _ _ _ _ X M)Hv Lo Fit R)as(u&last&At&Mu&Lu&Gu&Keep&End).
exists u,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,X]|exact At]|].
split;[exact Mu|split;[congruence|split;[congruence|split;[|exact End]]]].
intros a Below;rewrite Keep by exact Below;exact(proj2(proj2(Frame F s v hdr a M H Fit Below X))).
Qed.
Theorem YcTz:YcTw YcTp.
Proof.
unfold YcTp;cbn[Yf0 Yh guestFn_payload_header body].
repeat first[exact YcTx|apply YcTy;[reflexivity|first[exact YcTs|eapply YcTt;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End QaNn.

Module QaNo.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo Qad Qae QaS QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QaP QY QaK QaHK Qa7 Qc5 Qgc Q3F Qbc Qa1 Qcb QQ7 QaNl.
Theorem YcU0 {F}(s t:state 64 F)ret hdr tmp oh st pad frontier:
mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->
Yb4 s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->
w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->evaluate(Seq Yb8w byte_tail,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached(Seq Yb8w byte_tail)s YOr pre/\evaluate(YOr,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hdr/\forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H Tmp Out(St&Pad&As&Ap&Bst&Bp)Fit Bt Bo Of E.
destruct(Yb90 _ _ _ _ _ _ E)as(b&Byte&More).
destruct(YEE(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB&GlB&ByteMem).
rewrite ommers_hash_site in More;destruct(YaD YcTu YcTn b t ret eq_refl More)as(c&Hash&Tail).
pose proof(YQ _ _ _ _ Byte M)as Mb;pose proof(YQ _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(YhE _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
destruct(YcTo F c t hdr ret Mc Hc Fit Tail)as(pre&last&At&Run&Hp&Pl&Mem).
exists pre,last;split.
- eapply Yn;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite<-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Run|split;[exact Hp|]];intros a Low Below;rewrite Mem by lia.
rewrite(Ybmn b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)
ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End QaNo.

Module QaNp.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK Qah QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QaP QY QaK QaHK Qa7 Qc5 Qgc Q3F Qbc Qa1 Qcb QQ7 QaNk QaNl QaNm QcX Qad Qae QaS.
Definition YcU1:=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]YcTp.
Definition YcU2:=Dec(strlit "raw")One(Ykn(strlit "pl")0)YcU1.
Definition YcU3:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 8)](Seq Yb8w byte_tail).
End QaNp.

Module Qg8.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK QdR QJ QaHH QaN QQ Qbf Qow Qaa Qak QaP QY QaK QaHK Qa7 Qc5 Qgc Q3F Qbc Qa1 Qcb QQ7 QaNk QaNl QaNm QcX Qad Qae QaS QaNn QaNo QaNp QcE Qan Qa9 Qc8 Qah Qab.

Example header_keeps_block_key:keeps_key(strlit "bs")Ydj Yf0=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcU4 {F}(s t:state 64 F)ret hp st pad:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ycz s hp ->
Yb4 s st pad YG ->evaluate(Yf0,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached Yf0 s YOr pre/\evaluate(YOr,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hp/\Ycz pre hp.
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(Ykn(strlit "si")0)YcU2,s)=(Some(panSem.Return ret),t))in Run.
destruct(YDe _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YDe _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcTv s entry t2 _(strlit "h")YcTp 248 hp ret M Hp Upper eq_refl R2 E2)
as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yab hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcTz F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yo c oh)by(unfold Yo;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcU3,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcTv b c lastc _(strlit "oh")YcU3 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)
as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yab oh(n2w 32))in*.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcTv b d lastd _(strlit "tmp") (Seq Yb8w byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)
as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb4 e st pad YG)by(unfold Yb4;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcU0 e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached Yf0 s YOr pre)by(eapply Yn;[exact Rb|];eapply Yn;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
apply(Yp6 s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity.
Qed.
End Qg8.

Module Qgi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey.

Import Qgc QdR Qow.
Definition YcU5(p:prog 64):=match p with Seq(panLang.Store a _)_=>bool_decide(Yyi(strlit "h")a=Some 104)|_=>false end.
Example payload_floor_checks:
forallb(YaG YcU5 writer_family)(functions guestAst)=true/\
YjS[]Yf0=true/\YhI Yf0=true/\
excludes_site YlQ Yl2 Yf0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcU6 {F}(s pre:state 64 F)low:
code s=Yi ->YaJ low(globals s) ->reached Yf0 s YOr pre ->
YaJ low(globals pre).
Proof.
intros C Floor At;destruct payload_floor_checks as(T&Marks&Pure&No);destruct permanent_sponge_checks as(Closed&_).
refine(Ym9 Yf0 s low C _ YcU5 T Marks Pure Floor _ pre At eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
Qed.
End Qgi.

Module Qg2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QdR.
Definition YcU7(p:prog 64):=match p with
|Dec x One _(Dec y One _(DecCall h One f _ _)) =>
bool_decide(x=strlit "pl" /\y=strlit "raw" /\h=strlit "h" /\f=strlit "alloc")
|_=>false end.
Example early_header_exclusion:forallb(YaG YcU7 YJe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcU8 {F} a b(s u:state 64 F):code s=Yi ->excludes_site YcU7 YJe a=true ->
reached(Seq a b)s Yf0 u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yf0 u.
Proof.
intros C Clean Path;destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(YaT _ _ early_header_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YcU9 {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached QG.entry_call s Yf0 u ->Yb4 u Yc8 Yc7 YG.
Proof.
intros M Base Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x Yf0 u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcU8 YfX _ entry u C eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcU8 Yml _ a u Ca eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcU8 YmS _ b u Cb eq_refl T2)as(c&Sponge&T3).
exact(Y7a entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qg2.

Module QaNq.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK QdR QJ QaHH QaN QQ Qaa Qak QaP QY QaHK Qa7 Qgc Q3F Qbc Qa1 Qcb QQ7 QaNl QaNm QcX Qad Qae QaS QaNn QaNo QaNp QcE Qan Qa9 Qc8 Qah Qab.


Import Qm2 QaK Qow Qc5 QaNk Qbf.
Fixpoint YcUA(p:prog 64):prog 64:=match p with
|Seq _ q|Dec _ _ _ q=>YcUA q
|DecCall _ _ f _ q=>if bool_decide(f=strlit "block_rlp_length")then p else YcUA q
|_=>panLang.Skip end.
Definition YcUB:=Eval cbn[YcUA YOr]in YcUA YOr.
Definition YcUC p:=forall F(s t:state 64 F)ret hdr,
mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaJ(w2n hdr)(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached p s YcUB u/\evaluate(YcUB,u)=(Some(panSem.Return ret),last) /\
Ya u(strlit "h")hdr/\YaJ(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YcUD:YcUC YcUB.
Proof. intros F s t ret hdr M H Fit Floor E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YcUE a v q off:Yyi(strlit "h")a=Some off ->off<248 ->YcUC q ->YcUC(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t ret hdr M H Fit Floor E.
destruct(YaD(panLang.Store a v)q s t ret eq_refl E)as(z&W&Run).
destruct(Ybj _ _ _ _ W)as(L&G).
destruct(More F z t ret hdr(YQ _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run)as(u&last&At&End&Hu&Credit&Keep).
exists u,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YcTt a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YcUF k sh e q:k<>strlit "h" ->YcUC q ->YcUC(Dec k sh e q).
Proof.
intros Ne More F s t ret hdr M H Fit Floor E.
destruct(YDe _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&last&_&_&At&Run).
destruct(More F(set_var k v s)last ret hdr M(Yat s k v _ hdr Ne H)Fit Floor Run)as(z&fin&Site&End&Hz&Credit&Keep).
exists z,fin;split;[eapply Yn;[exact At|exact Site]|auto 8].
Qed.
Lemma YcUG k n q:k<>strlit "h" ->n<dimword 64 ->YcUC q ->
YcUC(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp&Hp&Low&Hi)E.
destruct(YcTv s s t _ k q n hp ret M Hp Hi Small(reached_root _ _)E)
as(b&last&At&Mb&L&Mem&G&Space&Lim&Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaJ(w2n hdr)(globals b))by(exists(Yab hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b last ret hdr Mb Hb Fit Credit Run)as(z&fin&Site&End&Hz&Cz&Keep).
exists z,fin;split;[eapply Yn;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.

Lemma YcUH name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->YcUC q ->
YcUC(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YFg(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp&Hp&Low&Hi)E.
destruct(YcTv s s t _(strlit name)_ n hp ret M Hp Hi ltac:(lia) (reached_root _ _)E)
as(b&last&At&Mb&L&Mem&G&Space&Lim&Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YaD(YFg(loc name)(panLang.Const(n2w n)))q b last ret eq_refl Run)as(z&Clear&Tail).
destruct(YPd b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yab hp(n2w n)));lia)Clear)as(Lz&Gz&Same).
assert(Credit:YaJ(w2n hdr)(globals z))by(exists(Yab hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z last ret hdr(YQ _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail)as(u&fin&Site&End&Hz&Cz&Keep).
exists u,fin;split;[eapply Yn;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YcUI:YcUC YOr.
Proof.
unfold YOr,QdR.copy_tail;cbn[marked_tail prefix_target Yf0 Yh guestFn_payload_header body].
repeat first[exact YcUD|eapply YcUE;[reflexivity|vm_compute;reflexivity|]|apply YcUF;[discriminate|]|
apply YcUH;[discriminate|vm_compute;reflexivity|]|apply YcUG;[discriminate|vm_compute;reflexivity|]].
Qed.
End QaNq.

Module QaNr.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 QaD QbL Qeg Qa2l Qaw QaDD QaDE Qm3 Qa7m Qgs Qay QaZ Qa7f QaB Qo0 QqA Qag Qb0 QcS QaDF QPr Q6M QcX QaDG.
Lemma YcUJ {F}(s z:state 64 F)src size vs pc ls sh val p:
mapped s ->Ya s(strlit "p")p ->w2n p+128<dimword 64 ->
(forall v,eval s size=Some v ->exists w,v=ValWord w) ->
OPT_MMAP(eval s)[loc "p";src;size]=Some vs ->
lookup_code(code s)(strlit "rlp_encode_bytes")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
exists k,1<=k/\w2n p+k<=YbHD p/\val=ValWord(n2w k) /\globals z=globals s/\
forall a,w2n a+8<=w2n p ->memory z a=memory s a.
Proof.
intros M P Room Word Args Look Run;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(Word v V)as(n& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMj,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbHG entry z _ n val M D N Room Run)as(k&Lo&Hi&Val&G&W).
exists k;split;[exact Lo|split;[exact Hi|split;[exact Val|split;[exact G|intros a Low;apply W;left;exact Low]]]].
Qed.
Definition YcUK src size:=YMX(strlit "rlp_encode_bytes")[loc "p";src;size].
Lemma YcUL {F} src size cap:
(forall(s:state 64 F)v,eval s size=Some v ->exists w,v=ValWord w) ->
heapEnd+31<=cap ->cap+128<dimword 64 ->
@YOY F(Seq(YcUK src size)cursor_advance)cap(cap+9).
Proof.
intros Word Limit Fit s t base top p M P Pos Hp Floor E.
destruct(Ya4 _ _ _ _ E)as(u&B&A).
destruct(YbEc _ _ _ _ B)as(vs&pc&ls&sh&val&z&Args&L&Run& ->).
destruct(YcUJ s z src size vs pc ls sh val p M P ltac:(lia) (Word s)Args L Run)as(k&Lo&End& -> &G&W).
destruct(YbEd s z t p k P A)as(Q&Gt&Mt);unfold YbHD in End.
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[congruence|intros a Low;rewrite Mt;apply W;lia]]].
Qed.
Lemma YcUM {F} e cap:cap+56<dimword 64 ->
@YOY F(Seq(YMX(strlit "rlp_put_u256")[loc "p";e])cursor_advance)cap(cap+33).
Proof.
intros Fit s t base top p M P Pos Hp Range E.
apply(YbgT e cap Fit s t base top p M P Pos Hp Range).
destruct(Ya4 _ _ _ _ E)as(u&Call&Step);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
assert(Equal:evaluate(YbEP e,s)=evaluate(YMX(strlit "rlp_put_u256")[loc "p";e],s)).
{ unfold YbEP,YMX;rewrite(evaluate_eqn(panLang.Call _(strlit "tx_put_u256")_)),(evaluate_eqn(panLang.Call _(strlit "rlp_put_u256")_));cbn[evaluate_body].
rewrite(proj1 M);destruct(OPT_MMAP _ _)as[vs|];[|reflexivity];cbn[option.OPTION_BIND];unfold lookup_code.
assert(A:FLOOKUP Yi(strlit "rlp_put_u256")=FLOOKUP Yi(strlit "tx_put_u256"))by(vm_compute;reflexivity).
rewrite A;reflexivity. }
rewrite Equal,Call;exact Step.
Qed.
End QaNr.

Module QaNs.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 QaD QbL Qeg Qa2l Qaw QaDD QaDE Qm3 Qa7m Qgs Qay QaZ Qa7f QaB Qo0 QqA Qag Qb0 QcS QaDF.
Definition YcUN:=match declaration_named(strlit "payload_len")(Yh guestFn_encode_header)with
|Some p=>p|None=>Skip end.
Lemma YcUO {F} (s t:state 64 F) (base:word 64)ret:
code s=Yi ->Ya s(strlit "buf")base ->w2n base+20<dimword 64 ->
evaluate(YcUN,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&u&Sub&Run& ->).
destruct(Yw9 _ _ _ _ Sub)as(len& ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s)in*.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&h&z&last&Args&Look&Measure&Next& ->).
cbn[OPT_MMAP eval]in Args;unfold s1 in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
change(code s1)with(code s)in Look;rewrite C in Look.
pose proof(YbDu YbDv YbDw(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s1))z _ C Measure)as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEj entry z len h C L Measure)as(width&Small& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(start&final&V&Tail& ->).
unfold s1 in V;cbn[eval loc OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as<-;rewrite(proj1 WORD_ADD_0)in Tail.
set(dst:=(base+n2w 9-n2w width)%w).
assert(B10:w2n(base+n2w 9)%w=w2n base+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st)in*end.
assert(S:Ya at_start(strlit "start")dst)by(unfold at_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"])_ _ _ _ eq_refl Tail)as(a&Call&After).
destruct(YbC _ _ _ _ _ Call Logic.I)as(args&hd&hs&sh&rv&done_&A&Look&Header&_& ->).
cbn[OPT_MMAP loc eval]in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len"))as[v|]in A;[injection A as<-|discriminate A].
assert(Ca:code at_start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
assert(Fh:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st)in*end.
assert(D:Ya he(strlit "dst")dst)by(unfold he,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfq he done_ dst rv Ca D ltac:(lia)Header)as(k&_&_&Gh&Mem).
rewrite evaluate_eqn in After;cbn[evaluate_body]in After.
destruct(eval(set_locals(locals at_start)done_)_)as[res|]in After;[|discriminate After];destruct(_<=? _)in After;[injection After as _<-|discriminate After].
split;[exact(eq_trans Gh(f_equal snd Data))|intros addr Low].
change(memory done_ addr=memory s addr);assert(Safe:w2n addr+8<=w2n dst)by lia.
exact(eq_trans(Mem addr(or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End QaNs.

Module QaNt.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 QaD QbL Qeg Qa2l Qaw QaDD QaDE Qm3 Qa7m Qgs Qay QaZ Qa7f QaB Qo0 QqA Qag Qb0 QcS QaDF QPr Q6M QcX QaDG QaNr QaNs.
Definition YcUP {F} cmd cap:=forall(s t:state 64 F) (base top p:word 64)ret,
mapped s ->Ya s(strlit "buf")base ->Ya s(strlit "p")p ->
w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n Yz ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma YcUQ {F} head tail a b:@YaXS F head ->(forall(s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "buf")=FLOOKUP(locals s)(strlit "buf")) ->
@YOY F head a b ->@YcUP F tail b ->@YcUP F(Seq head tail)a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(Ydq _ _ _ _ _ No E)as(u&H&End).
destruct(Head s u base top p M P Pos Hp Range H)as(q&Q&B&G&Mem).
assert(Bu:Ya u(strlit "buf")base)by(unfold Ya;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret(YQ _ _ _ _ H M)Bu Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(Gt&K).
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma YcUR {F} head tail a b:@YaXS F head ->framed(strlit "buf")head=true ->
@YOY F head a b ->@YcUP F tail b ->@YcUP F(Seq head tail)a.
Proof. intros No Fr;apply YcUQ;[exact No|intros s t E;exact(Ybk _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma YcUS {F} head tail a b:falls_through head=true ->framed(strlit "buf")head=true ->
@YOY F head a b ->@YcUP F tail b ->@YcUP F(Seq head tail)a.
Proof. intros Fh;apply YcUR;intros s t v E;exact(Yio _ Fh _ _ _ E). Qed.
Lemma YcUT {F} call tail a b:falls_through call=true ->framed(strlit "buf")call=true ->
@YOY F(Seq call cursor_advance)a b ->@YcUP F tail b ->@YcUP F(Seq call(Seq cursor_advance tail))a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite Ybh2 in E.
eapply(YcUS(Seq call cursor_advance)tail a b);[cbn[falls_through];rewrite Fall;reflexivity|cbn[framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Definition YcUU:=match Yh guestFn_encode_header with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ tail)))=>tail|_=>Skip end.
Local Ltac header_size:=intros st v Read;first[exact(Yg0 _ _ _ Read)|injection Read as<-;eexists;reflexivity].
Local Ltac header_pair:=first[apply YcUL;[header_size|vm_compute;discriminate||reflexivity|vm_compute;reflexivity]|
apply Ybgb;vm_compute;reflexivity|apply YcUM;vm_compute;reflexivity].
Theorem YcUV {F}:@YcUP F YcUU(heapEnd+40).
Proof.
unfold YcUU;cbv beta iota zeta delta[Yh guestFn_encode_header body].
repeat lazymatch goal with|-YcUP(Seq(Call _ ?f ?args)(Seq _ _))_=>
eapply(YcUT(Call _ f args));[reflexivity|reflexivity|header_pair|]end.
eapply YcUS;[reflexivity|reflexivity| |].
- eapply YbgW;[shelve|eapply YbgS;[header_pair|header_pair]].
- intros s t base top p ret M Buf P Pos Hp Range E;apply(YcUO s t base ret(proj1 M)Buf);[change(w2n Yz)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia|exact E].
Unshelve. vm_compute;discriminate||reflexivity.
Qed.
End QaNt.

Module QaNu.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 QaD QbL Qeg Qa2l Qaw QaDD QaDE Qm3 Qa7m Qgs Qay QaZ Qa7f QaB Qo0 QqA Qag Qb0 QcS QaDF QPr Q6M QcX QaDG QaNr QaNt Qa7c Qad Qhq QbJ.
Theorem YcUW {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_encode_header,s)=(Some(panSem.Return ret),t) ->
globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 1024))) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ptr Ok E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Alloc&Run& ->).
cbn[OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 1024)v(proj1 M)eq_refl Alloc)as(base&At&Room&Limit& -> &Mem&Glob)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;unfold Yo in Ptr;rewrite Ptr in At;injection At as<-.
set(top:=Yab hp(n2w 1024))in*;specialize(Room Ok);change(w2n hp+1024<=w2n top)in Room.
lazymatch type of Run with evaluate(_,?en)=_=>set(buf:=en)in*end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p&u&V&Bind& ->).
change(eval buf(increment(strlit "buf")(n2w 9))=Some p)in V.
rewrite(Ybd buf(strlit "buf")hp(n2w 9)Buf)in V;injection V as<-.
set(p:=(hp+n2w 9)%w)in*;set(first:=set_var(strlit "p")(ValWord p)buf)in*.
assert(P:Ya first(strlit "p")p)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mf:mapped first)by(exact(YQ _ _ _ _ Alloc M)).
assert(Pos:w2n p=w2n hp+9)by(unfold p;apply Yq;pose proof(w2n_lt top);lia).
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(args&fn&params&sh&val&mid&done_&A&Look&Byte&Body& ->).
destruct(YcUJ first mid _(panLang.Const(n2w 32))args fn params sh val p Mf P ltac:(change(w2n Yz)with 2952790016 in Ok;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros x[= <-];eexists;reflexivity)A Look Byte)as(k&Lo&End& -> &G&Older).
lazymatch type of Body with evaluate(_,?en)=_=>set(width:=en)in*end.
destruct(YaD cursor_advance YcUU width done_ ret eq_refl Body)as(next&Advance&R).
destruct(YbEd first mid next p k P Advance)as(Q&Gn&Mn).
assert(Bn:Ya next(strlit "buf")hp).
{ unfold Ya;rewrite(Ybk(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I).
unfold width,first;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(H:globals next=globals s|+ (strlit "heap_ptr",ValWord top))by(exact(eq_trans Gn(eq_trans G Glob))).
assert(Mnxt:mapped next)by(exact(YQ _ width _ _ Advance(YQ _ _ _ _ Byte Mf))).
assert(Space:w2n Yz+512<heapEnd/\heapEnd+512<dimword 64)by(split;vm_compute;reflexivity).
assert(Cap:w2n p+k<=heapEnd+40)by(unfold YbHD in End;lia).
assert(Qn:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
destruct(YcUV next done_ hp top _ ret Mnxt Bn Q ltac:(lia)ltac:(rewrite H,FLOOKUP_UPDATE;reflexivity)ltac:(lia)R)as(Gt&W).
split;[exact(eq_trans Gt H)|intros addr Low;change(memory done_ addr=memory s addr);rewrite W,Mn by exact Low;rewrite Older by lia;change(memory z addr=memory s addr);rewrite Mem;reflexivity].
Qed.
End QaNu.

Module QaNv.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 QaD QbL Qeg Qa2l Qaw QaDD QaDE Qm3 Qa7m Qgs Qay QaZ Qa7f QaB Qo0 QqA Qag Qb0 QcS QaDF QPr Q6M QcX QaDG QaNr QaNt Qa7c Qad Qhq QbJ.
Import alignment.
Import Qam QaNu Q3F Qcb QfE Q6E QaO Qdy QlJ QDP Qa1.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].

Import Qbg QfI Qag.
Definition YcUX:=match Yh guestFn_block_rlp_length with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ r))=>r|_=>Skip end.
Example length_reads_checked:arithmetic_read_only(arithmetic_reader 8)YcUX=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcUY {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_block_rlp_length,s)=(Some(panSem.Return ret),t) ->
Yo t hp/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YOn L)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&enc&ps&sh&v&mid&end_&_&Find&Encode&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_header")=Some([(strlit "h",One)],(Yh guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(YcUW(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G&W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
change(evaluate(Seq(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YcUX,entry)=(Some(panSem.Return ret),end_))in Tail.
destruct(YaD(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YcUX entry end_ ret eq_refl Tail)as(r&Release&End).
assert(C:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(Mark:Ya entry(strlit "mark")hp)by(unfold entry,marked,Ya;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVK entry r hp C Mark Release)as(_&Mem&Gr).
pose proof(Ydk _(YbQ 8)YcUX length_reads_checked r end_ _(eq_trans(evaluate_code_invariant _ _ _ _ Release)C)End)as Data.
pose proof(f_equal fst Data)as E;change(memory end_=memory r)in E;pose proof(f_equal snd Data)as Gl;change(globals end_=globals r)in Gl.
split;[change(FLOOKUP(globals end_)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,Gr,FLOOKUP_UPDATE;reflexivity|].
intros a Low;change(memory end_ a=memory s a);rewrite E,Mem;exact(W a Low).
Qed.
End QaNv.

Module QgB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN QaD Qaw Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YJS {F} root(start s t:state 64 F)key sh f args q ret:
reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q(set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros At Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&mid&last&A&L&Get&End&Exit).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&Visit&Get1&Post&End1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;reflexivity]]]]]].
Qed.
Lemma YjD {F}(s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->Yl t=Yl s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_<=? 32);[intros[=_<-];reflexivity|discriminate].
Qed.
Open Scope N_scope.
Lemma YcUZ {F} root(start s t:state 64 F)key sh f arg p val psh ret:
reached root start(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)))s ->
FLOOKUP(code s)f=Some([(strlit "addr",One)],(p,psh)) ->Ya s arg val ->
evaluate(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)),s)=(Some(panSem.Return ret),t) ->
exists en fin v,reached root start p en/\Ya en(strlit "addr")val/\Yl en=Yl s/\
evaluate(p,en)=(Some(panSem.Return v),fin) /\Yl t=Yl fin.
Proof.
intros At Decl K Run;destruct(YJS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&v&mid&last&A&L&Visit&Body&_&End&Exit).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in K;rewrite K in A;injection A as<-.
unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,mid,v end;split;[exact Visit|split;[reflexivity|split;[reflexivity|split;[exact Body|]]]].
rewrite Exit,(YjD _ _ _ _ End);reflexivity.
Qed.
End QgB.

Module QaNw.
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
Import QN QT QU Qc5 QQ Qfo QV1 QV0 Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qa7Y QaD8 QaD6 QaD9 Qa7p Qmo Q6s QJ Qbi Qa7 QZ QcK Qa0 QaDA Qa7o QaDB Qae QaP QaDC QaD5 QaD4 Qa5d Ql8 QaD QbL Qeg Qa2l Qaw QaDD QaDE Qm3 Qa7m Qgs Qay QaZ Qa7f QaB Qo0 QqA Qag Qb0 QcS QaDF QPr Q6M QcX QaDG QaNr QaNt Qa7c Qad Qhq QbJ.
Import alignment.
Import Qam QaNu Q3F Qcb QfE Q6E QaO Qdy QlJ QDP Qa1.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Theorem YcUa {F}(s t:state 64 F)hp st pad frontier out ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb4 s st pad frontier ->
Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_header_hash,s)=(Some(panSem.Return ret),t) ->
Yo t hp/\forall frame,owned_below frame hp ->YxW frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M H Cap(St&Pad&As&Ap&Gap&Room)Out Fit Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YOn L)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&enc&ps&sh&v&mid&end_&_&Find&Encode&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_header")=Some([(strlit "h",One)],(Yh guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(YcUW(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G&W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YaD digest_header_call _ entry end_ ret eq_refl Tail)as(u&Hash&Done).
destruct(YaD(discard "heap_release"[loc "mark"])_ u end_ ret eq_refl Done)as(r&Release&Exit).
assert(C:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(S:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(P:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(O:Ya entry(strlit "out")out)by(unfold Ya,entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Hash));unfold entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVK u r hp(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)Mark Release)as(_&Mem&Gr).
apply YbVS in Exit;subst end_.
split;[change(FLOOKUP(globals r)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gr,FLOOKUP_UPDATE;reflexivity|].
intros frame Below Perm Own;destruct(Ybw2 entry u _ _ _ C Hash)as(n&Len).
change(holds frame(memory r));rewrite Mem.
eapply(Ybmm entry u(encoded_part 0)(encoded_part 1)(loc "out")st pad out n C S P O Len As Ap);[pose proof(w2n_lt pad);lia|pose proof(w2n_lt frontier);lia|exact Fit|exact Hash|exact Perm|].
apply(YbBp frame hp(memory s) (memory entry));[exact W|exact Below|exact Own].
Qed.
End QaNw.

Module QgQ.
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
Import alignment.
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaP QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEo QlA QbK Qdo Qa3 QcK QaB Qdd QZ Qaw QAK QdR QJ QaHH QaN QQ Qaa Qak QaP QY QaHK Qa7 Qgc Q3F Qbc Qa1 Qcb QQ7 QaNl QaNm QcX Qad Qae QaS QaNn QaNo QaNp QcE Qan Qa9 Qc8 Qah Qab.


Import Qm2 QaK Qow Qc5 QaNk Qbf.

Import asm.
Import QaNq QaNv Qgi QgB QbD Qam QcI QiB QaNw.
Local Opaque guestAst Yi evaluate.
Definition indexed_transactions:=match YcUB with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:YcUB=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F)size ret:
Ya s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->
w2n size<=8388608/\reached(Seq reject_size indexed_transactions)s indexed_transactions s/\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _)s)in E;cbn[evaluate_body]in E;rewrite G in E.
change(match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s)with
|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Raise _ _)s)in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_&&_)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _)s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem YcUb {F}(s t:state 64 F)hp ret:
mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yz ->Ycz s hp ->YaJ(w2n hp)(globals s) ->
evaluate(YOr,s)=(Some(panSem.Return ret),t) ->
exists u fin size,reached YOr s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
Ya u(strlit "bl")size/\w2n size<=8388608/\YaJ(w2n hp)(globals u) /\Ycz u hp.
Proof.
intros M H Hi R Credit E.
destruct(YcUI F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)
as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydj YOr=true)by(vm_compute;reflexivity).
assert(Re:Ycz en hp).
{ apply(Yp6 s en hp hp R(N.le_refl _));[exact(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YJS _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(Ye9 v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcUY st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(Yn _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
apply(Yp6 en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yak _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End QgQ.

Module Qgo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc QaKp Qay QaB QQ7.
Definition YcUc:list(exp 64):=[Ykn(strlit "pl")32;Ykn(strlit "pl")40;Var Local(strlit "txr")].
Definition YwE:=match indexed_transactions with Seq _ q=>q|_=>panLang.Skip end.
Example index_transactions_call:indexed_transactions=Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YcUc)YwE.
Proof. reflexivity. Qed.
End Qgo.

Module QaNx.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT Qa0 QQ QV0 QaD4 Qbc QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition YcUd(validator address amount:exp 64) :=
Seq(YYR validator) (Seq(Seq(Ybfk address 20)cursor_advance) (YYR amount)).

Theorem YcUe {F} (s t:state 64 F)p validator address amount:
mapped s ->Ya s(strlit "p")p ->w2n p+160<dimword 64 ->
evaluate(YcUd validator address amount,s)=(None,t) ->
exists n,23<=n<=39/\ Ya t(strlit "p")(p+n2w n)%w/\
globals t=globals s/\ YdH s t(w2n p)n.
Proof.
intros M P Room E.
destruct(Ya4 _ _ _ _ E)as(u&First&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&Address&Amount).
destruct(Ya4 _ _ _ _ Address)as(z&Call&Advance).
destruct(YbEJ _ _ _ _(proj1 M)P ltac:(lia)First)
as(a&A&Pu&Gu&Mu).
assert(U:w2n(p+n2w a)%w=w2n p+a)by(apply Yq;lia).
pose proof(YQ _ _ _ _ First M)as M1.
destruct(Ybfl _ _ _ _ _ 20 M1 Pu ltac:(lia)ltac:(rewrite U;lia)Call Advance)
as(Pv&_&Gv&Mv&_).
change(Ya v(strlit "p")((p+n2w a)+n2w 21)%w)in Pv.
change(YdH u v(w2n(p+n2w a)%w)21)in Mv.
assert(V:w2n((p+n2w a)+n2w 21)%w=w2n p+a+21)by(rewrite Yq by(rewrite U;lia);lia).
pose proof(YQ _ _ _ _ Address M1)as M2.
destruct(YbEJ _ _ _ _(proj1 M2)Pv ltac:(rewrite V;lia)Amount)
as(b&B&Pt&Gt&Mt).
exists(a+21+b);split;[lia|split].
- rewrite<- !word_add_n2w, !WORD_ADD_ASSOC;exact Pt.
- split;[congruence|intros x H;rewrite Mt by(rewrite V;lia);rewrite Mv by(rewrite U;lia);apply Mu;lia].
Qed.
End QaNx.

Module Q2n.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import QaP.
Import Ast.
Import QN QT QU QaB QQ Qbc QV0 QV1 QaD4 QaNx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcUf:=
match Yh guestFn_encode_withdrawal_rlp with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ rest))) =>rest
|_=>Skip end.
Definition YcUg:=
match YcUf with
|Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ tail))))) =>tail
|_=>Skip end.

Lemma YcUh {F} (s u t:state 64 F)a b:
evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem YcUi {F} (s t:state 64 F)p ret:
mapped s ->Ya s(strlit "p")p ->w2n p+160<dimword 64 ->
evaluate(YcUf,s)=(Some(panSem.Return ret),t) ->
exists u n,evaluate(YcUg,u)=(Some(panSem.Return ret),t) /\
mapped u/\ FLOOKUP(locals u)(strlit "buf")=FLOOKUP(locals s)(strlit "buf") /\
23<=n<=39/\ Ya u(strlit "p")(p+n2w n)%w/\
globals u=globals s/\ YdH s u(w2n p)n.
Proof.
intros M P Room Run.
cbv[YcUf Yh guestFn_encode_withdrawal_rlp body]in Run.
do 6(lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>let a:=fresh "head" in let h:=fresh "Step" in destruct(YaD p q st t ret eq_refl Run)as(a&h&Rest);clear Run;rename Rest into Run end).
lazymatch type of Step with evaluate(Call _ _[_;?validator],_)=_=>
lazymatch type of Step1 with evaluate(Call _ _[_;?addr;_],_)=_=>
lazymatch type of Step3 with evaluate(Call _ _[_;?amount],_)=_=>
assert(Fields:evaluate(YcUd validator addr amount,s)=(None,head4))by
(unfold YcUd,YYR;repeat first[eassumption|eapply YcUh]);
destruct(YcUe _ _ _ _ _ _ M P Room Fields)as(n&B);
exists head4,n;split;[exact Run|split;[exact(YQ _ _ _ _ Fields M)|split;[exact(Ybk(strlit "buf") (YcUd validator addr amount)eq_refl _ _ _ Fields Logic.I)|exact B]]]
end end end.
Qed.
End Q2n.

Module QLF.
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
Import QN QQ Qaw Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD.
Lemma YcUj {F}(s t:state 64 F)key e tail(size hp:word 64):
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->eval s e=Some(ValWord size) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(None,t) ->
exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp size) /\w2n hp+w2n size<=w2n(Yab hp size) /\w2n(Yab hp size)<=w2n Yz/\
evaluate(tail,b)=(None,fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab hp size)) /\t=YcQ s fin key.
Proof.
intros M H Fit V E;destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z size val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl(conj Gl eq_refl)))))).
Qed.
End QLF.

Module QaNy.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QDC Qa1 QaDM QdI QiZ Qay QcS Qnu Qex.
Definition YcUk:exp 64:=Panop Mul[loc "cnt";loc "sz"].
Definition YcUl:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YcUk].

Theorem YcUm {F}(s t:state 64 F)blob len:
mapped s ->Ya s(strlit "blob")blob ->eval s YcUk=Some(ValWord len) ->w2n blob<=scratchStart ->
evaluate(YcUl,s)=(None,t) ->
w2n len<=heapEnd+31/\locals t=locals s/\globals t=globals s/\YdH s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yq;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YAF YcUl eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(YhE _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YcUk]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(loc "p"))as[v|]in Args;[injection Args as<-|discriminate].
rewrite(proj1 M)in Look;destruct(YbiW _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YbhJ en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite<-Pos;apply(Qex.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (loc "p")YcUk(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaNy.

Module QaNz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU QaD Qa0.
Open Scope N_scope.
Local Opaque evaluate.

Definition YcUn(f:N->N->N)(x y:option N):option N:=
match x,y with Some a,Some b=>Some(f a b)|_,_=>None end.

 
Fixpoint counter_ceiling(key:mlstring)(p:prog 64):option N:=
match p with
|Seq a b=>YcUn N.add(counter_ceiling key a)(counter_ceiling key b)
|If _ a b=>YcUn N.max(counter_ceiling key a)(counter_ceiling key b)
|Dec name _ _ q|DecCall name _ _ _ q=>if decide(name=key)then None else counter_ceiling key q
|_=>counter_effect key p
end.
End QaNz.

Module QaO0.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaNz Qds QaP.
Definition YcUo:=match Yh guestFn_encode_execution_requests with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YcUp:=match YcUo with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition YcUq:=match YcUp with While _ p=>p|_=>Skip end.
Example request_counter_checks:counter_ceiling(strlit "n")YcUq=Some 1/\counter_effect(strlit "i")YcUq=Some 1.
Proof. vm_compute;auto. Qed.
End QaO0.

Module QaO1.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO0 QaNy QaK QaG Qa0.
Definition YcUr:=match YcUq with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _(Seq(If _ yes _)_)))))))=>yes|_=>Skip end.
Definition YcUs:=match YcUr with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition YcUt:=match YcUs with Seq _(Seq _ b)=>b|_=>Skip end.
Definition YcUu:exp 64:=Op asm.Add[YcUk;Const(n2w 8)].
Example request_blob_shape:YcUr=DecCall(strlit "blob")One(strlit "alloc")[YcUu]YcUs/\
YcUs=Seq(StoreByte(loc "blob")(loc "i"))(Seq YcUl YcUt).
Proof. split;reflexivity. Qed.

Lemma YcUv {F}(s t:state 64 F):locals t=locals s ->eval t YcUk=eval s YcUk.
Proof. intros L;unfold YcUk;cbn[loc eval OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma YcUw {F}(s t:state 64 F)buf:
locals t=locals s|+(strlit "blob",ValWord buf) ->eval t YcUk=eval s YcUk.
Proof. intros L;unfold YcUk;cbn[loc eval OPT_MMAP];rewrite L,!FLOOKUP_UPDATE;reflexivity. Qed.

Theorem YcUx {F}(s t:state 64 F)base n blob bytes:
Ya s(strlit "arr")base ->Ya s(strlit "n")n ->Ya s(strlit "blob")blob ->
eval s YcUk=Some(ValWord bytes) ->evaluate(YcUt,s)=(None,t) ->
let slot:=(base+n*n2w 16)%w in
locals t=locals s|+(strlit "n",ValWord(n+n2w 1)%w) /\globals t=globals s/\
memory t slot=Word blob/\memory t(slot+n2w 8)%w=Word(bytes+n2w 1)%w/\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base Nn Blob Bytes Run;cbn zeta.
destruct(Ya4 _ _ _ _ Run)as(u&A&Rest);destruct(Ya4 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybj _ _ _ _ A)as(Lu&Gu);destruct(Ybj _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+n*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de _,s)=_=>
assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity)end.
destruct(YbH _ _ _(loc "blob")_ _ D Blob A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de _,u)=_=>
assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity)end.
assert(Bu:eval u YcUk=Some(ValWord bytes))by(rewrite(YcUv s u Lu);exact Bytes).
assert(V:eval u(Op asm.Add[YcUk;Const(n2w 1)])=Some(ValWord(bytes+n2w 1)%w))by(cbn[eval OPT_MMAP];rewrite Bu;reflexivity).
destruct(YbH _ _ _ _ _ _ D' V B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w)by(intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate).
destruct(YcX _ _ _ _ Adv)as(val&Inc& ->);cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,Nn in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaO1.

Module QaO2.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QLF QaNy QaO1 Qae Qad QaD Qa0.
Theorem YcUy {F}(s t:state 64 F)hp base n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->
evaluate(YcUr,s)=(None,t) ->
exists len next,let slot:=(base+n*n2w 16)%w in
w2n hp+w2n len+8<=w2n next/\w2n next<=w2n Yz/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\
Ya t(strlit "n")(n+n2w 1)%w/\memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(len+n2w 1)%w/\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr Nn E;rewrite(proj1 request_blob_shape)in E.
assert(Valid:exists len,eval s YcUk=Some(ValWord len)).
{ destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&_).
change(OPT_MMAP(eval s)[Op asm.Add[YcUk;Const(n2w 8)]]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;destruct(eval s YcUk)as[[[len]| |]|]eqn:V in Args;try discriminate Args;eauto. }
destruct Valid as(len&Bytes).
assert(A:eval s YcUu=Some(ValWord(len+n2w 8)%w))by(unfold YcUu;cbn[eval OPT_MMAP];rewrite Bytes;reflexivity).
destruct(YcUj s t(strlit "blob")YcUu YcUs _ hp M H Cap A E)
as(b&fin&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb&Exit).
rewrite(proj2 request_blob_shape)in Body;destruct(Ya4 _ _ _ _ Body)as(u&Tag&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&Copy&Pub).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YEE(loc "blob")(loc "i")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu&Gu&Bu).
assert(Bu':Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(U:eval u YcUk=Some(ValWord len))by(rewrite(YcUv b u Lu),(YcUw s b hp Lb);exact Bytes).
destruct(YcUm u v hp len(YQ _ _ _ _ Tag Mb)Bu' U Cap Copy)as(Small&Lv&Gv&W).
assert(Now:w2n(len+n2w 8)%w=w2n len+8)by(apply Yq;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
assert(Bv:Ya v(strlit "blob")hp)by(unfold Ya;rewrite Lv;exact Bu').
assert(Av:Ya v(strlit "arr")base)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Arr).
assert(Nv:Ya v(strlit "n")n)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Nn).
destruct(YcUx v fin base n hp len Av Nv Bv ltac:(rewrite(YcUv u v Lv);exact U)Pub)
as(Lf&Gf&C0&C8&Keep).
exists len,(Yab hp(len+n2w 8)%w);cbn zeta;split;[lia|split;[exact Limit|split;[rewrite Gt,Gf,Gv,Gu,Gb;reflexivity|split]]].
- rewrite Exit;apply YcJ;[discriminate|unfold Ya;rewrite Lf,FLOOKUP_UPDATE;reflexivity].
- split;[rewrite Mt;exact C0|split;[rewrite Mt;exact C8|intros a Low X Y;rewrite Mt,Keep by assumption;rewrite W by(left;lia);rewrite Bu by(left;lia);exact(f_equal(fun m=>m a)Mem)]].
Qed.
End QaO2.

Module QaO3.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO2 QaO0 QaO1 QaD Qa0 Qag QcD QaP Q2n Qbf.
Definition YcUz:=match YcUq with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a(Seq b(Seq c(Seq d _))))))=>Seq a(Seq b(Seq c d))
|_=>Skip end.
Definition YcV0:=If(Cmp asm.NotEqual(loc "cnt")(Const(n2w 0)))YcUr Skip.
Theorem YcV1 {F}(s t:state 64 F)base n:
mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->evaluate(YcUq,s)=(None,t) ->
exists b v:state 64 F,mapped b/\memory b=memory s/\globals b=globals s/\Ya b(strlit "arr")base/\Ya b(strlit "n")n/\
evaluate(YcV0,b)=(None,v) /\memory t=memory v/\globals t=globals v/\
(forall x,Ya v(strlit "n")x ->Ya t(strlit "n")x).
Proof.
intros M Arr Nn Run.
do 3(let x:=fresh "value" in let u:=fresh "out" in destruct(YdU _ _ _ _ _ _ Run)as(x&u&_&Next& ->);clear Run;rename Next into Run).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
do 4(let u:=fresh "phase" in let a:=fresh "Guard" in destruct(Ya4 _ _ _ _ Run)as(u&a&Next);clear Run;rename Next into Run).
destruct(Ya4 _ _ _ _ Run)as(v&Choose&Inc).
assert(Width:evaluate(YcUz,entry)=(None,phase2))by(unfold YcUz;repeat first[eassumption|eapply YcUh]).
pose proof(Yf5 no_reads Yg5 YcUz eq_refl entry phase2 None(proj1 M)Width)as Data.
destruct(YcX _ _ _ _ Inc)as(x&_& ->).
exists phase2,v;split;[exact(YQ _ _ _ _ Width M)|split;[exact(f_equal fst Data)|split;[exact(f_equal snd Data)|split]]].
- unfold Ya;rewrite(Ybk(strlit "arr")YcUz eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Arr.
- split;[unfold Ya;rewrite(Ybk(strlit "n")YcUz eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn|].
split;[exact Choose|split;[reflexivity|split;[reflexivity|]]].
intros w W;do 3(apply YcJ;[discriminate|]);apply Yat;[discriminate|exact W].
Qed.
End QaO3.

Module QKF.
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
Import alignment.
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam QdE QGh Qan Qcb QfO QBC Qla Qqh QaKm Qey.
Example block_index_workspace_checks:
List.forallb(YaG YHz YGt)(functions guestAst)=true/\
List.forallb(YaG YHz writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcV2 {F} a b(s u:state 64 F)p:code s=Yi ->YHz(Seq a b)=false ->excludes_site YHz YGt a=true ->
YHz p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 block_index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcV3 {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YHz p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaJ(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YfX(Seq Yml(Seq YmS(Seq mpt_ssz_start(Seq YCF YEz)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcV2 YfX _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(YxV entry a M0 Base Mem)as Aa.
destruct(YcV2 Yml _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcV2 YmS _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcV2 mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcV2 YCF _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy0 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(YvZ _ YIj ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yml a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmS b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHR d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YHz(proj2 block_index_workspace_checks)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yak _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QKF.

Module QE3.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK.

Import QDd Qc8 Qey Qa9 Qan Qab Qdi QaS Qdm QKF QdE.
Theorem YcV4 {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists key bs,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YcV3 start u YN7 M Base eq_refl Visit)as(key&Startup&_&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Ylk(strlit "bs")80)YAZ u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysj u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists key,bs;split;[exact Startup|];split;[|exact Low];rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YAZ,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End QE3.

Module QIL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QE3 QdE.
Theorem YcV5 input ctxt s0 k st p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->reached Yem st p u ->
exists key bs,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcV4 start _ _ _ M(Yae _ _ _ D)E Run)as(key&bs&Key&Bs&Bound).
exists key,bs;split;[exact Key|split;[|exact Bound]].
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1(path_mapped _ _ _ _ M Site)) (proj2 block_pointer_after_init)To));exact Bs.
Qed.
End QIL.

Module QaO4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QE3 QdE QIL QDg QaKn.
Definition YcV6(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "klen" /\ f=strlit "rlp_encode_word")|_=>false end.
Definition YcV7 f:=YMJ f&&negb(bool_decide(f=strlit "build_mpt_indexed" \/f=strlit "payload_header")).
Example index_row_after_init_checks:
forallb(cut_entry Yd3 YcV6 YcV7)(functions guestAst)=true/\
Ye7 Yd3 YcV6 YcV7 QG.entry_call=true/\
Ye7 Yd3 YcV6 YcV7 Yin=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcV8 input ctxt s0 k row:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yin row ->
exists key bs,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals row)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Seen;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct index_row_after_init_checks as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad Seen)as(q&st&Mark&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcV5 input ctxt s0 k st Yin row D Reach Sub)as(key&bs&K&B&Low).
destruct(YcHU start row Yin M(Yae _ _ _ D)eq_refl Seen)as(actual&A&Here&_).
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key))in K;rewrite A in K;injection K as<-.
exists actual,bs;auto.
Qed.
End QaO4.

Module QaO5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QEQ QaZ Qex Qfo QdI QaB QiZ.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition empty_digest_copy:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)].
Definition nonempty_root_hash:=match Yh guestFn_mpt_root with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:
code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros C H Root Out Fit Eval;destruct(returned_decl _ _ _ _ _ _ _ Eval)as(v&last&Read&Tail& ->).
destruct(YcFO s v Read)as(m&old&Key&Cell& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-.
rewrite Root in Cell;injection Cell as<-.
set(entry:=set_var(strlit "root")(ValWord(n2w 0))s)in*.
assert(K:Ya entry(strlit "root")(n2w 0))by(unfold Ya,entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite K in Tail.
change(match evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry)with|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(nonempty_root_hash,z)end=(Some(panSem.Return ret),last))in Tail.
destruct(evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry))as[[r|]z]eqn:Done in Tail.
- injection Tail as -> <-.
destruct(YaD empty_digest_copy(panLang.Return(panLang.Const(n2w 0)))entry z ret eq_refl Done)as(u&Copy&End).
destruct(YlZ u z(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
assert(D:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(Qex.copy_call_range entry u(Var Local(strlit "out")) (Var Global(strlit "empty_trie_root")) (panLang.Const(n2w 32))dst 32 C D eq_refl eq_refl Fit Copy)as Same.
split;[|intros a Away;apply Same;exact Away].
exact(QiZ.globals_check_sound _ YAF empty_digest_copy eq_refl entry u None C Copy).
- rewrite(evaluate_eqn(Seq _ _))in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate in Done.
destruct(evaluate(empty_digest_copy,entry))as[[r|]mid];[discriminate|rewrite(evaluate_eqn(panLang.Return _))in Done;cbn[evaluate_body eval]in Done;discriminate].
Qed.
End QaO5.

Module QaO6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QEQ QaZ Qex Qfo QdI QaB QiZ.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import QaO5.
Definition empty_digest_copy:=QaO5.empty_digest_copy.
Definition nonempty_root_hash:=QaO5.nonempty_root_hash.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:
code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof. exact(QaO5.empty_index_root_around s t handle dst ret). Qed.
Theorem YcV9 {F}(s t:state 64 F)handle dst ret:
code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros C H R O Fit Run;destruct(empty_index_root_around s t handle dst ret C H R O Fit Run)as(G&Frame).
split;[exact G|intros a Low;apply Frame;left;exact Low].
Qed.
End QaO6.

Module QaO7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QcE Qan.
Open Scope N_scope.
Section Frame.
Context(track:bool).
Definition YmV {F}(s:state 64 F)(hp:word 64):=if track then Ycz s hp else True.
Lemma YcVA {F}(s t:state 64 F)(hp next:word 64):
YmV s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YmV t next.
Proof.
unfold YmV;destruct track;[apply Yp6|auto].
Qed.
End Frame.
End QaO7.

Module QaO8.
Import QaO7 Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM4 QaG Qws QaM2 QcE QaM8.
Lemma YcVB(track:bool) {F}(s t:state 64 F)h hp live kinds node offsets p ret hdr:
Yd2 s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=Ydl(kinds node)) ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(p,s)=(ret,t) ->globals t=globals s ->
YvJ(YcKN node offsets)(memory s)(memory t) ->(YmV track)t hdr.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&_)In Off Le Table E G W.
specialize(Above node In);pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Lim.
apply((YcVA track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply W;intros(i&Member&Eq);specialize(Off i Member).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.


Theorem YcVC(track:bool) {F}(s t:state 64 F)h hp live kinds br i child a rhs hdr:
Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
eval s a=Some(ValWord(Qws.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
(YmV track)t hdr.
Proof.
intros Pool In K I Le Table A R E.
destruct(Ybj _ _ _ _ E)as(_&G).
apply((YcVB track)s t h hp live kinds br[32+i*8] (panLang.Store a rhs)None hdr Pool In);[|exact Le|exact Table|exact E|exact G|].
- intros off[<-|[]];rewrite K;change(32+i*8+8<=176);lia.
- destruct(YbH s t a rhs _ _ A R E)as(_&_&Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End QaO8.

Module QaO9.
Import QaO7 Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QcE QaO8.
Theorem YcVD(track:bool) {F}(s t:state 64 F)h hp live kinds br v vl ptr size hdr:
Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(YcDQ(strlit "br")v vl,s)=(None,t) ->(YmV track)t hdr.
Proof.
intros Pool In Kind Br V L Low Table Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(Ya4 _ _ _ _ Run)as(u&A&B).
destruct(YcJ5 s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaO.YvJ(QaM4.YcKN br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
apply((YcVB track)s t h hp live kinds br[160;168] (YcDQ(strlit "br")v vl)None hdr Pool In);try assumption.
intros off[<-|[<-|[]]];rewrite Kind;cbn;lia.
Qed.
Definition YcVE {F} := @YcVD true F.
End QaO9.

Module QaOA.
Import QaO7 Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaO8 QaO9 QcE.
Theorem YcVF(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcDP lf k l v vl)s ->
Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->
Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->YeX s h hp live kinds key len ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(YcDP lf k l v vl,s)=(None,t) ->(YmV track)t hdr.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Low Table Run.
destruct(YBu _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcDO extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
pose proof Pool as(out0&dst0&sec0&Hp0&_&_&Room0&_).
destruct(YTn start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite Hp0 in Ptr;injection Ptr as<-.
assert(Sc:YCa(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros q[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(YaAQ en z hp ret(YP _ _(proj1 M)_ _ Enter)Hp0 Cap Sc Alloc)as(_&_&_&Gl&Away).
assert(Tz:(YmV track)z hdr).
{ apply((YcVA track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(YcKS start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcKX s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(YboC after key Bytes)as(i&I&Byte).
pose proof(YcDM after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->Yht kinds hp leaf_block n=kinds n).
{ intros n H;unfold Yht;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
exact((YcVC track)after u h(Yab hp(n2w 64))(fun x=>live x \/x=hp)(Yht kinds hp leaf_block)br i hp _(Var Local lf)hdr New(or_introl In) (eq_trans(Old br In)Kind)I Low Tz Addr Leaf Write).
Qed.
End QaOA.

Module QaOB.
Import QaO7 Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaOA QaO9 QaMB QcE.
Lemma YcVG(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Y8o lf k l v vl)s ->
Yd2 s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->YcKa s h hp live kinds k l v vl ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(Y8o lf k l v vl,s)=(None,t) ->(YmV track)t hdr.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf)Low Table Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold Y8o in Site,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(YrY _ _ _ _ G)in Run;exact((YcVD track)s t h hp live kinds br v vl ptr size hdr P In Kind Br V VL Low Table Run).
- rewrite(YnV _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ _ _ G))as Side.
eapply((YcVF track)start s t h hp live kinds br lf k l v vl key len ptr size hdr);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.


Theorem YcVH(track:bool) {F}(start s t:state 64 F)h hp live kinds ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->
Yd2 s h hp live kinds ->
YcKa s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
YcKa s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
(YmV track)t hdr.
Proof.
intros M B At Pool First Second Low Table Run.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(out&dst&sec&H0&_&_&Room&_).
destruct(YTn start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGo en z hp val(YP _ _(proj1 M)_ _ Enter)H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tz:(YmV track)z hdr).
{ apply((YcVA track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(YcKR start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=Y8o(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=Y8o(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaD one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaD two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yab hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Yht kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Yht;destruct(decide _);congruence).
assert(F1:YcKa entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply YcKc;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YcKa entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcKc;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
pose proof((YcVG track)start entry x h h0 live0 ks0 hp _ _ _ _ _ hdr M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 Low Tz A)as Tx.
destruct(YcKb start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 A)as(h1&live1&ks1&P1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YcKa x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcKc;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
pose proof((YcVG track)start x y h h1 live1 ks1 hp _ _ _ _ _ hdr M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Low Tx B2)as Ty.
destruct(YcKb start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 B2)as(h2&live2&ks2&P2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
exact Ty.
Qed.
End QaOB.

Module QaOC.
Import QaO7 Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaLP Qa7B QaLO Qa7U Qfo QcE.
Theorem YcVI(track:bool) {F}(start s t:state 64 F)h hp live kinds nib len child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->
Yd2 s h hp live kinds ->YeX s h hp live kinds nib len ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YgC live child ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->(YmV track)t hdr.
Proof.
intros M B Site Pool(Data&Low)Ni Ln Ch Valid Le Table Run.
pose proof Pool as(out&dst&sec&Hp&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YTn start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
assert(Sc:YCa(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAR s t hp ret C Hp Cap Sc Run)as Fresh.
destruct Fresh as(_&_&_&Gl&Away).
apply((YcVA track)s t hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Away;left;lia].
Qed.
Definition YcVJ {F} := @YcVI true F.
Theorem YcVK(track:bool) {F}(start s t:state 64 F)h hp live kinds x y z nib len child ret hdr:
let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
Yd2 s h hp live kinds ->YeX s h hp live kinds nib len ->YgC live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->(YmV track)t hdr.
Proof.
intros args call M B At Pool Buf Valid X Y Z Le Table E.
destruct(YcJ1 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:(YmV track)u hdr ->(YmV track)t hdr).
{ intro H;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E.
destruct(clock s=?0)eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _)in E;[discriminate|];injection E as<-;exact H. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
apply End;exact((YcVI track)start entry u h hp live kinds nib len child ret hdr M B Site Pool Buf N Len Ch Valid Le Table Run).
Qed.


Theorem YcVL(track:bool) {F}(start s t:state 64 F)h hp live kinds nib pl child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y27 s ->
Yd2 s h hp live kinds ->YeX s h hp live kinds nib pl ->YgC live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(Y27,s)=(Some(panSem.Return ret),t) ->(YmV track)t hdr.
Proof.
intros M B At Pool Buf Valid X Y Z Le Table E.
let p:=eval hnf in Y27 in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->(YmV track)t hdr).
{ intro R;destruct(YlZ s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exact Table. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8q s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
eapply((YcVK track)start s t h hp live kinds _ _ _ nib pl child ret hdr M B Side Pool Buf Valid X Y Z Le Table Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaOC.

Module QaOD.
Import QaO7 Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaMC QaLQ QaLP QcX QaMD QaOB QaOC QcE.
Theorem YcVM(track:bool) {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ3 s ->
Yd2 s h hp live kinds ->YeX s h hp live kinds ek el ->YeX s h hp live kinds rk rl ->
Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->
Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
w2n hdr<=w2n h ->(YmV track)s hdr ->
evaluate(YcJ3,s)=(Some(panSem.Return ret),t) ->(YmV track)t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 Low Table E.
let p:=eval hnf in YcJ3 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y27,s)=(Some(panSem.Return ret),t))in E.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;
cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];
destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yg0 _ _ _ P)as(oldp& ->);destruct(Yg0 _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcKa en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcKi s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcKa en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcKi s h hp live kinds rk rl pl Incoming B2)]]]]. }
pose proof((YcVH track)start en z h hp live kinds val hdr M B Enter Pool F1 F2 Low Table Run)as Tz.
destruct(YcKd start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&_&_&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
exact((YcVL track)start after u h next more ks ek pl hp ret hdr M B Site Post(Keep ek pl(YcKh s h hp live kinds ek el pl Old B1)) (or_intror Live)X Y Z Low Tz End).
Qed.
End QaOD.

Module QaOE.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6J QjO QaMF QaOD QcE QBJ QJT Qa6K QaK Qag.
Definition YcVN {F}(u:state 64 F)(parent key level len:word 64):=
Ya u YbJ parent/\Ya u(strlit "key")key/\Ya u(strlit "level")level/\Ya u(strlit "klen")len.
Theorem YcVO {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:
code start=Yi ->reached origin start YcDr s ->
Yd2 s h hp live kinds ->Ycz s hdr ->
Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
Ya s YbJ parent ->evaluate(YcDr,s)=(None,t) ->
(Ya t(strlit "res")node/\memory t=memory s/\globals t=globals s/\Yd2 t h hp live kinds/\Ycz t hdr/\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->Ya s k w ->Ya t k w) \/
(w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(YsQ true)u/\
Yd2 u h hp live kinds/\Ycz u hdr/\Ya u(strlit "node")node/\
YcVN u parent key level len/\evaluate(YsQ true,u)=(None,z) /\t=YcQ s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(YBu _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Enter&Run&_&Site&Arm& ->).
pose proof(YP _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(YPg(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(YHU _ _ _ _ _ _ _ E)as Tick.
assert(Call:QJ.entry_call s(strlit "common_prefix_length")Yb0t pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(Yb0u s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl& -> &Bsl&Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YVi s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&_).
assert(T:Ycz u hdr).
{ apply(Yp6 s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u YcDp=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,YcDp;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then(n2w 1:word 64)else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold YcDq in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(YrY _ _ _ _ Guard)in Arm.
assert(Nu:Ya u(strlit "node")node)by exact N.
rewrite(YN4 _ _ _ _ _ Nu Arm);left.
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply YcJ;[congruence|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(YnV _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|auto]]]].
Qed.
End QaOE.

Module QaOF.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaMF QaOD QcE QaOE QM5 QBJ.
Definition ext_delete_arm:=match Y5t with If _ _(If _ arm _) =>arm|_=>panLang.Skip end.
Theorem YcVP {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:
code start=Yi ->reached origin start ext_delete_arm s ->
Yd2 s h hp live kinds ->Ycz s hdr ->
Ya s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->
Ya s YbJ parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(Ya t(strlit "res")node/\Yd2 t h hp live kinds/\Ycz t hdr/\
(forall k w,List.In k[strlit "go";strlit "top"] ->Ya s k w ->Ya t k w)) \/
(w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(YsQ true)u/\
Yd2 u h hp live kinds/\Ycz u hdr/\Ya u(strlit "node")node/\YcVN u parent key level len/\evaluate(YsQ true,u)=(None,z)).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(Yym _ _ _ _ _ _ _ _ At E)as(v&z&Read&At1&R1& ->).
pose proof(Yzc s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by exact Nd.
destruct(Yym _ _ _ _ _ _ _ _ At1 R1)as(v&mid&Read2&Site&Run& ->).
pose proof(Yzc a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
change(reached origin start YcDr en)in Site.
assert(S:Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl/\Ya en(strlit "node")node/\Ya en(strlit "key")key/\Ya en(strlit "level")level/\Ya en(strlit "klen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S&L&N&X&Y&Z).
destruct(YcVO start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R&_&_&P&T&Keep)|(Fit&u&last&A&P&T&N' &Cursor&Call&_)].
- left;split;[repeat(apply YcJ;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w[<-|[<-|[]]]W;repeat(apply YcJ;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last;auto 8].
Qed.
End QaOF.

Module QaOG.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QcE QPa QaOF Qp4 Qyg.
Definition YcVQ:=match Yh guestFn_node_hash with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YcVR {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->reached root start(Yh guestFn_node_hash)s ->Yd2 s h hp live kinds ->
live node ->Ya s(strlit "node")node ->Ycz s hdr ->
(forall u,reached root start YcVQ u ->memory u(node+n2w 24)%w=Word(n2w 0) ->
Ya u(strlit "node")node ->Yd2 u h hp live kinds ->Ycz u hdr ->
forall fin,evaluate(YcVQ,u)=(Some(panSem.Return ret),fin) ->Ycz fin hdr) ->
evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M At P In Nd T Cold E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yzc s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVQ en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycz last hdr);apply(Cold en Next Cell);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact P|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;exact T.
Qed.
End QaOG.

Module QaOH.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM.
Import Q3F QaN ProtectedGlobal Qa3 Qa1 Qa8j QaG.
Definition publish_root_digest:=match YcVQ with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YcVS {F}(s t:state 64 F)hdr node dst len ret:
code s=Yi ->Yb4 s Yc8 Yc7 YG ->
Ya s(strlit "node")node ->Ya s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
Ycz s hdr ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst/\memory t(node+n2w 24)%w=Word dst/\Ycz t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit T E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(YhE _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbH u v _(Var Local(strlit "h"))_ dst(Ybd u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybj _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(YlZ v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
apply(Yp6 s v hdr hdr T(N.le_refl _)).
- rewrite Gv;exact(YbG(strlit "bs")_(@Ybx F _ 6) (discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])eq_refl s u None C Hash).
- rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a S H;rewrite Away by(intro Eq;subst a;lia).
exact(Ybmn s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
End QaOH.

Module QaOI.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QG6 QaO6 QaOG QPa Qyg QBJ QyM.
Definition YcVT {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start YcVQ s ->Yd2 s h hp live kinds ->live node ->Ya s(strlit "node")node ->
memory s(node+n2w 24)%w=Word(n2w 0) ->Ycz s hdr ->evaluate(YcVQ,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Theorem YcVU {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->YcVT root start h hdr ->reached root start nonempty_root_hash s ->
Yd2 s h hp live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Cold At Pool In R Out Low Fit T E.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycz z hdr).
{ apply(YcVR root start en z h hp live kinds hdr node val M Enter Pool In N T);[intros u Hit Cell Nu Pu Tu fin X;exact(Cold u fin hp live kinds node val Hit Pu In Nu Cell Tu X)|exact Run]. }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaD copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(YlZ u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
pose proof(Qex.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(Yp6 after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(QiZ.globals_check_sound _ YAF call eq_refl after u None C Copy);reflexivity end.
Qed.
End QaOI.

Module QaOJ.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK.
Definition allocate_root_digest:=match YcVQ with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YcVV {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=Yi ->Yb4 s Yc8 Yc7 YG ->
Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->Ycz s hdr ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base T E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdT(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yo s p)in Gp;unfold Yo in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb4 en Yc8 Yc7 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc8));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc7));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
assert(Tab:Ycz en hdr).
{ apply(Yp6 s en hdr hdr T(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Glob,FLOOKUP_UPDATE;reflexivity|exact Dz|intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity]. }
destruct(YcVS en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yz);lia)Tab Tail)as(_&_&Fini);exact Fini.
Qed.
End QaOJ.

Module QaOK.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6 Qam Qmd QcX Qa8I Q4Z Qdb Qay QlJ.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->
evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->
exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a& ->);destruct(Y _ eq_refl)as(b& ->);intros[= <- <-];exists a,b;auto.
Qed.
Theorem YcVW {F} (root:prog 64)(start s t:state 64 F)node ret:
mapped start ->reached root start(Yh guestFn_node_rlp)s ->Ya s(strlit "node")node ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\
((memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s) \/
exists en z rv,reached root start(Yh guestFn__node_rlp_fill)en/\Ya en(strlit "node")node/\
en=set_locals(locals en)(dec_clock s) /\memory en(node+n2w 8)%w=Word(n2w 0) /\
evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) /\
memory t=memory z/\globals t=globals z/\memaddrs t=memaddrs z).
Proof.
intros M At Nd E;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 8)%w)as[cached]eqn:Cell;pose proof(Yzc s node 8 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in*;destruct(Y5f entry last g early later ret eq_refl Run)as(w&G&More)end.
assert(K:Ya entry(strlit "cached")cached)by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Eq;injection G as<-.
2:{ destruct(return_pair_words entry last(Var Local(strlit "cached"))(Ykg 16)ret ltac:(intros v B;cbn[eval]in B;rewrite K in B;injection B as<-;eauto) (Yg0 entry _)More)as(a&b& -> & ->);exists a,b;split;[reflexivity|left;auto]. }
apply bool_decide_spec in Eq;subst cached.
lazymatch type of More with context[evaluate(Seq ?test(Seq ?call ?end_),_)]=>
change(evaluate(Seq test(Seq call end_),entry)=(Some(panSem.Return ret),last))in More;
destruct(YaD test _ entry last ret eq_refl More)as(u&Test&More2);
assert(Same:u=entry)by(exact(YMt _ _ entry u C Test));subst u;
destruct(YaD call end_ entry last ret eq_refl More2)as(mid&Fill&End)
end.
destruct(YbC _ _ _ _ _ Fill Logic.I)as(args&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
cbn[extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yh guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Site with reached _ _(Seq ?test _)_=>assert(Skip:evaluate(test,entry)=(None,entry))by(rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity)end.
assert(Path:reached root start(Yh guestFn__node_rlp_fill)(set_locals ls(dec_clock entry))).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Skip]|apply seq_right_run;exact Test]|apply seq_left_run]|].
apply called_run with(rt:=sh);exists[ValWord node];split;[cbn[extra.OPT_MMAP eval];rewrite N;reflexivity|];split;[exact Look|exact(YkC _ _ _ _ Fill)]. }
unfold lookup_code in Look;change(code entry)with(code s)in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct(return_pair_words _ last(Ykg 8)(Ykg 16)ret(Yg0 _ _)(Yg0 _ _)End)as(a&b& -> & ->).
exists a,b;split;[reflexivity|right];eexists _,z,rv;split;[exact Path|];repeat first[exact Body|exact Cell|split|reflexivity].
Qed.
End QaOK.

Module QaOL.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6.
Definition YcVX {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start(Yh guestFn_node_rlp)s ->Yd2 s h hp live kinds ->
live node ->Ya s(strlit "node")node ->Ycz s hdr ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yo t next/\
w2n hdr<=w2n next/\w2n next<=w2n Yz/\Yb4 t Yc8 Yc7 YG/\Ycz t hdr.
Theorem YcVY {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->YcVX root start h hdr ->YcVT root start h hdr.
Proof.
intros M Low Enc s t hp live kinds node ret At Pool In Nd Cell T E.
destruct(YrX _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Enc en z hp live kinds node val Enter Pool In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(YcVV after last hdr node next ptr len ret(YP _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End QaOL.

Module QaOM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc QaKp Qay QaB QQ7 Qgo QDg QaKr Qds.
Definition index_root_tail:=match YcHY with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
End QaOM.

Module QaON.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO QiY.
Definition YcVZ(p:prog 64):=match p with Dec k One(panLang.Load One _)_=>bool_decide(k=strlit "cached")|_=>false end.
Lemma YcVa:forallb(YaG YcVZ YJe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcVb:forallb(YaG YcVZ QiY.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcVc {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site YcVZ YJe a=true ->YcVZ p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ YcVa _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YcVd {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YcVZ p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u) /\Yb4 u Yc8 Yc7 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcVc YfX _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcVc Yml _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcVc YmS _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwl entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
split;[|exact(Y7a entry a b c M Base Mem Sha Sponge p u T3)].
refine(Ym9 YD0 c(w2n YG)Cc _ YcVZ YcVb Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaON.

Module QaOO.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6 Qam Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL.
Definition YcVe {F}(s:state 64 F)hdr:=exists hp,Yo s hp/\w2n hdr<=w2n hp/\w2n hp<=w2n Yz/\
Yb4 s Yc8 Yc7 YG/\Ycz s hdr.
Lemma YcVf {F}(s t:state 64 F)hdr:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->YcVe s hdr ->YcVe t hdr.
Proof.
intros Mem Gl Dom(hp&Hp&Low&Fit&Scr&Tab);exists hp;split;[unfold Yo;rewrite Gl;exact Hp|split;[exact Low|split;[exact Fit|split]]].
- unfold Yb4 in*;rewrite Gl;exact Scr.
- apply(Yp6 s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
Qed.
Theorem YcVg {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->
(forall s hp live kinds,reached root start(Yh guestFn_node_rlp)s ->Yd2 s h hp live kinds ->
w2n hp<=w2n Yz/\Yb4 s Yc8 Yc7 YG) ->
(forall en z hp live kinds node rv,reached root start(Yh guestFn__node_rlp_fill)en ->
Yd2 en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
YcVe en hdr ->evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->YcVe z hdr) ->
YcVX root start h hdr.
Proof.
intros M Low Init Fill s t hp live kinds node ret At Pool In Nd T E.
destruct(YcVW root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
assert(Initial:YcVe s hdr).
{ destruct(Init s hp live kinds At Pool)as(Cap&Scratch);destruct Pool as(o&d&sec&Hp&_&_&Floor&_).
exists hp;repeat first[assumption|split|lia]. }
assert(Result:YcVe t hdr).
{ destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- exact(YcVf s t hdr Mem Gl Dom Initial).
- apply(YcVf z t hdr Mem Gl Dom);apply(Fill en z hp live kinds node rv Ent);[rewrite Same;exact Pool|exact In|exact N|exact Miss|rewrite Same;exact Initial|exact Run]. }
destruct Result as(next&Facts);exists ptr,len,next;auto.
Qed.
End QaOO.

Module QaOP.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOI QRm QPa Qyg.
Theorem YcVh {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->YcVT origin start h hdr ->reached origin start(Yh guestFn_mpt_root)s ->
Y9D s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Cold At(hp&out&scratch&root&sec&live&kinds&Hp&Hs&K&Room&Lo&Kl&High& (Cell&Secure) &Blocks&Graph&Valid&Paths&Height)H O Low Fit T E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(YcV9 s t h dst ret C H Cell O Fit E)as(G&Before).
apply(Yp6 s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
assert(Pool:Yd2 s h hp live kinds)by(exists out,scratch,sec;repeat first[assumption|split]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFO s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(YnV _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YcVU origin start en last h hp live kinds hdr root dst ret M Cold Next Pool In R O Low Fit T Run).
Qed.
End QaOP.

Module QaOQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaw Qam QgB QaNv QDP Qmo Qae QaKp Qq3 QcE Qad QbK QQ QJ QbD QZ Qa1 Qdy Qfo QaS Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import QaOM QaO6 QaKr QDg QaZ QlJ Qay QaB QaK QaO QiZ.
Local Opaque evaluate Yi.
Theorem YcVi {F}(s t:state 64 F)mark dst ret:
mapped s ->Yo s mark ->w2n mark<=w2n Yz ->Ya s(strlit "n")(n2w 0) ->
Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
Yo t mark/\(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n mark ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M Hp Cap Zero Dest Fit Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(av&pc&ls&rt&v&z&last&_&Look&Get&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark v Hp Get)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&b&ps&sh&h&fin&end_& [= <-] &L&New&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFK inside fin mark _ _ h(proj1 M)Hp Cap R S New)as((-> &Room&Limit&G&Keep) &Handle).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq YuW index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
assert(I:Ya head(strlit "i")(n2w 0))by reflexivity.
assert(N:Ya head(strlit "n")(n2w 0))by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Zero).
assert(Skip:evaluate(YuW,head)=(None,head)).
{ change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yin,head)=(None,head)).
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite I,N;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate,Skip in Phase.
destruct(YaD(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ head final ret eq_refl Phase)as(after&Root&Rest).
assert(Mh:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Dh:Ya head(strlit "out")dst)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Dest).
destruct(YbC _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(C:code head=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 M)).
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(root_entry:=st)in*end.
destruct(YcV9 root_entry mid mark dst value C eq_refl(proj1 Handle)eq_refl Fit Call)as(Gl&Before).
destruct(YaD(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ final ret eq_refl Rest)as(released&Release&End).
assert(Mark:Ya(set_locals(locals head)mid)(strlit "mark")mark)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVK(set_locals(locals head)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(YlZ released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(FLOOKUP(globals released)(strlit "heap_ptr")=Some(ValWord mark));rewrite Gr,FLOOKUP_UPDATE;reflexivity|split].
- intros k Ne;change(FLOOKUP(globals released)k=FLOOKUP(globals s)k);rewrite Gr,FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=k))eqn:SameKey;[congruence|].
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k);rewrite Gl;change(FLOOKUP(globals fin)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE,SameKey;reflexivity.
- intros a Old Low;change(memory released a=memory s a);rewrite Mem;change(memory mid a=memory s a);rewrite Before by exact Low;apply Keep;left;lia.
Qed.
End QaOQ.

Module QaOR.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOI QRm QPa Qyg QaOP QaOQ Qdb QlJ Qay QaOM Qam QaKr QDg.
Theorem YcVj {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->YcVT origin start h hdr ->reached origin start index_root_tail s ->
Y9D s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Cold At Graph Mh Dh Mark Low Fit T E.
destruct(YaD(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YbC _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkC _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YcVh origin start _ mid h hdr dst value M Cold Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(YaD(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVK(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(YlZ released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(Yp6(set_locals(locals s)mid)released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End QaOR.

Module QaOS.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import Qex QaNo QEQ QaNw QdI Qfo QaNu QQ7 Qdo QbK QaB QaZ QiZ.
Local Opaque guestAst Yi evaluate.
Import QaO6 QaOG QPa Qyg QBJ QyM QbJ Qad Qaw QaOH QgB QaNl QaK QaOI QaOJ QG6 Qam Qmd QcX Qa8I Q4Z Qdb Qay QlJ QaOK QaOL QaOM QaKr QDg QaON QaOO QaOP QaOR QRm QfW Qaa.
Definition YcVk {F}(start:state 64 F)h hdr(en:state 64 F):=forall z hp live kinds node rv,
reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->
Yd2 en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
YcVe en hdr ->evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->YcVe z hdr.


Theorem YcVl {F}(start s t:state 64 F)h hdr dst mark ret lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
(forall en,lower<=clock en ->YcVk start h hdr en) ->
reached QG.entry_call start index_root_tail s ->Y9D s h ->
Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycz t hdr.
Proof.
intros M Base Low Fill At Graph H O Mark D Fit T E Time.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(YcVj index_root_tail s s t h hdr dst mark ret Ms);try assumption;[|apply reached_root].
apply(YcVY index_root_tail s h hdr Ms Low).
apply(YcVg index_root_tail s h hdr Ms Low).
- intros u hp live kinds P(o&d&sec&Ptr&Rest).
destruct(YcVd start u(Yh guestFn_node_rlp)M Base eq_refl(Yn _ _ _ _ _ _ At P))as((next&Hp&_&Cap) &Scr).
rewrite Ptr in Hp;injection Hp as<-;auto.
- intros en z hp live kinds node rv Site Pool Member N Miss Layout Run.
pose proof(Ywc _ _ _ _ Site)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Fill en ltac:(lia)z hp live kinds node rv(Yn _ _ _ _ _ _ At Site)Pool Member N Miss Layout Run).
Qed.
End QaOS.

Module QaOT.
Import alignment.
Import QZ Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QYm.

Import QaLY QaLZ QaLa QCz Qak.
Import asm.
Import QaLb Qyg QUo Qdt Qzv QVv QaLc Qws Qc5 QaLd QaY Qbx Q4Z QaLe QaLT QjO QaLf QaLg QG6 Q3g QaO Qa7B QaLh QaLi QyM QaL2 QaL1 QaLj QSB QaLk QaLl QaLm QYm QOm Qoc QaKx QFu QaJA QRm QaKo QaS Qfo.
Theorem YcVm {F}(s t:state 64 F)h dst w ret:
code s=Yi ->Y9D s h ->YaJ(w2n dst+16)(globals s) ->
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(Y2c,s)=(Some(panSem.Return ret),t) ->Y9D t h.
Proof.
intros C(hp&out&d&root&sec&live&kinds&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Blocks&Graph&Valid&Paths&AboveKeys)
(hp2&P2&_&Hi)Dst D W E;rewrite Ptr in P2;injection P2 as<-;rewrite Dst in Key;injection Key as<-.
pose proof(w2n_lt hp)as Limit;destruct(YbDm s t dst w ret C D W ltac:(lia)E)as(k&B&_&G&Outside).
destruct(YcJi s t(w2n h+16)(w2n hp)kinds live Y2c(Some(panSem.Return ret))ltac:(lia)Blocks NodeLow Paths AboveKeys E ltac:(intros a La;apply Outside;right;lia))as(New&AboveNew).
exists hp,out,dst,root,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(Y8z h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yq by lia;lia]|split;[exact Blocks|split;[|exact(conj Valid(conj New AboveNew))]]].
eapply(holds_local(Ylz kinds live));[|exact Graph].
intros a(n&In&Edge);pose proof(proj1 Blocks n In)as Fit;pose proof(NodeLow n In)as Above.
destruct(YcHx(kinds n)n a ltac:(lia)Edge)as(Lo&_);apply Outside;right;lia.
Qed.
End QaOT.

Module QaOU.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QYm QaKu QaKt QaKs QbL QRm QaOT.
Lemma YcVn {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yin row ->
Ya row(strlit "m")h ->Ya row(strlit "i")i ->Y9D row h ->
follows_route[binding_tail;seq_first]Yin row indexed_set_call st ->
Ya st(strlit "m")h/\Y9D st h.
Proof.
intros M B Seen H Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
pose proof(YP _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcHU start row Yin M B eq_refl Seen)as(dst&_&Key&Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2c,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(YcVm entry z h dst i val C Own Floor Key D W Run)].
Qed.
End QaOU.

Module QaOV.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):
Ycz s hp ->w2n hp<=w2n next ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycz t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as<-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst Yi evaluate.
Theorem YcVo input ctxt s0 k row st hdr i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yin row ->Ya row(strlit "i")i ->Ycz row hdr ->
follows_route[binding_tail;seq_first]Yin row indexed_set_call st ->Ycz st hdr.
Proof.
intros D start Seen Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcV8 input ctxt s0 k row D Seen)as(dst&bs&Key&Bs&Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2c,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDm entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia)Run)as(n&Limit&_&G&Mem).
apply(block_table_storage_frame row _ hdr hdr bs Own(N.le_refl _)Bs).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals row)(strlit "bs"));rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a High _;apply Mem;right;lia.
Qed.
End QaOV.

Module QaOW.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QYm QaKv QyM QaKx QaKy QRm QaLn QaLl.
Import alignment.
Import Q0X QSB Q3g QHs QaKp QDg Qa6S QaLo QaKr QaKq QaKi.
Lemma YcVp {F}(s:state 64 F)h k a b c d ls rt:
code s=Yi ->Ya s k h ->
QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "m")h.
Proof.
intros C H(vs&Args&Look&_);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yb1b in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaOW.

Module QaOX.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Q0c QaLr QaKw QcE.
Lemma YcVq {F}(s t:state 64 F)hdr:
mapped s ->Ya s(strlit "root")(n2w 0) ->Ycz s hdr ->
evaluate(YBn,s)=(None,t) ->Ycz t hdr/\Ya t(strlit "root")(n2w 0).
Proof.
intros M Old Table E;destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)Y4W=Some vs)in Args;unfold Y4W in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>
cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(proj1 M),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YNm set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcJr entry z v(proj1 M)N Run)as(-> &Mem&G).
split;[|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
apply(Yp6 s _ hdr hdr Table(N.le_refl _)).
- exact(G(strlit "bs")ltac:(discriminate)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma YcVr {F}(s t:state 64 F)hdr handle newroot ret:
Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->w2n hdr<=w2n handle ->Ycz s hdr ->
evaluate(YcHp,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros H R Low Table E;destruct(YcHq s t handle newroot ret H R E)as(G&_&Mem).
apply(Yp6 s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;rewrite Mem;destruct(decide(a=handle));[subst a;lia|reflexivity].
Qed.
End QaOX.

Module QaOY.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QcE QaS.
Theorem YcVs {F}(s t:state 64 F)hdr dst args:
code s=Yi ->YaJ(w2n hdr)(globals s) ->Ycz s hdr ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")args,s)=(None,t) ->
exists r,Ya t dst r/\Ycz t hdr.
Proof.
intros C(hp&Ptr&Floor&Cap)Table E;destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H
|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with S:One=shape_of ?val|- _=>let w:=fresh "word" in destruct(Ye9 val(eq_sym S))as(w& ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
destruct(YaAQ entry z hp v C Ptr Cap ltac:(intros k In;destruct(Sc k In)as[w H];exists(Word w);exact H)Leaf)as(-> &_&_&G&Mem).
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
apply(Yp6 s _ hdr hdr Table(N.le_refl _)).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Leaf)).
- intros a _ Bound;apply Mem;left;lia.
Qed.
End QaOY.

Module QaOZ.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD QYm QaLw QaLt QRm Q5F QcE QaS QaOY.
Definition YcVt {F}(t:state 64 F)h:=exists r,Ya t(strlit "result")r/\Ycz t h/\inactive(strlit "go")t.
Lemma YcVu {F}(s t:state 64 F)h r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r ->
Ycz s h ->inactive(strlit "go")s ->evaluate(YZf,s)=(None,t) ->YcVt t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya4 _ _ _ _ E)as(u&Write&Rotate).
unfold Y4m in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(YrY _ _ _ _ G)in Write;rewrite(YN4 _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(Yf5 no_reads(@Yg5 F)Ybth eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybk(strlit "result")Ybth eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[apply(Yp6 en t h h Ready(N.le_refl _));[rewrite(f_equal snd Obs:globals t=globals en);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Rotate))|intros;rewrite(f_equal fst Obs:memory t=memory en);reflexivity]|].
unfold inactive,Ya;rewrite(Ybk(strlit "go")Ybth eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition YcVv {F}(start:state 64 F)h p:=forall s t,reached QG.entry_call start p s ->
Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YaJ(w2n h)(globals s) ->Ycz s h ->
evaluate(p,s)=(None,t) ->YcVt t h.
Lemma YcVw {F}(start:state 64 F)h k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->
YcVv start h p ->YcVv start h(Dec k sh e p).
Proof.
intros N S G R Next s t At Node Slot Credit Own E;destruct(Yym _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Credit Own Run)as(r&Res&Ready&Off).
exists r;split;[now apply YcJ|split;[exact Ready|apply YcJ;assumption]].
Qed.
Theorem YcVx {F}(start:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->YcVv start h Yea.
Proof.
intros M B;unfold Yea,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply YcVw;[discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Credit Own E;destruct(Ya4 _ _ _ _ E)as(mid&Reset&Rest);
destruct(Ya4 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcX _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(YrY _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
destruct(YcVs en last h(strlit "r")_(YP _ _(proj1 M)_ _ Leaf)Credit Own Choice)as(r&R&Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(YcVu last t h r);[rewrite Code;exact(YP _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybk(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybk(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaOZ.

Module QaOa.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Qa6T Qds Qul QaZ Qfo QYm QaLw QaLx Q5F QaOZ QcE QaS.
Lemma YcVy {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(While YeY Yea)s ->
Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->
YaJ(w2n h)(globals s) ->Ycz s h ->evaluate(While YeY Yea,s)=(None,t) ->YcVt t h.
Proof.
intros M B At Nd Slot Go Credit Own E;assert(G:eval s YeY=Some(ValWord(n2w 1)))by(cbn[YeY Yx8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yea,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Yea eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yea(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcVx start h M B(dec_clock s)u Site Nd Slot Credit Own Row)as(r&R&Ready&Off).
assert(Stop:eval u YeY=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[YeY Yx8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem YcVz {F}(start s t:state 64 F)h ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->
Ya s(strlit "node")(n2w 0) ->YaJ(w2n h)(globals s) ->Ycz s h ->
evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\Ycz t h.
Proof.
intros M B At Nd Credit Own Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1f,Yb1e in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1d in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While YeY Yea,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While YeY Yea)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
destruct(YcVy start entry u h M B Site N ltac:(reflexivity)ltac:(reflexivity)Credit Own Loop)as(r&R&Ready&Off).
destruct(YlZ u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaOa.

Module QaOb.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Q0c QaKw QYm QaLs Q5F QaLt QaLo QaLw QaLy QaOa QcE QaS.
Lemma YcW0 {F}(start s t:state 64 F)hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxX s ->
Ya s(strlit "root")(n2w 0) ->YaJ(w2n hdr)(globals s) ->Ycz s hdr ->
evaluate(YxX,s)=(None,t) ->exists r,Ya t(strlit "root")r/\Ycz t hdr.
Proof.
intros M B Site Old Credit Table E;destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "root")))with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)eqn:?;try discriminate Args end;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Site),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcVz start entry z hdr v M B Visit N Credit Table Run)as(r& -> &Kept).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Kept].
Qed.
End QaOb.

Module QaOc.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QYm QaKv QyM QaKx QaKy QRm QaLn QaLl.
Import alignment.
Import Q0X QSB Q3g QHs QaKo QaLo QcE QaS Qc8 Qah Qa9.
Local Opaque guestAst Yi evaluate.
Theorem YcW1 {F}(start st before:state 64 F)handle(hdr:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")handle ->
YaJ(w2n hdr)(globals st) ->child_run setter_body st Y1W before ->
YaJ(w2n hdr)(globals before).
Proof.
intros M B Site Hm(hp&Hp&Floor&Bound)Edge.
destruct(YcEZ start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcDl entry z hp n val C Hp Lim En Fit Exec)as(hashed&Room&Ret&_).
destruct Ret as(_&Next&Cap&_).
eexists;split;[exact Next|split;[|exact Cap]].
change(w2n hdr<=w2n(Yab hp(n2w(2*key_words hashed n))));lia.
Qed.
End QaOc.

Module QaOd.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QdE QMn QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Q0c QaKw.

Import QYm Q5F QaLo QaLs QaLz QaOX QaOb QcE QaS QaOc QGh QaKo QIJ QaKv QOm Qab QaZ QaN QaB QEQ.
Lemma YcW2 {F}(start s t:state 64 F)hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YHo s ->
Ya s(strlit "root")(n2w 0) ->YaJ(w2n hdr)(globals s) ->Ycz s hdr ->
evaluate(YHo,s)=(None,t) ->exists r,Ya t(strlit "root")r/\Ycz t hdr.
Proof.
intros M B Site Root Credit Table E.
let g:=eval hnf in YHo in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBn YxX,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YBn YxX)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YBn YxX s w G))as At.
destruct(negb _)eqn:Side.
- destruct(YcVq s t hdr(path_mapped _ _ _ _ M At)Root Table E)as(Keep&Key);exists(n2w 0);auto.
- exact(YcW0 start s t hdr M B At Root Credit Table E).
Qed.
End QaOd.

Module QaOe.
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
Import alignment.
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1 QaKS.
Theorem YcW3 {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists out dst,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n out+40<=w2n dst.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcEh YcEi _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcEi hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaD YcEk _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ysj u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yab out(n2w 40))in*.
assert(Hb:Yo b after_hash)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaD YcEl _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ysj b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEj=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbG k _(Ybx k 6)_ Q z t _ Cz End). }
exists out,after_hash;split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|exact Room]].
Qed.
End QaOe.

Module QaOf.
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
Import alignment.
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 QdE QGh Qan Qcb QfO QBC Qla Qqh QaKm QaKn QaOe Qam QDg.
Theorem YcW4 {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YcHS p=true ->reached QG.entry_call start p u ->
exists out key,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YfX(Seq Yml(Seq YmS(Seq mpt_ssz_start(Seq YCF YEz)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcHT YfX _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(YxV entry a M0 Base Mem)as Aa.
destruct(YcHT Yml _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcHT YmS _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcHT mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcHT YCF _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy0 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(YvZ _ YIj ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yml a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmS b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(YQ _ _ _ _ Mpt Md)as Me.
destruct(YbC _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&rt&v&fin&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn L)as ->.
destruct(YcW3(set_locals ls(dec_clock d))fin hp v(proj1 Md)Ptr Hi Run)as(out&key&Hash&Key&Low).
destruct mpt_scratch_checks as(Ch&Sh&_);destruct mpt_index_checks as(Ck&Sk&_).
exists out,key;split;[rewrite(proj2(Yak _ _ Ch _ _ _ _(proj1 Me)Sh T5));exact Hash|split;[rewrite(proj2(Yak _ _ Ck _ _ _ _(proj1 Me)Sk T5));exact Key|exact Low]].
Qed.
End QaOf.

Module QaOg.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QcE QaO4 QE3 Qan QcC QaH Qak QQ QbD Qa1 Qau Qfo QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QaO4 QaOf.
Definition YcW5 {F}(s:state 64 F):=exists out bs,
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs.
Local Opaque guestAst Yi evaluate.
Theorem YcW6 input ctxt s0 k row st i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yin row ->Ya row(strlit "i")i ->
follows_route[binding_tail;seq_first]Yin row indexed_set_call st ->YcW5 st.
Proof.
intros D start Seen Ix(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcW4(set_clock k s0)row Yin M(Yae _ _ _ D)eq_refl Seen)as(out&scratch&Hash&K0&Range).
pose proof(YP _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcV8 input ctxt s0 k row D Seen)as(dst&bs&Key&Bs&Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2c,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDm entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia)Run)as(n&Limit&_&G&Mem).
rewrite Key in K0;injection K0 as<-.
exists out,bs;change(FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs);rewrite G;split;[exact Hash|split;[exact Bs|lia]].
Qed.
End QaOg.

Module QaOh.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QYm QaKv QyM QaKx QaKy QRm QaLn QaLl.
Import alignment.
Import Q0X QSB Q3g QHs QaKo QaLo QcE QaS Qc8 Qah Qa9.
Local Opaque guestAst Yi evaluate.
Import QaOV QaOg QLl Qan QLt QfE Qex.
Theorem YcW7 {F}(start st before:state 64 F)handle hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
Ya st(strlit "m")handle ->YcW5 st ->
YaJ(w2n hdr)(globals st) ->Ycz st hdr ->child_run setter_body st Y1W before ->
Ycz before hdr.
Proof.
intros M B Site Hm(out&bs&Hash&Bs&OutSpan) (hp&Hp&Floor&Bound)Table Edge.
destruct(YcEZ start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcEu start st setter_body M B eq_refl Site)as(Layout&_).
assert(Base:w2n YG<=w2n bs).
{ destruct Table as(b&tab&G&_&Below&_);rewrite Bs in G;injection G as<-;exact Below. }
apply(block_table_storage_frame st _ hdr hdr bs Table(N.le_refl _)Bs).
- assert(Q:keeps_key(strlit "bs")Ydj(Yh guestFn_mpt_nibble_key)=true)by(vm_compute;reflexivity).
exact(Yap _ _(proj1 block_pointer_after_init) (_,entry)C Q _ _ Exec).
- exact(proj1(evaluate_invariants _ _ _ _ Exec)).
- intros a Above Low;set(frame:=YiB a(memory st a)).
refine(YcEx entry z hp n val Yc8 Yc7 YG out frame C Hp Lim En Fit Layout Hash _ _ _ eq_refl Exec).
+pose proof(w2n_lt bs);lia.
+intros x ->;lia.
+destruct Layout as(_&_&_&_&StateEnd&PadEnd);unfold YxW;repeat split;intros x -> (Overlap&_);lia.
Qed.
End QaOh.

Module QaOi.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QaKn QaKq QaKi QaKs.

Import QOm QaKt QaAE QaZ QaB QaN QUh Qa6S Qay Qam QaKv QYm QaKy Q0c QaKx QyM QRm QaLo Q0X QSB.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\
Ygs out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec/\Yj6(w2n hp)live kinds/\holds(Ylz kinds live)(memory s) /\YgC live root/\Yvk s(w2n hp)live kinds/\Ywa s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcHp,s)=(Some(panSem.Return ret),t) ->Y9D t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcHq s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcJi s t(w2n h+16)(w2n hp)kinds live YcHp(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Ylz kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcHx(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.


Import QaOh QaOg QaOd QaOc QaOX QcE QaS.
End QaOi.

Module QaOj.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu.
Definition indexed_set_call:=match Yin with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark Yin indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaKr QaOW Qgo QaOV QcE Qab Qaj QG QaS Qau QGh QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOd Qdb Qay Qa6S Qam QaOi QaOg QaOU QRm Q5F QaKt Qa0 QbL.
Local Opaque guestAst Yi evaluate.
End QaOj.

Module QaOk.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QOm QaKn QaKq QaKi QaKs QbL QaOV QaKt QcE.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qds QaOj QaOi Q5F QRm.
Definition YcW8 {F}(s:state 64 F)hdr h:=Y9D s h/\Ycz s hdr/\Ya s(strlit "m")h.
End QaOk.

Module QaOl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QeD Qg8 Qgi Qg2 QgQ Qan Qgc QaKp Qay QaB QQ7 Qgo QDg QaKr Qds.
Definition index_root_tail:=match YcHY with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Import QaM0 QaOU QaOk QaOi QRm QaKo.
End QaOl.

Module QaOm.
Import QaO7 Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMW QtE QtF QtK QaY Qzv QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD QYm QaLQ QMC Qp4 QDb QaM1 Qi0 QaP QPa QaLx QaM5 Q5F.
Lemma stored_delete_arm {F}(s t:state 64 F)h node:
code s=Yi ->Ya s(strlit "node")node ->path_returned_root s h node ->evaluate(YcKF,s)=(None,t) ->
exists r,Ya t(strlit "res")r/\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(Yf5 YaEy(@YPg F)YcKF eq_refl s t None C E)as Obs.
pose proof(YcK5 s t h node YcKF None Own E(f_equal fst Obs)(f_equal snd Obs))as Ready.
destruct(YcKH s t node C N E)as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply Y5M in Ready as(hp&live&ks&Pool&_);apply Y5M;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Import QcE Qa1 QZ QyM.
Lemma YcW9(track:bool) {F}(s t:state 64 F)hdr h node:
code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->Ya s(strlit "node")node ->
w2n hdr<=w2n h ->(YmV track)s hdr ->evaluate(YXq,s)=(None,t) ->(YmV track)t hdr.
Proof.
intros C(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Lo&Idx&Above&Sec&Blocks&Graph& [Z|In] &_)Nz N Low Table E;[contradiction|].
destruct(Ybi3 s t node C N E)as(G&W).
destruct(Ybi1 s t node C N E)as(Loc&Away).
pose proof(proj1 Blocks node In)as Fit;assert(Span:32<=Ydl(kinds node))by(destruct(kinds node);cbn;lia).
pose proof(w2n_lt hp)as Limit;specialize(Above node In).
apply((YcVA track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Definition YcWA {F} := @YcW9 true F.
Theorem YcWB {F}(s t:state 64 F)h node hdr:
code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
Ya s(strlit "node")node ->Ya s(strlit "top")(n2w 0) ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(Yi2,s)=(None,t) ->
exists r,Ya t(strlit "res")r/\Ycz t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top Low Table E;destruct(Ya4 _ _ _ _ E)as(mid&Reset&Choice).
destruct(YcX _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ne:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node(n2w 0)Ne)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(YnV _ _ _ _ G)in Choice.
destruct(Yym _ _ _ _ _ _ _ _(reached_root _ _)Choice)as(val&z&Read&_&Run& ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1))by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite<-Tag;destruct(memory s node);reflexivity).
pose proof(Yzc entry node 0(n2w 1)val Ne Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya4 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGG en x(n2w 1)C K Reject)as(_& ->).
destruct(Ya4 _ _ _ _ Rest)as(u&W&Arm).
assert(Nn:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(YcKP en u h node C Own Nz Nn W)as(Post&Mem&Loc).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nn).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(YrY _ _ _ _ Test)in Arm.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm)as(r&R&Ready).
pose proof(YcWA en u hdr h node C Own Nz Nn Low Table W)as Tu.
pose proof(Yf5 YaEy(@YPg F)YcKF eq_refl u z None Cu Arm)as Obs.
assert(Tz:Ycz z hdr).
{ apply(Yp6 u z hdr hdr Tu(N.le_refl _));[rewrite(f_equal snd Obs:globals z=globals u);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Arm))|intros;rewrite(f_equal fst Obs:memory z=memory u);reflexivity]. }
exists r;split;[apply YcJ;[discriminate|exact R]|split;[exact Tz|split]].
- apply YcJ;[discriminate|]. unfold Ya;rewrite(Ybk(strlit "go")YcKF eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply YcJ;[discriminate|]. unfold Ya;rewrite(Ybk(strlit "top")YcKF eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End QaOm.

Module QaOn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qck QaT QcP QaM QHd Qao QqC QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE Qrh QLk QLr QLP QtH Qav QfR QKM QtK QbK Qvt QLQ QIj QLO QLJ QGk QDb QHp QjG QaG QHv Qfu QaKX QaK Qag Qa4 Qk9 Qeg QcX QMi QaKU QbL Qip QFK QF3 QaKZ Qcn QMs QaZ Qfo.


Import Qa3 QPA QaFm Qa6H Qa6I Qli QlM QcD Q0c QaLr QaKw QYm.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qay Qam QaLp QaLq Qaw QaB QaM6 Q5F QPa QaLo QaLs QaMF QRm QaLt QjO QVv Qzv QSB QaOm QcE.
Lemma YcWC {F}(s mid:state 64 F)h node hdr:
code s=Yi ->w2n hdr<=w2n h ->Ycz s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->
evaluate(While YeY Yi2,delete_start s)=(None,mid) ->
exists r,Ya mid(strlit "res")r/\Ycz mid hdr/\eval mid Ykk=Some(ValWord(n2w 0)).
Proof.
intros C Low Table Own Nz Tag N Run;set(entry:=delete_start s)in*.
assert(Top:Ya entry YbJ(n2w 0))by reflexivity.
assert(Node:Ya(dec_clock entry)(strlit "node")node)by(unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry YeY=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(Yi2,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfQ Yi2 eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- destruct(YcWB(dec_clock entry)u h node hdr C Own Nz Tag Node Top Low Table Row)as(r&R&Ready&Off&Stack).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u YeY=Some(ValWord(n2w 0)))by(cbn[YeY Yx8 eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as<-;exists r;split;[exact R|split;[exact Ready|cbn[Ykk Yx8 eval];rewrite Stack;reflexivity]].
Qed.
Theorem YcWD {F}(s t:state 64 F)h node hdr ret:
code s=Yi ->w2n hdr<=w2n h ->Ycz s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\Ycz t hdr.
Proof.
intros C Low Table Own Nz Tag Nd E;do 3(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Next& ->);injection Read as<-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While YeY Yi2)(Seq(While Ykk YpY)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While YeY Yi2,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfQ(While YeY Yi2)eq_refl _ _ _ D)).
- destruct(YcWC s u h node hdr C Low Table Own Nz Tag Nd D)as(r&Res&Ready&Off).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(YlZ u _(Var Local(strlit "res"))r ret Res E)as(-> & ->);exists r;auto.
Qed.

Theorem YcWE {F}(s t:state 64 F)h node hdr ret:code s=Yi ->w2n hdr<=w2n h ->Ycz s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->
evaluate(Y4X,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r/\Ycz t hdr.
Proof.
intros C Low Table Own Nz Tag Node E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&Mark&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&Body& ->);injection Read as<-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;
destruct(Ydq a b caller end_ ret ltac:(intros x y v R;destruct(YcJn _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcJn _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn[OPT_MMAP eval]in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YNm,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YNm set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcWD entry finish h node hdr rv C Low Table Own Nz Tag N Inner)as(r& -> &Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaD a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcJo done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlZ u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
exists r;split;[reflexivity|change(Ycz u hdr)].
apply(Yp6 done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
Theorem YcWF {F}(start s t:state 64 F)h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBn s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXf s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
w2n hdr<=w2n h ->Ycz s hdr ->evaluate(YBn,s)=(None,t) ->Ycz t hdr.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;assert(Own:path_returned_root s h node).
{ destruct(YcJv s h Forest)as(k&len&_&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&GLo&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &_);rewrite Cell in R;injection R as<-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact E]]]. }
change(OPT_MMAP(eval s)Y4W=Some vs)in Args;unfold Y4W in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>
cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YNm set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcWE entry z h node hdr v(YP _ _(proj1 M)_ _ Visit)Low Table Own Nz Tag N Run)as(r& -> &Ready).
exact Ready.
Qed.
End QaOn.

Module QaOo.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QaS QdE QMn QaKp QaKo QDg QFu QaKr QaKn QaKq QaKi QaKs.

Import QOm QaKt QaAE QaZ QaB QaN QUh Qa6S Qay Qam QaKv QYm QaKy Q0c QaKx QyM QRm QaLo Q0X QSB.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\
Ygs out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec/\Yj6(w2n hp)live kinds/\holds(Ylz kinds live)(memory s) /\YgC live root/\Yvk s(w2n hp)live kinds/\Ywa s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcHp,s)=(Some(panSem.Return ret),t) ->Y9D t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcHq s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcJi s t(w2n h+16)(w2n hp)kinds live YcHp(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Ylz kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcHx(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.


Import QaOh QaOg QaOd QaOc QaOX QcE QaS QaM0 QqC QaKw QaMG QyM QaLt QaMQ QaLo Q5F Q0c QaOn QaOi QaMJ.
End QaOo.

Module QaOp.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM4 QaG Qws QaM2 QcE QaM8 QaKx.
Theorem YcWG {F}(s t:state 64 F)h hp live kinds hdr p res:
Yd2 s h hp live kinds ->Ycz s hdr ->w2n hdr<=w2n h ->
evaluate(p,s)=(res,t) ->
(forall k,List.In k(List.map strlit["heap_ptr";"mpt_hash_scratch";"mpt_key_scratch";"bs"]) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YvJ(fun a=>w2n hp<=w2n a)(memory s)(memory t) ->
Yd2 t h hp live kinds/\Ycz t hdr/\
forall key len,YeX s h hp live kinds key len ->YeX t h hp live kinds key len.
Proof.
intros(out&dst&sec&Ptr&Hash&Idx&Room&Low&KLow&Above&Secure&Blocks&Graph&Paths&High)Table Order E G W.
pose proof(w2n_lt hp)as Lim.
assert(Keep:forall key len,Yx2 s key len(w2n hp) ->Yx2 t key len(w2n hp)).
{ intros key len S;apply(YcEz s t p res key len(w2n hp)_ E S W).
intros a Byte Touch;pose proof(YcF0 key len(w2n hp)a(proj1 S)Lim Byte);lia. }
assert(Header:forall n,live n ->Yug(kinds n) ->~(w2n hp<=w2n(n+n2w 32)%w) /\~(w2n hp<=w2n(n+n2w 40)%w)).
{ intros n In Kind;pose proof(proj1 Blocks n In)as Fit;destruct Kind as[K|K];rewrite K in Fit;cbn[Ydl]in Fit;split;rewrite Yq by lia;lia. }
split.
- exists out,dst,sec;rewrite(G(strlit "heap_ptr")ltac:(cbn;tauto)),(G(strlit "mpt_hash_scratch")ltac:(cbn;tauto)),(G(strlit "mpt_key_scratch")ltac:(cbn;tauto)).
split;[exact Ptr|split;[exact Hash|split;[exact Idx|split;[exact Room|split;[exact Low|split;[exact KLow|split;[exact Above|]]]]]]].
split;[rewrite W;[exact Secure|rewrite Yq by lia;lia]|split;[exact Blocks|split]].
+apply(Y2Y(Ylz kinds live)_ _ _ W);[|exact Graph].
intros a(n&In&Edge);pose proof(proj1 Blocks n In)as Fit.
destruct(YcHx(kinds n)n a ltac:(lia)Edge);lia.
+split;[|exact(YcKL s t(w2n h+16)live kinds _ W Header High)].
intros n In K;destruct(Paths n In K)as(key&len&P&L&S&Away).
destruct(Header n In K)as(A&B);exists key,len;rewrite(W _ A),(W _ B);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
- split.
+apply(Yp6 s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Bound;apply W;lia].
+intros key len((S&Away) &Floor);split;[split;[|exact Away]|exact Floor];destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
Qed.
End QaOp.

Module QaOq.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM4 QaG Qws QaM2 QcE QaM8 QaKx Qa3 QaOp QKM.
Theorem YcWH {F} ext(s t:state 64 F)h hp live kinds hdr fp sp parent:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n hp<=w2n fp ->w2n fp<=w2n sp ->
Ya s YbJ parent ->push_locals s ext ->Yd2 s h hp live kinds ->Ycz s hdr ->w2n hdr<=w2n h ->
evaluate(YsQ ext,s)=(None,t) ->
Yd2 t h hp live kinds/\Ycz t hdr/\
forall key len,YeX s h hp live kinds key len ->YeX t h hp live kinds key len.
Proof.
intros C Sp Fp Low Order Top Fields Pool Table H E.
pose proof(YcF1 ext s t fp sp parent C Sp Fp Order Top Fields E)as W.
apply(YcWG s t h hp live kinds hdr _ None Pool Table H E).
- intros k Member;refine(YbG k _(Ybx k 6)_ _ s t _ C E).
destruct Member as[<-|[<-|[<-|[<-|[]]]]];destruct ext;vm_compute;reflexivity.
- intros a Away;apply W;lia.
Qed.
End QaOq.

Module QaOr.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaMF QaOD QcE QaOE QM5 QBJ Qai QaOF QaKe QaKf QaOq.
Example ext_arm_push_route:unique_route[declaration_tail;declaration_tail;binding_tail;conditional_no]YcDs ext_delete_arm(YsQ true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcWI {F}(start u:state 64 F)node:code start=Yi ->
reached QG.entry_call start(YsQ true)u ->Ya u(strlit "node")node ->push_locals u true.
Proof.
intros C At N;split;[exists node;exact N|].
destruct(YeF _ _ _ _ _ _ ext_arm_push_route C At)as(s&Site&Path).
destruct Path as(p&a& [= <-] &First&q&b& [= <-] &Second&r&mid& [= <-] &Bind&v&last& [= <-] &Cond&_& <-).
assert(Cb:code b=Yi)by(exact(Yfb _ _ _ _(Yfb _ _ _ _(YP _ _ C _ _ Site)First)Second)).
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ delete_extension_route Cb Bind)as(pc&ls&rt&val&z&_&_& ->).
apply YcGJ in Cond;[|discriminate];destruct Cond as(-> &_).
inversion First;subst;inversion Second;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(Ye9 v(eq_sym Sh))as(w& ->);clear Sh end.
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem YcWJ {F}(start u z:state 64 F)h hp live kinds hdr node:
mapped start ->Y8 u ->
reached QG.entry_call start(YsQ true)u ->Ya u(strlit "node")node ->
Yd2 u h hp live kinds ->Ycz u hdr ->w2n hdr<=w2n h ->
evaluate(YsQ true,u)=(None,z) ->
Yd2 z h hp live kinds/\Ycz z hdr/\
forall key len,YeX u h hp live kinds key len ->YeX z h hp live kinds key len.
Proof.
intros M Arenas At N Pool Table Low Run.
destruct Arenas as(base&fp&sp& (Heap&Fp&Sp) &_&Bound&Floor&Order&_).
pose proof Pool as(out&dst&sec&Hp&_);rewrite Hp in Heap;injection Heap as<-.
destruct(YcGx start u true M At)as(parent&Top).
exact(YcWH true u z h hp live kinds hdr fp sp parent(YP _ _(proj1 M)_ _ At)Sp Fp ltac:(lia)Order Top(YcWI start u node(proj1 M)At N)Pool Table Low Run).
Qed.
End QaOr.

Module QaOs.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMW QtE QtF QtK QaY Qzv QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD QYm QaLQ QMC Qp4 QDb QaM1 Qi0 QaP QaLx QaM5 Q5F QaOm QaMN QPa QcE.
Theorem YcWK {F}(s t:state 64 F)h hp live kinds hdr node:
code s=Yi ->Ya s(strlit "node")node ->Yd2 s h hp live kinds ->live node ->
w2n hdr<=w2n h ->Ycz s hdr ->follows_route YboZ Yi2 s Y5t t ->
let tag:=theWord(memory s node)in
Ya t(strlit "k")tag/\Ya t(strlit "go")(n2w 0) /\
Yd2 t h hp live kinds/\Ycz t hdr/\
(forall key len,YeX s h hp live kinds key len ->YeX t h hp live kinds key len) /\
(forall k w,k<>strlit "go" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros C N Pool In Low Table Path tag.
destruct(YcGL s t node C N Path)as(Nz&_&Run).
set(pre:=YcGK s tag)in*.
assert(Np:Ya pre(strlit "node")node)by exact N.
assert(Own:path_returned_root pre h node)by(apply Y5M;exists hp,live,kinds;exact(conj Pool(or_intror In))).
destruct(YcL3 pre t h hp live kinds node C Pool In Np Run)as(P&Loc&Key).
pose proof(YcWA pre t hdr h node C Own Nz Np Low Table Run)as T.
split;[unfold Ya;rewrite Loc;reflexivity|split;[unfold Ya;rewrite Loc;reflexivity|]].
split;[exact P|split;[exact T|split;[exact Key|]]].
intros k w Ng Nk W;unfold Ya;rewrite Loc;exact(YcGM s tag k w Nk Ng W).
Qed.
End QaOs.

Module QaOt.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaMF QaOD QcE QaOE QM5 QBJ QaOs QaOF QbL.
Theorem YcWL {F}{origin:prog 64}(start s t:state 64 F)node:
code start=Yi ->reached origin start Yi2 s ->
Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(Yi2,s)=(None,t) ->
exists u z,reached origin start Y5t u/\
follows_route YboZ Yi2 s Y5t u/\evaluate(Y5t,u)=(None,z) /\
t=YcQ(set_var(strlit "go")(ValWord(n2w 0))s)z(strlit "k").
Proof.
intros C Site N Nz E;pose proof(YP _ _ C _ _ Site)as Cs.
destruct(Ya4 _ _ _ _ E)as(mid&Reset&Choice).
lazymatch type of Choice with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reset)as Edge1 end.
destruct(YcX _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Nd:Ya entry(strlit "node")node)by exact N.
pose proof(branch_guard entry _ node(n2w 0)Nd)as G;destruct(bool_decide(node=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
lazymatch type of Edge1 with child_run _ _ ?q _=>let p:=eval hnf in q in lazymatch p with If ?g ?y ?n=>
pose proof(branch_run g y n entry _ G)as Edge2 end end.
rewrite(YnV _ _ _ _ G)in Choice.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site Edge1)Edge2)as Next.
destruct(Yym _ _ _ _ _ _ _ _ Next Choice)as(val&fin&Read&Inner&Body& ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory entry(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity).
pose proof(Yzc entry node 0 tag val Nd Cell Read)as ->.
lazymatch type of Body with evaluate(?p,?x)=_=>set(pre:=x)in*;pose proof(dec_run(strlit "k")One _ p entry(ValWord tag)Read eq_refl)as Edge3 end.
destruct(Ya4 _ _ _ _ Body)as(x&Reject&Rest);lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reject)as Edge4 end.
destruct(YcGG pre x tag Cs ltac:(reflexivity)Reject)as(_& ->).
destruct(Ya4 _ _ _ _ Rest)as(u&W&Arm);lazymatch type of Arm with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ W)as Edge5 end.
exists u,fin;split;[eapply reached_child;[eapply reached_child;[exact Inner|exact Edge4]|exact Edge5]|].
split;[|split;reflexivity||exact Arm].
unfold YboZ;cbn[follows_route].
do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
End QaOt.

Module QaOu.
Import Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QYm QaLt QRm QaLo Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QVv QRl QaMA QG6 QaB QaKO QaMB QaLQ QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO Qag QaMF QaOD QcE QaOE QM5 QBJ QaOs QaOF.
Theorem YcWM {F}{origin:prog 64}(start row s t:state 64 F)h hp live kinds hdr node key level len top:
code start=Yi ->reached origin start Y5t s ->
follows_route YboZ Yi2 row Y5t s ->code row=Yi ->
Ya row(strlit "node")node ->theWord(memory row node)=n2w 2 ->
Ya row(strlit "key")key ->Ya row(strlit "level")level ->Ya row(strlit "klen")len ->Ya row(strlit "top")top ->
Yd2 row h hp live kinds ->live node ->w2n hdr<=w2n h ->Ycz row hdr ->
evaluate(Y5t,s)=(None,t) ->
(Ya t(strlit "res")node/\Yd2 t h hp live kinds/\Ycz t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")top) \/
(exists u z,reached origin start(YsQ true)u/\
Yd2 u h hp live kinds/\Ycz u hdr/\Ya u(strlit "node")node/\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcVN u top key level len/\evaluate(YsQ true,u)=(None,z)).
Proof.
intros C At Path Cr Nd Tag K Lv Len Top Pool In Low Table E.
destruct(YcWK row s h hp live kinds hdr node Cr Nd Pool In Low Table Path)as(Kind&Off&P&T&_&Keep).
rewrite Tag in Kind.
pose proof(branch_guard s _(n2w 2)(n2w 1)Kind)as G1.
pose proof(branch_guard s _(n2w 2)(n2w 2)Kind)as G2.
let q:=eval hnf in Y5t in lazymatch q with If ?g ?p ?n=>change(evaluate(If g p n,s)=(None,t))in E;
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p n s _ G1))as Next end.
rewrite(YnV _ _ _ _ G1)in E.
lazymatch type of E with evaluate(If ?g ?yes ?no,_)=_=>pose proof(reached_child _ _ _ _ _ _ Next(branch_run g yes no s _ G2))as Arm end.
rewrite(YrY _ _ _ _ G2)in E.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
change(reached origin start ext_delete_arm s)in Arm.
change(evaluate(ext_delete_arm,s)=(None,t))in E.
destruct(YcVP start s t h hp live kinds hdr node seg sl key level len top C Arm P T
(Keep(strlit "node")_ ltac:(discriminate)ltac:(discriminate)Nd)Seg Sl
(Keep(strlit "key")_ ltac:(discriminate)ltac:(discriminate)K)(Keep(strlit "level")_ ltac:(discriminate)ltac:(discriminate)Lv)
(Keep(strlit "klen")_ ltac:(discriminate)ltac:(discriminate)Len) (Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)E)as[(R&Post&Tab&Loc)|(Fit&u&z&A&Post&Tab&N&Cursor&Run)].
- left;split;[exact R|split;[exact Post|split;[exact Tab|split;apply Loc;[left;reflexivity|exact Off|right;left;reflexivity|exact(Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)]]]].
- right;exists u,z;auto 10.
Qed.
End QaOu.
