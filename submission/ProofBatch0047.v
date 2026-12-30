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
Module QVy.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY.
Definition YcSW:=strlit "system_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition YcSX k sh e:=match sh with One=>bool_decide(k=YcSW) &&Yb5Q e output_scratch|_=>false end.
Definition YcSY(e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=YcSW) &&bool_decide(w=n2w 0)|_=>false end.
Lemma YcSZ e:YcSY e=true ->e=Ya6i YcSW.
Proof.
unfold YcSY;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as(A&B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive system_phase:=unseen|captured|guarded.
Definition YcSa phase k:=if bool_decide(k<>YcSW/\k<>strlit "out")then phase else unseen.
Definition YcSb phase p:=if framed YcSW p&&framed(strlit "out")p then phase else unseen.
Definition capture_phase phase k sh e:=if YcSX k sh e then captured else YcSa phase k.
Definition guard_phase phase e:=match phase with captured=>if YcSY e then guarded else unseen|_=>unseen end.
Definition YcSc phase f(args:list(exp 64)):=match args with[Var Local k]=>if bool_decide(f=strlit "scratch_release" /\k=YcSW)then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint YcSd phase(p:prog 64):=match p with|Dec k sh e q=>YcSd(capture_phase phase k sh e)q|If g a b=>YcSd(guard_phase phase g)a&&YcSd unseen b|Seq a b=>YcSd phase a&&YcSd(YcSb phase a)b|While _ q=>YcSd unseen q|DecCall _ _ f args q=>YcSc phase f args&&YcSd unseen q|panLang.Call(Some(_,Some(_,(_,q))))f args=>YcSc phase f args&&YcSd unseen q|panLang.Call _ f args=>YcSc phase f args|_=>true end.
Definition system_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=YcSd unseen(fst(snd(snd d))).
Example all_system_releases_guarded:forallb system_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YcSe {F} (s:state 64 F)f args b ls sh:code s=Yh ->QJ.entry_call s f args b ls sh ->YcSd unseen b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_system_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yh evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with unseen=>True|_=>exists out w capture sh q,reached root start(Dec YcSW sh output_scratch q)capture/\
Ya capture(strlit "out")out/\Yj capture out 80=panSem.Word w/\Ya s(strlit "out")out/\Ya s YcSW w/\(phase=guarded ->w<>n2w 0)end.
Lemma YcSf phase(s u:state 64 F):FLOOKUP(locals u)YcSW=FLOOKUP(locals s)YcSW ->FLOOKUP(locals u)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->observed phase s ->observed phase u.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros L O(out&w&st&sh&q&At&K&Cell&Out&M&N);exists out,w,st,sh,q;unfold Ya in*;rewrite L,O;auto 8.
Qed.
Lemma YcSg phase k sh e q(s:state 64 F)v:reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed phase s ->observed(capture_phase phase k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold capture_phase;destruct(YcSX k sh e)eqn:Q.
- destruct sh;try discriminate Q;apply andb_true_iff in Q as(Key&ReadExpr);apply bool_decide_spec in Key;apply Yb5R in ReadExpr;subst k e.
destruct(Yfh v(eq_sym Sh))as(w& ->);destruct(YIK _ _ _ _ V)as(out&O&Cell).
exists out,w,s,One,q;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
- unfold YcSa;destruct(bool_decide _)eqn:Good;[apply bool_decide_spec in Good|exact I].
apply(YcSf phase s _);try exact Old;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Lemma YcSh phase g(s:state 64 F)w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->observed phase s ->observed(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On(out&mark&capture&sh&q&R&K&Cell&O&M&_).
unfold guard_phase;destruct(YcSY g)eqn:Q;[|exact I];apply YcSZ in Q;subst g.
exists out,mark,capture,sh,q;split;[exact R|split;[exact K|split;[exact Cell|split;[exact O|split;[exact M|intros _ Z;subst mark]]]]].
cbn[Ya6i eval]in G;rewrite M in G;injection G as<-;discriminate On.
Qed.
Theorem YcSi p s:code start=Yh ->reached root start p s ->exists phase,YcSd phase p=true/\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(phase&Check&Ob);pose proof(YP _ _ C _ _ Site)as Code;destruct H;cbn[YcSd]in Check.
+exists(capture_phase phase x sh e);split;[exact Check|eapply YcSg;eassumption].
+exists phase;apply andb_true_iff in Check;tauto.
+exists(YcSb phase p);apply andb_true_iff in Check;split;[tauto|].
unfold YcSb;destruct(_&&_)%bool eqn:Kept;[apply andb_true_iff in Kept as(K&O)|exact I].
apply(YcSf phase s u);[exact(Ybi _ _ K _ _ _ H I)|exact(Ybi _ _ O _ _ _ H I)|exact Ob].
+apply andb_true_iff in Check as(A&B);destruct(negb _)eqn:On.
*exists(guard_phase phase g);split;[exact A|exact(YcSh _ _ _ _ H On Ob)].
*exists unseen;exact(conj B I).
+exists unseen;split;[exact(YcSe s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact(YcSe s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
End Observed.
Theorem YcSj {F} (start s:state 64 F)scratch frame:code start=Yh ->reached QG.entry_call start(Y2f(strlit "scratch_release")(Yb5O system_pair))s ->pair_words system_pair s scratch frame ->scratch<>n2w 0/\
exists out capture sh q,reached QG.entry_call start(Dec YcSW sh output_scratch q)capture/\
Ya capture(strlit "out")out/\Yj capture out 80=panSem.Word scratch/\Ya s(strlit "out")out/\Yj s out 88=panSem.Word frame.
Proof.
intros C Site(M&out&O&Fm);destruct(YcSi start _ s C Site)as(phase&Q&Ob).
destruct phase;try discriminate Q;destruct Ob as(p&mark&st&sh&q&At&K&Cell&P&Local&NZ).
unfold Ya in M,O,P,Local;change(FLOOKUP(locals s)YcSW=Some(ValWord scratch))in M;rewrite M in Local;injection Local as<-.
rewrite O in P;injection P as<-;split;[exact(NZ eq_refl)|exists out,st,sh,q;auto 7].
Qed.
End QVy.
Module QaNc.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbC Qmn QbE QDB QaD0 QVy Qkr QY QDW.
Open Scope N_scope.
Local Opaque evaluate Yh.
Example system_mark_definition:YoN=Dec(strlit "system_mark")One output_scratch YbfE.
Proof. vm_compute;reflexivity. Qed.
Example system_len_definition:YbfC=Dec(strlit "system_ret_n")One(panLang.Load One(YbiU 48))Ybf6.
Proof. vm_compute;reflexivity. Qed.
Example system_guard_definition:exists g,YbfD=If g YbfC panLang.Skip.
Proof. eexists;vm_compute;reflexivity. Qed.
Example system_guard_sequence:exists q,YbfE=Seq YbfD(panLang.Return q).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YcSk {F} key sh e p(s t:state 64 F):child_run(Dec key sh e p)s p t ->exists value,eval s e=Some value/\t=set_var key value s.
Proof. intro Edge;inversion Edge;subst;eauto. Qed.
Lemma YcSl {F} g l r p(s t:state 64 F):child_run(If g l r)s p t ->t=s.
Proof. intro Edge;inversion Edge;reflexivity. Qed.
Local Opaque YoN YbfE YbfD YbfC Ybf6.
End QaNc.
Module QaNd.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbC Qmn QbE QDB QaD0 QVy Qkr QY QDW.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaNc QbN Qe6 Qbr QaO Qam.
Local Opaque YoN Yfb YbfH YbfI Ybf.
Lemma YcSm {F} key shape f args tail(s t:state 64 F)p:child_run(DecCall key shape f args tail)s p t ->
(exists ls rt,QJ.entry_call s f args p ls rt/\t=set_locals ls(dec_clock s)) \/
(exists body ls rt value returned,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),returned) /\
p=tail/\ t=set_var key value(set_locals(locals s)returned)).
Proof.
intro Step;inversion Step;subst;[left;do 2 eexists;split;[eassumption|reflexivity]|right;do 5 eexists;repeat split;try eassumption;reflexivity].
Qed.
Example system_tail_distinct_from_wrapper:YbfH<>Ybf.
Proof. vm_compute;discriminate. Qed.
End QaNd.
Module QaNe.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qco Qc4 Qdx Qmd Qax Qrh Qfl Qeu Qfk Qe6 Qbr QdJ Qdq QAd QDB QEu QDW Qmn QbE Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaDk QaNc QaNd QbN QaD0 Qkr QaO.
Example retention_keeps_scratch_mark:framed(strlit "system_mark")Ybf7=true.
Proof. vm_compute;reflexivity. Qed.
End QaNe.
Module QV3.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbC Qmn QbE QDB QaD0 QVy Qkr QY QDW QaNc QbN Qe6 Qbr QaO Qam.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qco Qc4 Qdx Qmd Qax Qrh Qfl Qeu Qfk Qe6 Qbr QdJ Qdq QAd QDB QEu QDW Qmn QbE Qai QG QY Qab QaDk QbN QaD0 Qkr QaO QaNc QaNe QaNd.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YcSn {F} (start before:state 64 F)out scratch:code start=Yh ->reached QG.entry_call start Ybf6 before ->Ya before(strlit "out")out ->Ya before(strlit "system_mark")scratch ->exists captured,reached QG.entry_call start YoN captured/\
clock before=clock captured/\ memory before=memory captured/\Ya captured(strlit "out")out/\Yj captured out 80=panSem.Word scratch.
Proof.
intros Code At O S;destruct system_mark_ancestry as(Len&Guard&SeqC&Declaration).
destruct(Yko _ _ _ _ _ Len Code At eq_refl)as(a&PA&XA).
destruct(Yko _ _ _ _ _ Guard Code PA eq_refl)as(b&PB&XB).
destruct(Yko _ _ _ _ _ SeqC Code PB eq_refl)as(c&PC&XC).
destruct(Yko _ _ _ _ _ Declaration Code PC eq_refl)as(d&PD&XD).
rewrite system_len_definition in XA.
rewrite system_mark_definition in XD.
destruct system_guard_definition as(g&B);rewrite B in XB.
destruct system_guard_sequence as(q&D);rewrite D in XC.
destruct(YcSk _ _ _ _ _ _ XA)as(len&_& ->).
pose proof(YcSl _ _ _ _ _ _ XB)as Same;subst a.
destruct(seq_child_cases _ _ _ _ _ XC)as[[_ ->]|[Impossible _]].
2:{ rewrite B in Impossible;discriminate. }
destruct(YcSk _ _ _ _ _ _ XD)as(mark&Read& ->).
unfold Ya in O,S;cbn[set_var set_locals locals]in O,S;rewrite !FLOOKUP_UPDATE in O,S;injection S as Mark;subst mark.
destruct(YIK _ _ _ _ Read)as(ptr&Ptr&Field).
change(FLOOKUP(locals d)(strlit "out")=Some(ValWord out))in O.
unfold Ya in Ptr;rewrite O in Ptr;injection Ptr as Eq;subst ptr.
exists d;split;[exact PD|split;[reflexivity|split;[reflexivity|split;[exact O|exact Field]]]].
Qed.
Theorem YcSo {F} (start mark:state 64 F)out:code start=Yh ->reached QG.entry_call start YoN mark ->Ya mark(strlit "out")out ->exists entry returned before,reached QG.entry_call start Ybf entry/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached QG.entry_call start Yfb before/\
Ya before(strlit "out")out/\ clock before=clock returned/\
evaluate(Ybm,before)=(None,mark) /\memory before=memory returned/\globals before=globals returned.
Proof.
intros C At Out;destruct system_output_ancestry as(Inc&SeqC&Bind).
destruct(Yko _ _ _ _ _ Inc C At eq_refl)as(before&P0&X0).
destruct(Yko _ _ _ _ _ SeqC C P0 eq_refl)as(cont&P1&X1).
destruct(Yko _ _ _ _ _ Bind C P1 eq_refl)as(call&P2&X2).
rewrite system_incorporate_shape in X0;destruct(seq_child_cases _ _ _ _ _ X0)as[[Bad _]|[_ Incorporated]].
{ unfold Ybm in Bad;rewrite system_mark_definition in Bad;discriminate Bad. }
assert(IncAt:reached QG.entry_call start Ybm before).
{ rewrite system_incorporate_shape in P0;eapply reached_child;[exact P0|apply seq_left_run]. }
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1)as[[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct system_binding_shape as(args&Shape);rewrite Shape in X2.
pose proof(YP _ _ C _ _ P2)as CallCode.
destruct(YcSm _ _ _ _ _ _ _ _ X2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
{ destruct Entry as(vs&_&L&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl L)as Eq.
exact(False_rect _(system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs&Args&Look&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl Look)as ->.
unfold Ya in Out;rewrite(Ybi(strlit "out")Ybm eq_refl _ _ _ Incorporated Logic.I)in Out.
cbn[set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as Eq;subst value.
exists(set_locals ls(dec_clock call)),returned,(set_var(strlit "out")(ValWord out)(set_locals(locals call)returned)).
repeat split;try assumption;try reflexivity.
rewrite Shape in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
Qed.
Theorem YcSp {F} (start s:state 64 F)scratch frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Ybex system_pair)s ->YD QG.entry_call start(clock s+1) ->YC QG.entry_call start(clock s+1) ->eval s(Yb5O system_pair)=Some(ValWord scratch) ->eval s(Yb5P system_pair)=Some(ValWord frame) ->exists out entry returned incorporated finish,reached QG.entry_call start Ybf entry/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned) /\
reached QG.entry_call start Yfb incorporated/\
Ya incorporated(strlit "out")out/\clock s<=clock finish/\clock incorporated=clock returned/\
evaluate(Ybm,incorporated)=(None,finish) /\
memory incorporated=memory returned/\globals incorporated=globals returned/\
Yj finish out 80=panSem.Word scratch/\Yj finish out 88=panSem.Word frame.
Proof.
intros M B At Prior Saved S Fm.
destruct(Ybiy start s M B At Prior Saved)as(before&out&entry&returned&Entry&Run&Time&Parent&CopySite&Copy&Out&OutS&Keep).
destruct(Yb5X system_pair s scratch frame S Fm)as(Mark&p&P&Cell).
unfold Ya in P,OutS;rewrite OutS in P;injection P as Eq;subst p.
assert(SavedMark:Ya before(strlit "system_mark")scratch).
{ unfold Ya in Mark|-*;rewrite<-(Ybi _ _ retention_keeps_scratch_mark _ _ _ Copy Logic.I);exact Mark. }
pose proof(evaluate_clock _ _ _ _ Copy)as CopyClock.
destruct(YcSn start before out scratch(proj1 M)Parent Out SavedMark)as(finish&Cap&Tm&Mem&OutFinish&Field).
destruct(YcSo start finish out(proj1 M)Cap OutFinish)as(en&ret&inc&En&Body&IncAt&BoundOut&SameClock&IncRun&Memory&Globals).
exists out,en,ret,inc,finish;repeat split;try assumption;try lia.
unfold Yj in*;rewrite<-Mem,<-(Keep 88(or_intror eq_refl));exact Cell.
Qed.
End QV3.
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
Import QN QT Qaf QJ Qbt QbX QaP QaT QqF Qck QbN Qay Qap Qaa.
Import QdR Qfw.
Local Opaque evaluate Yh.
Local Abbreviation YhS:= (Yi guestFn_merge_tx_into_block).
Import Qax.
Local Abbreviation YcSq:= (Yi guestFn_update_builder_from_tx).
Definition YcSr:=map strlit["htab_item";"memeq";"u256_eq"].
Definition Ywh(names:list mlstring)f:=existsb(fun name=>bool_decide(f=name))names.
Example builder_decl:FLOOKUP Yh(strlit "update_builder_from_tx")=Some([],(YcSq,One)).
Proof. vm_compute;reflexivity. Qed.
End Qjw.
Module QWd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qag QjO QbN ProtectedGlobal.
Open Scope N_scope.
Definition incorporation_functions:=Eval vm_compute in
grow_preparation 24[strlit "incorporate_tx_into_block"].
End QWd.
Module Qvg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfI Qah Qac Qfw QJ Qaf QN QT QG QaP QgO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YcSs(p:prog 64):=match p with panLang.Break|panLang.Continue=>true|_=>false end.
Lemma YcSt {F} root(s:state 64 F)a p:YcSs p=true ->YbkC root s a p.
Proof.
destruct p;cbn[YcSs];try discriminate;intros _ u t r At Call _;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;injection Call as<- <-;reflexivity.
Qed.
Section FrameChecker.
Variable writer:funname->bool.
Fixpoint returning_tree(depth:nat)(name:funname):bool:=if writer name then true else match depth with|O=>false|S k=>match FLOOKUP Yh name with|Some(_,(body,_))=>effect_body YcSs(fun _ _=>false)(returning_tree k)body|None=>false end end.
Lemma YcSu {F} root(s:state 64 F)a:code s=Yh ->YbkD root s a writer ->forall depth,YbkD root s a(returning_tree depth).
Proof.
intros C Frontier depth;induction depth as[|d IH];intros f vs body ls rt Allowed Lookup u t ret At Call;cbn[returning_tree]in Allowed;destruct(writer f)eqn:W.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- discriminate Allowed.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- destruct(FLOOKUP Yh f)as[[params[p sh]]|]eqn:Decl in Allowed;[|discriminate Allowed].
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YbkF root s a C YcSs(fun _ _=>false)(returning_tree d)IH(YcSt root s a)ltac:(intros;discriminate)p Allowed u t _ At Call I).
Qed.
End FrameChecker.
Import QdR Qrx.
End Qvg.
Module QdL.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap.
Definition Yl6 {F}(s:state 64 F)frame:=exists sp fp,Yj s frame 208=panSem.Word sp/\Yj s frame 224=panSem.Word fp/\
w2n sp<=scratchEnd/\aligned 3 sp/\YW8 sp fp.
Local Opaque guestAst.
End QdL.
Module Qe2.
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
Import QG QT QN QJ Qaf Qab QQ Qaj Qav QbG Qfe Qw3 Q2q QvS Qai QbE Qau QjL QAl QdL Qe9 QV1 QiW QbD QY QbC QcH QCb QU QZ QaK QbB QlW QdG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qap Qgp.
Definition opened_child_layout {F}(t:state 64 F)child:=YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Theorem Y1R input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt ->evaluate(Yfv,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yl6 t child/\ opened_child_layout t child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yfv en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWU en t _ Run)as Strict.
pose proof(Y3I start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ C _ _ Site),Ybpv in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Yfh v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&msg&Arg&Msg).
destruct(YbdY start x msg C Site Arg)as(proc&Clock&At&Ptr&_).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YcST start proc msg(lower+1)M(YL3 start(lower+1)M B U P)ltac:(lia)At Ptr)as Extent.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yj en msg 120)as[len]eqn:L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YGE en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Length.
destruct(Yayn en t parent(n2w 0)msg fp sp len g bank _ Me Empty Ev Cur Kind Msg Fp Sp
Order(or_introl Gap)Room L Length G Bank Run)as(rec&E&Active&X&Y).
injection E as<-;split;[exists sp,fp;unfold YW8;auto 7|].
assert(Arena0:YbQI en)by(exists fp,sp;auto 7).
destruct(YbQJ en t _(proj1 Me)Arena0 Run)as(f&Eq&Record);injection Eq as<-.
destruct(YTD en t parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Length G Bank Run)as(f&_&Eq&_&_&_&_&_&Rec).
injection Eq as<-;split;[exact Record|split;assumption].
Qed.
End Qe2.
Module Qrn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ QbB Qap QcH QCb Qdq QiT Qaf Qe2 QdL Qaa Qaj Qai QbE QaK Qfe QjL Qe9 Qac.
Import SourceSemantics.
Local Opaque Yh guestAst evaluate.
Lemma YcSv {F}(s t:state 64 F)p name args ps callee tail child:code s=Yh ->prefix_target(Yn9 name)[]p=Some(DecCall(strlit "child")One name args tail) ->FLOOKUP Yh name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->evaluate(p,s)=(Some(panSem.Return(ValWord child)),t) ->exists caller ls rt opened after last,reached p s(DecCall(strlit "child")One name args tail)caller/\
QJ.entry_call caller name args callee ls rt/\
reached p s callee(set_locals ls(dec_clock caller)) /\
evaluate(callee,set_locals ls(dec_clock caller))=(Some(panSem.Return(ValWord child)),opened) /\
reached p s tail after/\Yl after=Yl opened/\Ya after(strlit "child")child/\
evaluate(tail,after)=(Some(panSem.Return(ValWord child)),last) /\memory t=memory last.
Proof.
intros C Prefix D Check Run;destruct(YgK _ _ _ _ Prefix _ _ _ _ _(reached_root p s)Run)as(b&z&Path&At&_&E).
destruct(YrC _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yyx _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(eq_trans(Ylt _ _ _ _ At)C)as Cb.
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(Yfh v(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQG 12(strlit "child")tail Check after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0n _ _ _ _ _ _ _ _ E);lia).
exists b,ls,sh,mid,after,last;split;[exact At|split;[exists vs;auto|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Ptr|split;[exact Exec|]]]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory z)in M;rewrite M.
exact(YbRk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
Definition YcSw {F}(start:state 64 F)lower tail:=forall s t frame,reached QG.entry_call start tail s ->Ya s(strlit "child")frame ->Yl6 s frame ->evaluate(tail,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->Yl6 t frame.
Lemma YcSx {F}(s t:state 64 F)frame:memory t=memory s ->Yl6 s frame ->Yl6 t frame.
Proof. intros M(sp&fp&X&Y&Bound&A&O);exists sp,fp;unfold Yj in*;rewrite M;auto. Qed.
Definition YcSy {F}(start:state 64 F)lower:=forall s t frame,reached QG.entry_call start Yay s ->Ya s(strlit "child")frame ->opened_child_layout s frame ->Yl6 s frame ->evaluate(Yay,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->Yl6 t frame.
Theorem YcSz input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YcSy start lower ->forall s t frame,reached QG.entry_call start Ycj s ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->Yl6 t frame.
Proof.
intros D start Prior Saved ProcessTail.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
intros s t frame At Run Time.
destruct(YcSv s t _ _ _ _ _ _ frame(YP _ _ C _ _ At)process_open_site Ybpv(proj2 child_return_checks)Run)as(b&ls&rt&mid&after&last&Visit&Enter&Open&Body&Post&M&Ptr&Tail&Last).
pose proof(YBh _ _ _ _ Open)as Before;rewrite Run,Body in Before;cbn[snd]in Before.
pose proof(YBh _ _ _ _ Post)as After;rewrite Run,Tail in After;cbn[snd]in After.
destruct(Y1R input ctxt s0 k b ls rt mid frame lower D Prior Saved(Yn _ _ _ _ _ _ At Visit)Enter Body ltac:(lia))as(Packet&Layout).
apply(YcSx last t frame Last).
exact(ProcessTail after last frame(Yn _ _ _ _ _ _ At Post)Ptr
ltac:(change(opened_child_layout(Yl after)frame);rewrite M;exact Layout)
(YcSx mid after frame(f_equal(@memory _ _)M)Packet)Tail ltac:(lia)).
Qed.
End Qrn.
Module QeL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Example system_entry_after_state_init:forallb(cut_entry Yd4 YHT YM8)(functions guestAst)=true/\
Yfc Yd4 YHT YM8 QG.entry_call=true/\
Yfc Yd4 YHT YM8(Yi guestFn_process_unchecked_system_transaction)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcT0 {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeo st ->exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\YaJ(w2n buf+64)(globals st).
Proof.
intros M Base Site.
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcPw start _ last v M Base E Run)as(buf&Key&Floor).
exists buf;auto.
Qed.
Import QpN Q4Q Qxx QaK Qdm Qbw Qac Qrn.
End QeL.
Module Qcz.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import QaKU Qjg ProtectedGlobal Qag Qax QcG Qmd Qeu QaS Qdx Qc4.
Definition YaH:=strlit "mpt_nib_scratch".
Definition YcT1:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32)].
Definition YcT2:=Seq YcEn(Seq YcEo YcEm).
Theorem YcT3 {F}(s t:state 64 F)hp ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists buf,FLOOKUP(globals t)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcT1(Seq(Yls YaH 64)YcT2),s)=(Some(panSem.Return ret),t))in E.
pose proof(YcEk YcT1 _ s t hp ret eq_refl C H Hi E)as First.
destruct(allocation_result YcT1 hp(globals s))as[buf gs].
destruct First as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaD(Yls YaH 64)YcT2 u t ret eq_refl Tail)as(b&Alloc&Rest).
destruct(Ysx u b YaH 64 buf Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(nh:=Yab buf(n2w 64))in*.
assert(Hb:Yo b nh)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaD YcEn _ b t ret eq_refl Rest)as(v&Hash&Next).
destruct(Ysx b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh&Vh&_&Gv).
set(kh:=Yab nh(n2w 40))in*.
assert(Hv:Yo v kh)by(unfold Yo;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cb)as Cv.
destruct(YaD YcEo _ v t ret eq_refl Next)as(z&Key&End).
destruct(Ysx v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk&Zk&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEm=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(YbI k _(Ybx k 6)_ Q z t _ Cz End)).
exists buf;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
exists(Yab kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qcz.
Module QfB.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ QaEk QaHX QaHY QoP QJl QcT QDv QaN9 QaNA QY QRm QcX QJ Qa0B QaNB.
Import alignment.
Import QaNG Qad Qae QaEe QaNH Qa3K QbH Qau Qf4 QlD QaS Qdk Qa2 QcL QaNI QaNJ QGs Qft Qbj Qax Qgb Qne Qay QaZ QaNQ QG QfC QcV QaO Qah Qac QcD.
Definition YxO:=YcQG(strlit "hdr").
End QfB.
Module Qc9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import QeL QaT Qc2 Qcz QdQ.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")Ydm)(functions guestAst)=true/\keeps_key(strlit "bs")Ydm Yeo=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QfB Qem QaO Qdg QcD QaNB QcV Qgb Qfy Qac Qah QfC Qld QdP Qaf.
Local Abbreviation system_body:=(Yi guestFn_process_unchecked_system_transaction).
End Qc9.
Module Qdl.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH.
Import QDz Qc9 QeB Qa7 Qan Qab Qdg QaS.
Example initialized_block_key_frame:keeps_key(strlit "bs")Ydm YBc=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcT4 {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_state_init)s ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YcS1 start u YOv M Base eq_refl Visit)as(bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Yls(strlit "bs")80)YBc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[|exact Low];rewrite Gl,(Yar _ _(proj1 block_pointer_after_init) (YBc,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End Qdl.
Module QaNf.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip QbH Qbd Qsb QY QDY QDZ Qcd Qf3 Qbv QcG.
Lemma YcT5 {F}(s t:state 64 F)buf ret:mapped s ->Yo s buf ->w2n buf<=w2n Yz ->evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)sk_key=Some(ValWord buf).
Proof.
intros M H Hi E;change(evaluate(Seq Ybnt YcPu,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD Ybnt YcPu s t ret eq_refl E)as(mid&A&Tail).
destruct(Ysx s mid sk_key 64 buf(proj1 M)H Hi eq_refl A)as(_&_&_&G).
rewrite(Yar _ _ sk_alloc_callees(YcPu,mid) (proj1(YQ _ _ _ _ A M))eq_refl _ _ Tail).
change(FLOOKUP(globals mid)sk_key=Some(ValWord buf));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcT6 {F}(s t:state 64 F)base hp ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yz ->evaluate(Ybnh,s)=(Some(panSem.Return ret),t) ->exists buf,FLOOKUP(globals t)sk_key=Some(ValWord buf) /\records_in_order t base hp buf[YaF].
Proof.
intros M G Hp Al Low Room Limit Run;destruct(YcO _ _ _ _ _ _ Run)as(u&W1&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(v&W2&Last).
destruct(YcRu s u base 56 G W1)as(G1&_).
destruct(YcRu u v base 64 ltac:(rewrite G1;exact G)W2)as(G2&_).
destruct(Ybne(strlit "bs")80[YaF]journal_tail v t base hp ret(or_intror eq_refl)eq_refl(YQ _ _ _ _ W2(YQ _ _ _ _ W1 M))ltac:(rewrite G2,G1;exact G)ltac:(unfold Yo;rewrite G2,G1;exact Hp)Al Low Room Limit Last)as(mid&buf& (Ptr&Abuf&Bounds&Row&_) &Map&_&Bind&Tail).
exists buf;split;[exact(YcT5 mid t buf ret Map Ptr(proj2 Bounds)Tail)|].
destruct(Ybnj mid t base buf ret Map Bind Ptr Abuf ltac:(lia)ltac:(lia) (proj2 Bounds)Tail)as(stop&H&A&End&Rows&Frame).
apply(YcRw mid t base hp buf[YaF]80(fun _=>True)Row Room(proj1(evaluate_invariants _ _ _ _ Tail))).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a Bound _;apply(Frame a Bound);intros r[].
Qed.
End QaNf.
Module QaNg.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ Qab QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH QeB QaNf Qbv Qdl.
Theorem YcT7 {F}(s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists base lo buf,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord buf) /\
w2n base+80<=w2n lo/\records_in_order t base lo buf[YaF].
Proof.
intros M Arenas Run;set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(YfJ _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(Yv9 _ YcQy(before_mark YH0 root)ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaK in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaD(Yls(strlit "bs")80)YBc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yab base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yo mid h)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YQ _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yar _ _ block_state_unchanged_by_tables(YBc,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(YcO _ _ _ _ _ _ Init)as(y&Store&Tail).
destruct(Ybl _ _ _ _ Store)as(_&Gy).
destruct(Ybne(strlit "bs")80 block_rows Ybnh y last base h ret(or_intror eq_refl)block_rows_checked(YQ _ _ _ _ Store Mm)ltac:(rewrite Gy;exact B)ltac:(unfold Yo;rewrite Gy;exact H)Al ltac:(lia)Room High Tail)as(q&lo& (PtrLo&AlLo&Bounds&_) &Mq&_&Gq&Extra).
destruct(YcT6 q last base lo ret Mq Gq PtrLo AlLo ltac:(lia)ltac:(lia) (proj2 Bounds)Extra)as(buf&Kbuf&Table).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd Keep)as G2;change(globals t=globals last)in G2.
pose proof(YQ _ _ _ _ Run M)as Mt;pose proof(YQ _ _ _ _ Whole Mu)as Ml.
assert(Dom:memaddrs t=memaddrs last)by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,lo,buf;split;[rewrite G2;exact Binding|split;[rewrite G2;exact Kbuf|split;[lia|]]].
apply(YcRw last t base lo buf _ 80(fun _=>True)Table ltac:(lia)Dom).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End QaNg.
Module QaNh.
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
Import QT QU Qak QgQ Qeo Qbc QgZ Qos QaG QaL QY.
Open Scope N_scope.
Import Qg1 Qad Qaw QaC QN Qa5 Qef.
Local Opaque evaluate Yh.
Import Qae.
Import alignment.
Import Qi6 QdI QaAm Qx0 Qdk QaCn Ql6.
Theorem YcT8 {F} (s t:state 64 F)tab nodes cap ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "ncap") (n2w cap) ->Yo s nodes ->w2n tab+88<=w2n nodes ->w2n nodes<=w2n Yz -> (cap+1)*32<dimword 64 ->evaluate(YaZM,s)=(Some(panSem.Return ret),t) ->Yo t(Yab(Yab nodes(n2w((cap+1)*32))) (n2w((cap+1)*8))).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YbcX _ _ _ _ _ _ _ _ C Hp Fit(YaZL _ _ 32 Cap)E)as(u&final&order&OrderExact&Lu&Mu&Cu&Ou&Room&Limit&Run&Out&Gout).
assert(Tu:Ya u(strlit "t")tab/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu&Nu&Capu).
destruct(YcO _ _ _ _ _ _ Run)as(v&Put&Tail).
destruct(YbK _ _ _(Var Local(strlit "nodes"))_ _(Ybe u _ _(n2w 40)Tu)Nu Put)as(_&Node&Other).
destruct(Ybl _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yo v order)by(unfold Yo;rewrite Gv;exact Ou).
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YbcX _ _ _ _ _ _ _ _ Cv Ov Limit(YaZL v cap 8 Kv)Tail)as(w&z&stop&StopExact&Lw&Mw&Cw&Hstop&OrdRoom&End&Init&Mfinal&Gfinal).
assert(W:Ya w(strlit "t")tab/\ Ya w(strlit "order")order/\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw&Ow&Kw).
destruct(YaAT w w z _ _ _ YaZN ret eq_refl(YaZP _ _ _ _ Tw Ow Kw)Init)as(-> &_&Writes).
assert(G:globals z=globals w)by(exact(globals_check_sound _ YAP YaZN eq_refl w z _ Cw Init)).
unfold Yo;rewrite<-Gout,<-Gfinal,G;rewrite<-OrderExact,<-StopExact;exact Hstop.
Qed.
End QaNh.
Module QaNi.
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
Import QT QU Qak QgQ Qeo Qbc QgZ Qos QaG QaL QY.
Open Scope N_scope.
Import Qg1 Qad Qaw QaC QN Qa5 Qef.
Local Opaque evaluate Yh.
Import Qae Qgy QaY QaAn QaAm QaCn Qv2 QaNh Ql6.
Import alignment.
Definition YcT9 nodes cap:=Yab(Yab nodes(n2w((cap+1)*32))) (n2w((cap+1)*8)).
Definition YcTA tab len raw:=YcT9(initial_node_array tab len raw) (N.max 2(w2n raw)).
Theorem YcTB {F} (s t:state 64 F)tab keys len stride raw cap ret:aligned 3 keys ->code s=Yh ->Yo s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yz ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->evaluate(YaZY,s)=(Some(panSem.Return ret),t) ->Yo t(YcT9(Yab keys(n2w(cap+1)*stride)%w)cap).
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YaZV(YaZZ len stride raw)).
{ unfold YaZV,YaZZ;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZU s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZW=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZW eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(YbcX _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)as(v&last&nodes&Exact&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End&GE).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(YcO _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbK _ _ _(Var Local(strlit "keys"))_ _(Ybe v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybl _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)as Cz.
pose proof(YcT8 z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as Result.
unfold Yo;rewrite<-GE,<-Exact;exact Result.
Qed.
Theorem YcTC {F} (s t:state 64 F)tab len raw ret:code s=Yh ->Yo s tab ->w2n tab<=w2n Yz ->Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->Yo t(YcTA tab len raw).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbcX _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)as(entry&final&keys&Exact&L&M&Cu&Hu&Room&Limit&Tail&End&GE).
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
assert(Result:Yo z(YcT9(Yab keys(n2w(N.max 2(w2n raw)+1)*table_stride len)%w) (N.max 2(w2n raw)))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(YcTB _ _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YcTB before _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold Yo,YcTA,initial_node_array;rewrite<-GE,<-Exact;exact Result.
Qed.
End QaNi.
Module QaNj.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QfS Qak QaB QaQ Qd4 QbQ QaNi Quo QcK QDH.
Definition row_end(hp:word 64)(r:record_table):=YcTA hp(n2w(record_key_size r)) (n2w(2*record_half r)).
Definition YbAE(rows:list record_table)(hp:word 64):=List.fold_left row_end rows hp.
Lemma YcTD {F}(s t:state 64 F)hp size half:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->(N.max 2(w2n(n2w(2*half):word 64))+1)*32<dimword 64 ->evaluate(YbnM size half,s)=(None,t) ->Yo t(YcTA hp(n2w size) (n2w(2*half))).
Proof.
intros M Hp Lim Small Run;destruct(Yc5 s t(Some(strlit "t"))_ _ Run)as(p&ls&sh&ret&fin& (vs&A&Lookup&Tick) &E&Frame&Loc).
cbn[YGU extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
change(Yo(Yl t)(YcTA hp(n2w size)(n2w(2*half))));rewrite Frame;lazymatch type of E with evaluate(_,?en)=_=>exact(YcTC en fin hp(n2w size)(n2w(2*half))ret(proj1 M)Hp Lim eq_refl eq_refl Small E)end.
Qed.
Theorem YcTE {F}name rows tail(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
(forall r,List.In r rows ->(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64) ->evaluate(fold_right(YbnT name)tail rows,s)=(Some(panSem.Return ret),t) ->exists mid,mapped mid/\Yo mid(YbAE rows hp) /\w2n(YbAE rows hp)<=w2n Yz/\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction rows as[|r more IH];intros s hp M Hp Lim Small E;[exists s;auto|].
change(evaluate(YbnT name r(fold_right(YbnT name)tail more),s)=(Some(panSem.Return ret),t))in E.
unfold YbnT in E;destruct(YaD(YbnM _ _)_ s t ret eq_refl E)as(u&A&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(v&Put&Next).
pose proof(YcTD s u hp _ _ M Hp Lim(Small r(or_introl eq_refl))A)as End.
pose proof(YQ _ _ _ _ A M)as Mu;destruct(Ybl _ _ _ _ Put)as(_&G).
assert(Hi:w2n(row_end hp r)<=w2n Yz).
{ destruct(Y2v s u(YbnM _ _)None(w2n hp)eq_refl M ltac:(exists hp;split;[exact Hp|lia])A(or_introl eq_refl))as(q&Q&_&Bound).
change(Yo u(row_end hp r))in End;unfold Yo in Q,End;rewrite End in Q;injection Q as<-;exact Bound. }
apply(IH v(row_end hp r) (YQ _ _ _ _ Put Mu)ltac:(unfold Yo;rewrite G;exact End)Hi(fun a H=>Small a(or_intror H))Next).
Qed.
End QaNj.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ Qab QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH QeB QaNf Qbv Qdl QaNj.
Definition YE(base:word 64):=YbAE[YaF] (YbAE block_rows(Yab base(n2w 80))).
Lemma YcTF r:List.In r(block_rows++[YaF]) ->
(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64.
Proof. cbn[block_rows List.app List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
Theorem YcTG {F}(s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists base,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord(YE base)).
Proof.
intros M Arenas Run;set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(YfJ _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(Yv9 _ YcQy(before_mark YH0 root)ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaK in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaD(Yls(strlit "bs")80)YBc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yab base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yo mid h)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YQ _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yar _ _ block_state_unchanged_by_tables(YBc,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(YcO _ _ _ _ _ _ Init)as(y&Store&Tail).
destruct(Ybl _ _ _ _ Store)as(_&Gy).
destruct(YcTE(strlit "bs")block_rows Ybnh y last h ret(YQ _ _ _ _ Store Mm)ltac:(unfold Yo;rewrite Gy;exact H)High(fun r In=>YcTF r(List.in_or_app _ _ _(or_introl In)))Tail)as(q&Mq&Hq&Hiq&Extra).
destruct(YcO _ _ _ _ _ _ Extra)as(v&Z1&Rest);destruct(YcO _ _ _ _ _ _ Rest)as(w&Z2&One).
destruct(Ybl _ _ _ _ Z1)as(_&G1);destruct(Ybl _ _ _ _ Z2)as(_&G2).
destruct(YcTE(strlit "bs") [YaF]journal_tail w last(YbAE block_rows h)ret(YQ _ _ _ _ Z2(YQ _ _ _ _ Z1 Mq))ltac:(unfold Yo;rewrite G2,G1;exact Hq)Hiq(fun r In=>YcTF r(List.in_or_app _ _ _(or_intror In)))One)as(end_&Me&He&Hie&J).
pose proof(YcT5 end_ last _ ret Me He Hie J)as Buf.
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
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
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QaNg Qaz.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=YzE s hp tab 20 24 Yz8/\w2n tab+88<=w2n(YE bs) /\
YzE s(YE bs)tab 20 24 Yz8.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E&Bound&Tight)Grow Dom Cells;split;[exact(YNJ _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(YNJ _ _ _ _ _ _ _ _ Tight(N.le_refl _)Dom Cells)]].
Qed.
Definition YcA {F}(s:state 64 F)(hp:word 64):=exists bs tab,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\
w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\bounded_empty_read s hp bs tab.
Lemma Yqk {F}(s t:state 64 F)(hp next:word 64):YcA s hp ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YcA t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow G Dom Mem.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Theorem YcTH input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->exists hp,Yo st hp/\w2n hp<=w2n Yz/\YcA st hp.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcRz _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run)as(owner&hp&G&OwnerLow&H&_&Limit&Rows).
destruct(YcT4 start _ _ _ M(Yae _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
pose proof(YbL0 input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(YcT7 _ _ _ Mi Ar Run)as(bs&lo&buf&B2&Key&Old&block&frontier&Below& (Slot&Room&Table) &Bound&_).
rewrite G in B2;injection B2 as<-.
destruct(YcTG _ _ _ Mi Ar Run)as(bs&B2&Address);rewrite G in B2;injection B2 as<-.
rewrite Key in Address;injection Address as Eq.
destruct(YcPw start _ _ _ M(Yae _ _ _ D)E Run)as(w&K&stop&Ptr&Floor&Fits);change(FLOOKUP(globals last)sk_key=Some(ValWord w))in K;rewrite Key in K;injection K as<-.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp;split;[exact H|split;[lia|]];exists owner,block;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]].
split;[apply(YNJ _ _ _ hp _ _ _ _ Table ltac:(lia)eq_refl);reflexivity|].
rewrite<-Eq;split;[lia|apply(YNJ _ _ _ buf _ _ _ _ Table Bound eq_refl);reflexivity].
Qed.
Import QfB QaT Qbi QeL QbC.
End QcE.
Module QHX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE.
Definition YEU {F}(s:state 64 F)(hp bs tab:word 64):=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\
w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\
(YzE s hp tab 20 24 Yz8 \/YHB s hp tab 20 24).
End QHX.
Module Q79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK QcE Qem Qan QHX.
Theorem YcTI {F}(s t:state 64 F)hp bs tab ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 72 tab ->w2n YG<=w2n bs ->w2n bs+80<=w2n tab ->w2n tab+88<=w2n hp ->YzE s hp tab 20 24 Yz8 ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YEU t hp bs tab.
Proof.
intros M B Slot Low Gap Fit Initial Run.
destruct(YcPf s t bs tab hp 20 24 ret M B Slot Initial Run)as(G&Live&_).
split;[exact G|split;[rewrite G;exact B|split]].
- destruct(YoV s t bs tab ret(proj1 M)B Slot Run)as(en&fin&v&key&Entry&Exit&_&T&K&V&Body).
change(YzE(Yl s)hp tab 20 24 Yz8)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell.
change(memory(Yl t)(bs+n2w 72)%w=memory(Yl s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
refine(YbcM en fin tab(n2w 1)20 24 ks ns ord(n2w 0)(2*half)_ v Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Body _ _).
left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Low(conj Gap(conj Fit(or_intror Live)))).
Qed.
End Q79.
Module Q8U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme.
Theorem YcTJ {F}(s t:state 64 F)bs tab hp key ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yan s bs 72 tab ->88<=w2n bs ->w2n bs+80<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->YHB s hp tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->
(forall ks ns ord cap pos next,YvL s tab ks ns ord 20 24 cap pos next ->YoU tab hp ks ns ord cap 24 key 20) ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yan t bs 72 tab/\YHB t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Q Run.
destruct(YoV s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&v&actual&Entry&Exit&Addr&T&K&V&Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YHB(Yl s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,YvL en tab ks ns ord 20 24 cap pos next ->YoU tab hp ks ns ord cap 24 key 20).
{ intros ks ns ord cap pos next R;apply(Q ks ns ord cap pos next);change(YvL(Yl s)tab ks ns ord 20 24 cap pos next);rewrite<-Entry;exact R. }
destruct(Yble en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold YkF;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yar(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (Yi guestFn_record_pre_state_read,s) (proj1 M) (proj2(YcR4 _(or_intror eq_refl)))_ _ Run);exact Bs.
- split;[|change(YHB(Yl t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell;change(memory(Yl t)(bs+n2w 72)%w=memory(Yl s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblg en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v bs 80 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold YkF;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YnJ,YV;repeat split;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q8U.
Module Q8t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV.
Definition YcTK {F}(s:state 64 F)hp tab key:=forall ks ns ord cap pos next,YvL s tab ks ns ord 20 24 cap pos next ->YoU tab hp ks ns ord cap 24 key 20.
Lemma YcTL {F}(s:state 64 F)hp tab key:w2n key+27<=w2n tab ->w2n tab<=w2n hp ->YcTK s hp tab key.
Proof.
intros Older Fit ks ns ord cap pos next Ready;pose proof Ready as((Layout&_) &_);pose proof Layout as(_&Gap&_).
split;[apply Ybkz;lia|split;[lia|apply(Ybl1 s tab ks ns ord pos 20 24 cap key Layout);[apply Ybkz;lia|lia]]].
Qed.
Theorem YcTM {F}(s t:state 64 F)hp bs tab key ret:mapped s ->YEU s hp bs tab ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->YcTK s hp tab key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\YEU t stop bs tab.
Proof.
intros M(B&S&Low&Gap&Fit& [Empty|Live])Hp A Hi K Q Run.
- destruct(YcTI s t hp bs tab ret M B S Low Gap Fit Empty Run)as(G&L).
exists hp;split;[unfold Yo;rewrite G;exact Hp|split;[exact A|split;[lia|exact L]]].
- assert(88<=w2n YG/\ sourceBase<=w2n YG)by(vm_compute;split;discriminate).
destruct(YcTJ s t bs tab hp key ret M B S ltac:(lia)Gap ltac:(lia)Fit Live Hp A Hi K Q Run)as(stop&P&Al&Lim&Bt&St&Lt).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|unfold YEU;split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[lia|right;exact Lt]]]]]]]].
Qed.
End Q8t.
Module Qk2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qiv Qlh QkR Qc2 QdQ Qaf Qau QHX QcE Qbb QdI Qan.
Definition Yyb {F}(s:state 64 F)(hp bs tab:word 64)(owns:word 64->N->Prop):=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72 tab/\
w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\
(forall base bytes,owns base bytes ->YV base bytes bs 80) /\
(YzE s hp tab 20 24 owns \/YG8 s hp tab 20 24(YvO owns tab 24)).
Lemma YcTN {F}(s t:state 64 F)base bytes seg len a:YdH s t(w2n base)bytes ->YV base bytes seg len ->YB seg len a ->memory t a=memory s a.
Proof. intros Keep[A|B] [Low High];apply Keep;lia. Qed.
Theorem YcTO {F}(s t:state 64 F)hp bs tab owns base bytes:Yyb s hp bs tab owns ->owns base bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n base)bytes ->Yyb t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Outside&Shape)Member G Dom End Keep.
assert(Cell:forall ptr off len,YV base bytes ptr len ->off+8<=len ->w2n ptr+len<=w2n hp ->Yj t ptr off=Yj s ptr off).
{ intros ptr off len Away Bound Room;unfold Yj;apply(YcTN _ _ _ _ _ _ _ Keep Away).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|rewrite(Cell bs 72 80(Outside _ _ Member)ltac:(lia)ltac:(lia));exact Slot]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Sep&Ready&Count&Twice&Min&Ak&An&Ao&Hi)].
- left;pose proof Empty as(ks&ns&ord&half&_&_&_&_&_&_&_&_&Sep).
apply(YNJ s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;apply(Cell tab off 88(proj1(Sep _ _ Member)));lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Yblo s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YkF;lia)Dom End).
destruct(Sep _ _ Member)as(A&Bk&C&O);intros seg len a Segment In.
apply(YcTN _ _ _ _ seg len _ Keep);[destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption|exact In].
Qed.
Theorem YcTP {F}(s t:state 64 F)hp bs tab owns buf ret:Yyb s hp bs tab owns ->owns buf 64 ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->evaluate(Yi guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->Yyb t hp bs tab owns.
Proof.
intros Layout Member M G Room Run;destruct(Yjw s t buf ret(proj1 M)G ltac:(lia)Run)as(Gl&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&End&_).
apply(YcTO s t hp bs tab owns buf 64 Layout Member);[rewrite Gl;reflexivity|exact D|exact End|].
intros a[A|B];apply Keep;lia.
Qed.
Lemma YcTQ {F}(s:state 64 F)limit hp(owns:word 64->N->Prop):YcA s limit ->w2n limit<=w2n hp ->
(forall b n,owns b n ->w2n limit<=w2n b) ->exists bs tab,Yyb s hp bs tab owns.
Proof.
intros(bs&tab&Bs&Slot&Low&Gap&Fit& (ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_) &_)Grow Above.
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split]]]]].
- intros b n Member;right;specialize(Above _ _ Member);lia.
- left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros b n Member;specialize(Above _ _ Member);pose proof Lay as((_&Nend&_) &_&Kend&_).
unfold YnJ;repeat split;right;lia.
Qed.
End Qk2.
Module Q4Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Qk2.
Lemma YcTR {F}(s:state 64 F)hp bs tab owns:Yyb s hp bs tab owns ->YEU s hp bs tab.
Proof.
intros(B&S&Lo&Gap&Fit&_&Shape);split;[exact B|split;[exact S|split;[exact Lo|split;[exact Gap|split;[exact Fit|]]]]].
destruct Shape as[(ks&ns&ord&h&Lay&Head&Zero&Min&Ak&An&Ao&End&_)|(ks&ns&ord&h&pos&next&_&Live)].
- left;exists ks,ns,ord,h;split;[exact Lay|split;[exact Head|split;[exact Zero|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n H;contradiction.
- right;exists ks,ns,ord,h,pos,next;exact Live.
Qed.
Theorem YcTS {F}(s t:state 64 F)hp bs tab key ret owns:mapped s ->Yyb s hp bs tab owns ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ya s(strlit "addr")key ->YcTK s hp tab key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\Yyb t stop bs tab owns.
Proof.
intros M L Hp Ah Hi Bounds Key Query Run.
destruct(YcTM s t hp bs tab key ret M(YcTR _ _ _ _ _ L)Hp Ah Hi Key Query Run)as(stop&Ptr&Al&Span&Bt&St&Low&Gap&Fit&_).
destruct L as(B&Slot&_&_&_&Outside&Table).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Span|split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[exact Outside|right]]]]]]]]].
destruct(YoV s t bs tab ret(proj1 M)B Slot Run)as(en&fin&v&actual&Entry&Exit&Addr&T&K&V&Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
assert(Hf:Yo fin stop)by(change(Yo(Yl t)stop)in Ptr;rewrite Exit in Ptr;exact Ptr).
change(YG8(Yl t)stop tab 20 24(YvO owns tab 24));rewrite Exit.
destruct Table as[Empty|Live].
- change(YzE(Yl s)hp tab 20 24 owns)in Empty;rewrite<-Entry in Empty.
destruct(Yblp en fin tab hp 20 24 owns key(n2w 1)v Empty Bounds He Hi Me T K V Body)as(P&R&_).
unfold Yo in P,Hf;rewrite Hf in P;injection P as<-;exact R.
- change(YG8(Yl s)hp tab 20 24(YvO owns tab 24))in Live;rewrite<-Entry in Live.
assert(Base:sourceBase<=w2n tab)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Ybld en fin tab hp key(Word(n2w 1))v 20 24 3 _ Live
ltac:(intros ks ns ord cap ns' ord' Sep Nodes Order b len H;destruct(Sep b len H)as(Header&_);destruct(Bounds b len H)as(_&_&End);split;[exact Header|split;[left;lia|split;left;lia]])He Ah Hi Base ltac:(unfold YkF;lia)eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(Query ks ns ord cap pos next);change(YvL(Yl s)tab ks ns ord 20 24 cap pos next);rewrite<-Entry;exact Ready)Me T K V Body)as(q&P&_&_&R).
unfold Yo in P,Hf;rewrite Hf in P;injection P as<-;exact R.
Qed.
End Q4Z.
Module QaNk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Q8t Qeb.
Definition YcTT(lo hi:word 64) (keys nodes order:word 64)(cap:N):=w2n order+(cap+1)*8<=w2n lo \/w2n hi<=w2n keys.
Theorem YcTU {F}(s t:state 64 F)owner tab frontier hp key ct ce:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 8 tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n frontier ->w2n frontier<=w2n ct ->w2n ct+88<=w2n ce ->w2n ce<=w2n hp ->YHB s frontier tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")key ->w2n key+27<=w2n tab ->evaluate(YdZ 8 "addr",s)=(None,t) ->exists stop,Yo t stop/\YG8 t stop tab 20 24(YcTT ct ce).
Proof.
intros M Ts Slot Base Fit Older Ct Limit Live Hp Ah Hi K Old Run.
destruct(Ylk s t _ _ owner tab key(proj1 M)Ts Slot K Run)as(en&fin&v&T&Key&Value&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YHB(Yl s)frontier tab 20 24)in Live;rewrite<-Entry in Live.
assert(Owned:YG8 en hp tab 20 24(YcTT ct ce)).
{ destruct Live as(ks&ns&ord&half&pos&next&R&N&Twice&Min&Ak&An&Ao&End).
exists ks,ns,ord,half,pos,next;split;[left;lia|split;[exact R|split;[exact N|split;[exact Twice|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]]]. }
destruct(Ybld en fin tab hp key(Word(n2w 1))v 20 24 3(YcTT ct ce)Owned
ltac:(intros;right;lia)He Ah Hi Base ltac:(unfold YkF;lia)eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(YcTL en hp tab key Old ltac:(lia)ks ns ord cap pos next Ready))Me T Key Value Body)as(stop&H&Al&Bounds&Out).
exists stop;split;[change(Yo(Yl t)stop)|change(YG8(Yl t)stop tab 20 24(YcTT ct ce))];rewrite Exit;assumption.
Qed.
End QaNk.
Module Q8V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qiv Qlh QkR Qc2 QdQ Qaf Qau QHX QcE QaNk.
Lemma YcTV {F}(s t:state 64 F)tab hp P:YG8 s hp tab 20 24 P ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YG8 t hp tab 20 24 P.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)Dom Byte Keep.
exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Yblo s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Range)Ak eq_refl ltac:(unfold YkF;lia)Dom Byte).
intros seg bytes a Member(Start&Last);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)hp Lay End seg bytes Member)as Z.
pose proof Lay as((NF&NE&_) &KF&KE&_);apply Keep;destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Q8V.
Module QaNl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Qk2 Q4Z Q8V.
Definition YcTW(low high b:word 64)(bytes:N):=88<=w2n b/\24<=bytes/\w2n low<=w2n b/\w2n b+bytes<=w2n high.
Lemma YcTX {F}(s t:state 64 F)hp bs tab owns:Yyb s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yyb t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YNJ s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcTV s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End QaNl.
Module Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Qk2 Q4Z Q8V QaNl Qiv Qlh.
Import alignment.
Import QcC QdO QcQ QaQ Qfp Qdi QaH.
Record table_arrays:={array_keys:word 64;array_nodes:word 64;array_order:word 64;array_half:N}.
Definition YcX a:=2*array_half a.
Definition YJ8 tab stride a:=YtA tab(array_keys a)(array_nodes a)(array_order a)(YcX a)stride.
Definition YYS {F}(s:state 64 F)(hp tab:word 64)size stride a:=let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcX a in
1<=array_half a/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n hp/\
((YdI s tab ks ns ord(n2w 0)size stride cap/\Ydh s tab(n2w 0)(n2w 1)cap stride/\Yd7 s tab) \/exists pos next,YvL s tab ks ns ord size stride cap pos next/\0<w2n next<=cap/\w2n next=2*w2n pos).
Lemma Yhi {F}(s:state 64 F)hp tab size stride a:YYS s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->forall b n,YJ8 tab stride a b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Low Str.
assert(L:exists pos,YdI s tab(array_keys a)(array_nodes a)(array_order a)pos size stride(YcX a)).
{ destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcX in*;repeat split;nia.
Qed.
Lemma YfL {F}(s t:state 64 F)hp stop tab size stride lanes a:YYS s hp tab size stride a ->w2n hp<=w2n stop ->YkF size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,YJ8 tab stride a b n ->YB b n cell ->memory t cell=memory s cell) ->YYS t stop tab size stride a.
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
+pose proof(proj1 Layout)as R;unfold YdI;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+split;[intros i v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head i v Cases)]|unfold Yd7;rewrite Cell by lia;exact Empty].
- right;exists p,q;split;[exact(Yblo s t tab _ _ _ size stride lanes _ p q Ready(proj2 Range)Ak Lanes Width Dom Byte Same)|auto].
Qed.
End Qa3.
Module Qs1.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC QPu QaCN Qs6 Qx4 QgZ.
Definition YrQ(slots:list(word 64)):=hd(n2w 0)slots.
Fixpoint pool_links {F}(s:state 64 F)nodes(slots:list(word 64)):Prop:=match slots with[]=>True|i::rest=>Yft s nodes i 0(YrQ rest) /\pool_links s nodes rest end.
Definition Yvf {F}(s:state 64 F)tab nodes(frontier:word 64) (live:word 64->Prop)slots:=Yan s tab 72(YrQ slots) /\NoDup slots/\
Forall(fun i:word 64=>0<w2n i<w2n frontier/\~live i)slots/\pool_links s nodes slots.
Definition YtN(count frontier:word 64)(slots:list(word 64)):=w2n frontier=(if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots).
Lemma YcTY {F}(s t:state 64 F)nodes slots:pool_links s nodes slots ->(forall i,List.In i slots ->memory t(YbQ nodes i(n2w 0))=memory s(YbQ nodes i(n2w 0))) ->pool_links t nodes slots.
Proof.
induction slots as[|i rest IH];intros L Frame;[exact I|].
destruct L as(Head&Tail);split;[unfold Yft in*;rewrite Frame by(now left);exact Head|].
apply IH;[exact Tail|intros j J;apply Frame;now right].
Qed.
Theorem YcTZ {F}(s t:state 64 F)tab nodes frontier live i rest cap ret:Yvf s tab nodes frontier live(i::rest) ->Yvj tab nodes cap ->w2n frontier<=cap+1 ->Yan s tab 40 nodes ->memaddrs s(YbQ nodes i(n2w 0)) ->code s=Yh ->Ya s(strlit "t")tab ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\globals t=globals s/\ ~List.In i rest/\ ~live i/\
Yvf t tab nodes frontier live rest/\forall a,a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros([D H] &Dist&All&Link&Tail)Sep N Ns Access Code T Run.
inversion Dist as[|? ? Fresh Unique];subst.
inversion All as[|? ? [Inside Dead]Other];subst.
assert(NZ:i<>n2w 0)by(intro E;subst i;change(0<0<w2n frontier)in Inside;lia).
destruct(YbVy s t tab i ret T D H NZ Run)as(-> &Frame).
destruct(YbbT s t tab nodes i(YrQ rest)_ Code Ns(conj Link Access)T D H NZ Run)as(G&Top).
split;[reflexivity|split;[exact G|split;[exact Fresh|split;[exact Dead|split;[|exact Frame]]]]].
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|exact Top]|].
split;[exact Unique|split;[exact Other|]];apply(YcTY s t nodes rest Tail).
intros j J;rewrite Forall_forall in Other;specialize(Other j J);apply Frame;intro E.
apply(Yzd tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E.
Qed.
End Qs1.
Module QSH.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC QPu QaCN Qs6 Qx4 QgZ Qs1 QSp.
Lemma YcTa(m:word 64->word_lab 64)addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Fixpoint check_pool_nodes(m:word 64->word_lab 64)(nodes frontier:word 64)(live:word 64->bool)(slots:list(word 64)):bool:=match slots with[]=>true|i::rest=>
(0<?w2n i) && (w2n i<?w2n frontier) &&negb(live i) &&negb(existsb(fun j=>bool_decide(i=j))rest) &&bool_decide(theWord(m(YbQ nodes i(n2w 0)))=YrQ rest) &&check_pool_nodes m nodes frontier live rest end.
Lemma YcTb(i:word 64)rest:negb(existsb(fun j=>bool_decide(i=j))rest)=true<->~List.In i rest.
Proof.
rewrite Bool.negb_true_iff;split.
- intros No In;assert(Yes:existsb(fun j=>bool_decide(i=j))rest=true)by(apply existsb_exists;exists i;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
- intros Not;destruct(existsb _ rest)eqn:E;[|reflexivity];apply existsb_exists in E as(j&J&Eq).
apply bool_decide_spec in Eq;subst j;contradiction.
Qed.
Theorem YcTc {F}(s:state 64 F)nodes frontier live slots:check_pool_nodes(memory s)nodes frontier live slots=true<->NoDup slots/\Forall(fun i:word 64=>0<w2n i<w2n frontier/\~(live i=true))slots/\pool_links s nodes slots.
Proof.
induction slots as[|i rest IH];cbn[check_pool_nodes pool_links].
- split;[intros;split;[constructor|split;constructor]|reflexivity].
- rewrite !Bool.andb_true_iff,YcTb,!N.ltb_lt,Bool.negb_true_iff,IH.
split.
+intros(Ch&Uni&Safe&Links);destruct Ch as[[[[L U]Dead]Fresh]Link].
apply bool_decide_spec in Link;split;[now constructor|split;[constructor;[split;[lia|congruence]|exact Safe]|]].
split;[unfold Yft;rewrite<-(Link);apply YcTa|exact Links].
+intros(Uni&Safe&Lk&More);inversion Uni as[|? ? Fresh Unique];subst;inversion Safe as[|? ? [[L U]Dead]Valid];subst.
assert(B:live i=false)by(destruct(live i);auto;contradiction).
assert(Link:bool_decide(theWord(memory s(YbQ nodes i(n2w 0)))=YrQ rest)=true)by(apply bool_decide_spec;unfold Yft in Lk;rewrite Lk;reflexivity).
tauto.
Qed.
Definition YcTd(m:word 64->word_lab 64)(tab nodes count frontier:word 64)live slots:=bool_decide(theWord(m(tab+n2w 72)%w)=YrQ slots) &&
(w2n frontier=? (if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots)) &&check_pool_nodes m nodes frontier live slots.
Theorem YcTe {F}(s:state 64 F)tab nodes count frontier live slots:memaddrs s(tab+n2w 72)%w ->
(YcTd(memory s)tab nodes count frontier live slots=true<->Yvf s tab nodes frontier(fun i=>live i=true)slots/\YtN count frontier slots).
Proof.
intro D;unfold YcTd;rewrite !Bool.andb_true_iff,N.eqb_eq,YcTc.
split.
- intros(Pair&Unique&Ok&Links);destruct Pair as[Head Bal];apply bool_decide_spec in Head.
split;[split;[split;[exact D|unfold Yj;rewrite<-Head;apply YcTa]|auto]|exact Bal].
- intros(([Domain H] &Unique&Ok&Links) &Bal);split;[split;[apply bool_decide_spec;unfold Yj in H;rewrite H;reflexivity|exact Bal]|auto].
Qed.
End QSH.
Module Qfh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Qk2 Q4Z Q8V QaNl Qiv Qlh.
Import alignment.
Import QcC QaQ Qfp QaH Qa3 QBM QKb Qs1 QSH QfU QdO QcQ Qlm Qdi.
Definition YYI {F}(s:state 64 F)(hp tab:word 64)size stride a:=let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcX a in
1<=array_half a/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n hp/\
exists pos next live slots,YdI s tab ks ns ord pos size stride cap/\Ydh s tab(YrQ slots)next cap stride/\
Yvf s tab ns next live slots/\YtN pos next slots/\0<w2n next<=cap/\
(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0/\Yd7 s tab/\forall i,~live i) \/(0<w2n pos/\exists root tag,YuT s tab ns ord root size pos cap live tag(fun i=>Qlm.slot_address ks i stride))).
Lemma YcTf {F}(s:state 64 F)tab ns next cap stride live:Ydh s tab(n2w 0)next cap stride ->Yvf s tab ns next live[].
Proof.
intros H;split;[exact(H 72 _(or_introl eq_refl))|split;[constructor|split;constructor]].
Qed.
Theorem YJz {F}(s:state 64 F)hp tab size stride a:YYS s hp tab size stride a ->YYI s hp tab size stride a.
Proof.
intros(Min&Ak&An&Ao&End&Shape);split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(Layout&Head&Empty)|(pos&next& ((Layout&Head) &root&live&tag&Idx&Bound) &Range&Twice)].
- exists(n2w 0),(n2w 1),(fun _:word 64=>False),([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YcTf;exact Head|split;[reflexivity|]]]].
split;[change(0<1<=2*array_half a);lia|split;[intros i Bad;contradiction|left;auto]].
- exists pos,next,live,([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YcTf;exact Head|]]].
assert(P:0<w2n pos)by lia;assert(Nz:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);split;[unfold YtN;rewrite Nz;change(w2n next=2*w2n pos+0);lia|].
split;[exact Range|split;[exact Bound|right;split;[exact P|exists root,tag;exact Idx]]].
Qed.
Lemma YcTg {F}(s:state 64 F)hp tab size stride a:YYS s hp tab size stride a ->Yj s tab 72=panSem.Word(n2w 0).
Proof.
intros(_&_&_&_&_& [(L&Head&_)|(p&q& ((_&Head) &_) &_)]);exact(proj2(Head 72 _(or_introl eq_refl))).
Qed.
Lemma YcTh {F}(s:state 64 F)hp tab ns size stride a next live leaf slots:leaf<>n2w 0 ->Yvf s tab ns next live(leaf::slots) ->~YYS s hp tab size stride a.
Proof.
intros Nz((D&H) &_)Fresh;pose proof(YcTg s hp tab size stride a Fresh)as Old;rewrite Old in H;injection H as Eq;apply Nz;exact(eq_sym Eq).
Qed.
End Qfh.
Module QTa.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef QaH Qb3 Qnt Qeo Qk0 QjQ Qmc Qnb Qlu QjY Qlm Qjl QY Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC QPu QaCN Qs6 Qx4 QgZ Qs1 QSp.
Theorem YcTi {F}(s t:state 64 F)tab nodes root bytes cap next slots:Yvf s tab nodes next(fun i=>i=root)slots ->YtN(n2w 1)next slots ->0<w2n root<w2n next ->w2n next<=cap+1 ->Yvj tab nodes cap ->code s=Yh ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yan s tab 24(n2w 1) ->Yq8 s nodes(bytes*n2w 8)%w(fun i=>i=root)(fun _=>(bytes*n2w 8)%w) ->Yft s nodes root 16(n2w 0) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yan t tab 24(n2w 0) /\Yan t tab 56(n2w 0) /\
Yvf t tab nodes next(fun _=>False)(root::slots) /\YtN(n2w 0)next(root::slots).
Proof.
intros(Free&Unique&All&Links)Bal Iroot Max Sep C T Len Nodes Root Count Tree Back Run.
destruct(YbWz s t tab nodes root bytes(YrQ slots)cap C T Sep ltac:(lia)Len Nodes Root Count Free Tree Back Run)as(Zero&Empty&Head&Link&Frame).
split;[exact Zero|split;[exact Empty|split]].
- split;[exact Head|].
rewrite Forall_forall in All;split.
+constructor;[intro H;exact(proj2(All root H)eq_refl)|exact Unique].
+split.
*constructor;[split;[exact Iroot|auto]|rewrite Forall_forall;intros j J;split;[exact(proj1(All j J))|auto]].
*split;[exact Link|apply(YcTY s t nodes slots Links)].
intros j J;destruct(All j J)as(R&Diff);apply Frame.
1:exact(fun E=>Yzd tab nodes cap j(n2w 0)24 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>Yzd tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>Yzd tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
intro E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
destruct Sep as(_&Safe&_);rewrite(Yri nodes j(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity)),(Yri nodes root(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity))in E;lia.
- unfold YtN in*;change(w2n next=2+N.of_nat(length slots))in Bal.
change(w2n next=1+N.of_nat(S(length slots)));lia.
Qed.
End QTa.
Module Qh3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Qk2 Q4Z Q8V QaNl Qiv Qlh.
Import alignment.
Import QcC QdO QcQ QaQ Qfp Qdi QaH Qa3.
Definition YcTj(owns:word 64->N->Prop)tab stride a:=YvO owns tab stride(array_keys a)(array_nodes a)(array_order a)(YcX a).
Lemma YcTk {F}(s:state 64 F)hp tab size stride owns:YG8 s hp tab size stride(YvO owns tab stride) ->exists a,YYS s hp tab size stride a/\YcTj owns tab stride a.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Range&Twice&Min&Ak&An&Ao&End).
exists(Build_table_arrays ks ns ord half);split;[|exact Sep];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;auto]]]]].
Qed.
Theorem YcTl {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:YYS s hp tab size stride a ->YcTj owns tab stride a ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycz key size cell ->exists b n,owns b n/\YB b n cell) ->w2n key+size<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n tab ->YkF size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YYS t stop tab size stride new/\YcTj owns tab stride new/\
forall b n cell,owns b n ->YB b n cell ->memory t cell=memory s cell.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay&Head&Empty)|(p&q&Ready&Range&Twice)].
- assert(E:YzE s hp tab size stride owns).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj Lay(conj Head(conj Empty(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))). }
destruct(Yblp s t tab hp size stride owns key value ret E Bounds H High M T K V Run)as(Ht&R&Frame).
destruct(YcTk _ _ _ _ _ _ R)as(new&Post&S).
exists hp,new;exact(conj Ht(conj A(conj(conj(N.le_refl _)High)(conj Post(conj S Frame))))).
- assert(L:YG8 s hp tab size stride(YvO owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
destruct(Yblk s t tab hp key value ret size stride lanes owns L Bounds Query Fit H A High Base Width Str M T K V Run)as((stop&P&Al&Span&R) &Frame).
destruct(YcTk _ _ _ _ _ _ R)as(new&Post&S);exists stop,new;exact(conj P(conj Al(conj Span(conj Post(conj S Frame))))).
Qed.
End Qh3.
Module Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Qk2 Q4Z Q8V QaNl Qiv Qlh.
Import alignment.
Import QcC QdO QcQ QaQ Qfp Qdi QaH Qa3 Qh3.
Record table_instance:={Yx:word 64;Yau:N;table_lanes:N;table_arrays_at:table_arrays}.
Definition table_stride r:=8*table_lanes r.
Definition YZ r:=YJ8(Yx r)(table_stride r)(table_arrays_at r).
Definition YaB {F}(s:state 64 F)hp r:=sourceBase<=w2n(Yx r) /\YkF(Yau r) /\8<=table_stride r/\
YYS s hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r).
Definition Yaw(F:word 64->N->Prop)r:=forall b n c k,F b n ->YZ r c k ->YV b n c k.
Lemma Yfk owns r:Yaw owns r<->YcTj owns(Yx r)(table_stride r)(table_arrays_at r).
Proof.
split.
- intros A b n Own;unfold YnJ;repeat split;apply(A b n _ _ Own);unfold YZ,YJ8,YtA;auto 6.
- intros A b n c k Own Seg;destruct(A b n Own)as(Head&Keys&Nodes&Ord);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
Lemma YBD r q:Yaw(YZ r)q ->Yaw(YZ q)r.
Proof. intros A b n c k B C;destruct(A c k b n C B);unfold YV;auto. Qed.
Definition YdQ {F}(s:state 64 F)hp(owns:word 64->N->Prop)rows:=
(forall r,List.In r rows ->YaB s hp r/\Yaw owns r) /\
forall r q,List.In r rows ->List.In q rows ->Yx r<>Yx q ->Yaw(YZ q)r.
Definition Ym0(owns:word 64->N->Prop)rows(b:word 64)(n:N):Prop:=owns b n \/exists r,List.In r rows/\YZ r b n.
Definition YdD r a:=Build_table_instance(Yx r)(Yau r)(table_lanes r)a.
Theorem YcTm {F}(s t:state 64 F)hp owns r rows key value ret:YdQ s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycz key(Yau r)cell ->exists b n,Ym0 owns rows b n/\YB b n cell) ->w2n key+Yau r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YdQ t stop owns(YdD r new::rows) /\
forall b n a,Ym0 owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros(Items&Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as((Base&Width&Wide&Rep) &Sep).
assert(Full:Yaw(Ym0 owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Ym0 owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(Yhi _ _ _ _ _ _ R B Str b n Seg). }
destruct(YcTl s t hp(Yx r)(Yau r)(table_stride r)(table_lanes r)(table_arrays_at r)(Ym0 owns rows)key value ret
Rep(proj1(Yfk _ _)Full)Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop&a&P&Al&Span&New&S&Frame).
set(fresh:=YdD r a).
assert(Apart:Yaw(Ym0 owns rows)fresh)by(apply(proj2(Yfk _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[|exact Frame]]]].
split.
- intros q[<-|In].
+split;[exact(conj Base(conj Width(conj Wide New)))|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(YfL s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YBD;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Qas.
Module QTI.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Theorem YcTn {F}(s t:state 64 F)hp tab a size stride root next slots:let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let cap:=YcX a in
1<=array_half a ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->YdI s tab keys nodes order(n2w 1)size stride cap ->Ydh s tab(YrQ slots)next cap stride ->Yvf s tab nodes next(fun i=>i=root)slots ->YtN(n2w 1)next slots ->0<w2n root<w2n next ->w2n next<=cap ->Yan s tab 56 root ->Yq8 s nodes(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) ->Yft s nodes root 16(n2w 0) ->code s=Yh ->Ya s(strlit "t")tab ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YYI t hp tab size stride a/\
YcTd(memory t)tab nodes(n2w 0)next(fun _=>false)(root::slots)=true/\
~YYS t hp tab size stride a.
Proof.
intros keys nodes order cap Min Ak An Ao End(R&KL&KR&_&Width&Len&Str&Keys&Ns&Count&Ord)H Pool Bal Range Limit Root Tree Back Code T Run.
assert(Sep:Yvj tab nodes cap)by(destruct R as(Lo&NR&OR);pose proof(w2n_lt order);unfold Yvj;split;[lia|split;[lia|auto]]).
destruct(YcTi s t tab nodes root(n2w size)cap next slots Pool Bal Range ltac:(lia)Sep Code T Len Ns Root Count Tree Back Run)as(Zero&Empty&New&Balanced).
destruct(YbWz s t tab nodes root(n2w size)(YrQ slots)cap Code T Sep ltac:(lia)Len Ns Root Count(proj1 Pool)Tree Back Run)as(_&_&Free&_&Frame).
assert(Keep:forall off w,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Low D24 D56 D72[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Valid|unfold Yj;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply Yds in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity].
exact(Yzd tab nodes cap root(n2w 0)off Sep ltac:(lia)ltac:(reflexivity)Low). }
split.
- split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),next,(fun _:word 64=>False),(root::slots);split.
+change(YdI t tab keys nodes order(n2w 0)size stride cap).
unfold YdI;repeat first[assumption|solve[change(0<=cap);lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
+split.
*intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];first[exact Free|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply H;auto 8]].
*split;[exact New|split;[exact Balanced|split;[change(0<w2n next<=cap);lia|split;[intros i Bad;contradiction|left;split;[reflexivity|split;[exact(proj2 Empty)|tauto]]]]]].
- split.
+apply(proj2(YcTe t tab nodes(n2w 0)next(fun _=>false)(root::slots)(proj1 Free))).
split;[|exact Balanced];destruct New as(Head&Unique&All&Links);split;[exact Head|split;[exact Unique|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros i[Bounds _];split;[exact Bounds|discriminate].
+eapply YcTh;[|exact New];intro Eq;rewrite Eq in Range;change(w2n(n2w 0:word 64))with 0 in Range;lia.
Qed.
End QTI.
Module QaV.
Import Base.
Import panSem.
Import QJ QfZ.
Open Scope N_scope.
Lemma YaO {F} root(start:state 64 F)body entry:reached root start body entry ->clock(snd(evaluate(root,start)))<=clock(snd(evaluate(body,entry))).
Proof. induction 1;[reflexivity|eapply N.le_trans;[exact IHreached|apply YEn;assumption]]. Qed.
End QaV.
Module Qf8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QdS QaB QRm QbW Qc5 QaN Qam QcV Qa4 QT Qaa QJ QN QY Q6l QU.
Open Scope N_scope.
Local Opaque Yh.
Definition constructor_tail:=match find_binding(strlit "hdr")attempt_body with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qf8.
Module QeC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Definition YVp f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_general_purpose_requests";"process_checked_system_transaction";"process_unchecked_system_transaction"]).
Example header_excludes_system:forallb(YaG YHT YVp)(functions guestAst)=true/\excludes_site YHT YVp Yf6=true.
Proof. vm_compute;split;reflexivity. Qed.
End QeC.
Module Qge.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo Qae Qad QaS QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 Qag QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QaO QY QaL QaHM Qa4.
Definition YOP:=Seq(Yb8x 104 88)(Seq(Yb8x 112 96)copy_tail).
Definition YcTo(p:prog 64):=forall F(s t:state 64 F)hdr ret,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre last,reached p s YOP pre/\evaluate(YOP,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hdr/\FLOOKUP(locals pre)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\forall a,w2n a<w2n hdr ->memory pre a=memory s a.
Lemma YcTp:YcTo YOP.
Proof. intros F s t h ret M H B E;exists s,t;split;[apply reached_root|];auto. Qed.
Lemma YcTq addr val off q:Yyo(strlit "h")addr=Some off ->off<248 ->YcTo q ->YcTo(Seq(Store addr val)q).
Proof.
intros Offset Small Tail F s t h r M H B E.
destruct(YcO _ _ _ _ _ _ E)as(u&S&R).
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ S));exact H).
destruct(Tail F u t h r(YQ _ _ _ _ S M)Hu B R)as(pre&last&At&Run&Hp&Pl&Kept).
exists pre,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|].
split;[exact Run|];split;[exact Hp|];split;[rewrite Pl,(proj1(Ybl _ _ _ _ S));reflexivity|];intros a Lo;rewrite Kept by exact Lo.
exact(proj1(record_store _ 248 addr val off Offset Small F s u None h a M H B Lo S)).
Qed.
Lemma YcTr k sh args q:k<>strlit "h" ->k<>strlit "pl" ->YcTo q ->YcTo(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne Npl Tail F s t h r M H B E.
destruct(Yyx _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&v&z&end_&Args&L&_&Call&Cont&Run).
rewrite(proj1 M)in L;pose proof(Ybn4 _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Run with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Hb:Ya bound(strlit "h")h)by(apply Yat;[exact Ne|exact H]).
destruct(Tail F bound end_ h r(YQ _ _ _ _ Call M)Hb B Run)as(pre&last&At&Pay&Hp&Pl&Keep).
exists pre,last;split;[eapply Yn;eassumption|];split;[exact Pay|];split;[exact Hp|];split.
- rewrite Pl;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a Lo;rewrite Keep by exact Lo;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Definition YcTs:=match byte_tail with Seq _ q=>q|_=>panLang.Skip end.
Theorem YcTt:YcTo YcTs.
Proof.
unfold YcTs,byte_tail,marked_tail;cbn[prefix_target Yb8v Yf6 Yi guestFn_payload_header body].
repeat first[exact YcTp|eapply YcTq;[reflexivity|vm_compute;reflexivity|]|apply YcTr;[discriminate|discriminate|]].
Qed.
End Qge.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo Qae Qad QaS QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 Qag QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QY QaL QaHM Qa4 Qc5 Qge Q4g Qbb QaZ Qcd QRm Qnh QcV QaO.
Definition YcTu:=match Yf6 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Definition YcTv:=match YcTu with Seq _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Definition YcTw(p:prog 64):=forall F(s t:state 64 F)hdr a,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->w2n a+8<=w2n hdr ->evaluate(p,s)=(None,t) ->locals t=locals s/\globals t=globals s/\memory t a=memory s a.
Lemma YcTx:YcTw(YFt(loc "h")(panLang.Const(n2w 248))).
Proof.
intros F s t hdr a M H B Lo E.
destruct(YPC s t(loc "h")(panLang.Const(n2w 248))hdr 248(proj1 M)H eq_refl eq_refl B E)as(L&G&Mem).
exact(conj L(conj G(Mem a(or_introl Lo)))).
Qed.
Lemma YcTy addr val off:Yyo(strlit "h")addr=Some off ->off<248 ->YcTw(Store addr val).
Proof.
intros Offset Small F s t hdr a M H B Lo E;destruct(record_store _ 248 addr val off Offset Small F s t None hdr a M H B ltac:(lia)E)as(Mem&G).
exact(conj(proj1(Ybl _ _ _ _ E))(conj G Mem)).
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo Qae Qad QaS QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 Qag QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QaO QY QaL QaHM Qa4 Qc5 Qge Q4g Qbb QaZ Qcd QRm.
Definition YcTz:=discard "keccak256"[loc "tmp";panLang.Const(n2w 1);loc "oh"].
Example ommers_hash_site:byte_tail=Seq YcTz YcTs.
Proof. reflexivity. Qed.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo Qae QaS QlD QbH Qdk Qa2 QcJ QaB Qdd QZ QA3 Qag QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QaO QY QaL QaHM Qa4 Qcd QaZ Qia Qad QaI5 Qaj QaHZ Qaw QaY.
Lemma YcU0 {F}(start s t:state 64 F)root key tail n hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail)s ->evaluate(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
globals b=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w n))) /\
w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
evaluate(tail,b)=(Some(panSem.Return ret),fin).
Proof.
intros M Ptr Bound Small Path Run;destruct(Yyx _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&_&Call&Cont&Body).
injection Args as<-. unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
specialize(Room Bound);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end.
split;[exact Cont|];split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|].
split;[exact Gl|];auto.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo Qae Qad QaS QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 Qag QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QY QaL QaHM Qa4 Qc5 Qge Q4g Qbb QaZ Qcd QRm Qnh QcV QaO.
Import QaNm.
Definition YcU1(p:prog 64):=forall F(s t:state 64 F)ret hdr,mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached p s YcTv u/\mapped u/\locals u=locals s/\globals u=globals s/\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\evaluate(YcTv,u)=(Some(panSem.Return ret),last).
Lemma YcU2:YcU1 YcTv.
Proof. intros F s t ret hdr M H Lo Fit E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YcU3 x q:falls_through x=true ->YcTw x ->YcU1 q ->YcU1(Seq x q).
Proof.
intros Fall Frame Tail F s t ret hdr M H Lo Fit E;destruct(YaD x q s t ret Fall E)as(v&X&R).
destruct(Frame F s v hdr(n2w 0)M H Fit ltac:(exact Lo)X)as(L&G&_).
assert(Hv:Ya v(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F v t ret hdr(YQ _ _ _ _ X M)Hv Lo Fit R)as(u&last&At&Mu&Lu&Gu&Keep&End).
exists u,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,X]|exact At]|].
split;[exact Mu|split;[congruence|split;[congruence|split;[|exact End]]]].
intros a Below;rewrite Keep by exact Below;exact(proj2(proj2(Frame F s v hdr a M H Fit Below X))).
Qed.
Theorem YcU4:YcU1 YcTu.
Proof.
unfold YcTu;cbn[Yf6 Yi guestFn_payload_header body].
repeat first[exact YcU2|apply YcU3;[reflexivity|first[exact YcTx|eapply YcTy;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End QaNp.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo Qae Qad QaS QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 Qag QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QaO QY QaL QaHM Qa4 Qc5 Qge Q4g Qbb QaZ Qcd QRm QaNn.
Theorem YcU5 {F}(s t:state 64 F)ret hdr tmp oh st pad frontier:mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->Yb5 s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->evaluate(Seq Yb8w byte_tail,s)=(Some(panSem.Return ret),t) ->exists pre last,reached(Seq Yb8w byte_tail)s YOP pre/\evaluate(YOP,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hdr/\forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H Tmp Out(St&Pad&As&Ap&Bst&Bp)Fit Bt Bo Of E.
destruct(Yb90 _ _ _ _ _ _ E)as(b&Byte&More).
destruct(YEV(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB&GlB&ByteMem).
rewrite ommers_hash_site in More;destruct(YaD YcTz YcTs b t ret eq_refl More)as(c&Hash&Tail).
pose proof(YQ _ _ _ _ Byte M)as Mb;pose proof(YQ _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(YhL _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
destruct(YcTt F c t hdr ret Mc Hc Fit Tail)as(pre&last&At&Run&Hp&Pl&Mem).
exists pre,last;split.
- eapply Yn;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite<-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Run|split;[exact Hp|]];intros a Low Below;rewrite Mem by lia.
rewrite(Ybmp b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End QaNq.
Module QaNr.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 Qag QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QaO QY QaL QaHM Qa4 Qc5 Qge Q4g Qbb QaZ Qcd QRm QaNm QaNn QaNo QcX Qae Qad QaS.
Definition YcU6:=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]YcTu.
Definition YcU7:=Dec(strlit "raw")One(Ykh(strlit "pl")0)YcU6.
Definition YcU8:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 8)](Seq Yb8w byte_tail).
End QaNr.
Module Qhb.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 QdS QJ QaHJ QaN QQ Qbc QoM Qaa Qak QaO QY QaL QaHM Qa4 Qc5 Qge Q4g Qbb QaZ Qcd QRm QaNm QaNn QaNo QcX Qae Qad QaS QaNp QaNq QaNr QcE Qan Qa7 Qc9 Qag Qab.
Example header_keeps_block_key:keeps_key(strlit "bs")Ydm Yf6=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcU9 {F}(s t:state 64 F)ret hp st pad:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YcA s hp ->Yb5 s st pad YG ->evaluate(Yf6,s)=(Some(panSem.Return ret),t) ->exists pre last,reached Yf6 s YOP pre/\evaluate(YOP,pre)=(Some(panSem.Return ret),last) /\
Ya pre(strlit "h")hp/\YcA pre hp.
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(Ykh(strlit "si")0)YcU7,s)=(Some(panSem.Return ret),t))in Run.
destruct(YDD _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YDD _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcU0 s entry t2 _(strlit "h")YcTu 248 hp ret M Hp Upper eq_refl R2 E2)as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yab hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcU4 F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yo c oh)by(unfold Yo;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcU8,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcU0 b c lastc _(strlit "oh")YcU8 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yab oh(n2w 32))in*.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcU0 b d lastd _(strlit "tmp") (Seq Yb8w byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb5 e st pad YG)by(unfold Yb5;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcU5 e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached Yf6 s YOP pre)by(eapply Yn;[exact Rb|];eapply Yn;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
apply(Yqk s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity.
Qed.
End Qhb.
Module Qgm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB.
Import Qge QdS QoM.
Definition YcUA(p:prog 64):=match p with Seq(panLang.Store a _)_=>bool_decide(Yyo(strlit "h")a=Some 104)|_=>false end.
Example payload_floor_checks:forallb(YaG YcUA writer_family)(functions guestAst)=true/\
YjY[]Yf6=true/\Yhm Yf6=true/\
excludes_site Yl1 Ymb Yf6=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcUB {F}(s pre:state 64 F)low:code s=Yh ->YaJ low(globals s) ->reached Yf6 s YOP pre ->YaJ low(globals pre).
Proof.
intros C Floor At;destruct payload_floor_checks as(T&Marks&Pure&No);destruct permanent_sponge_checks as(Closed&_).
refine(Ynf Yf6 s low C _ YcUA T Marks Pure Floor _ pre At eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
Qed.
End Qgm.
Module Qg6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QdS.
Definition YcUC(p:prog 64):=match p with|Dec x One _(Dec y One _(DecCall h One f _ _)) =>bool_decide(x=strlit "pl" /\y=strlit "raw" /\h=strlit "h" /\f=strlit "alloc")
|_=>false end.
Example early_header_exclusion:forallb(YaG YcUC YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcUD {F} a b(s u:state 64 F):code s=Yh ->excludes_site YcUC YJx a=true ->reached(Seq a b)s Yf6 u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yf6 u.
Proof.
intros C Clean Path;destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(YaU _ _ early_header_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YcUE {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yf6 u ->Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Path;destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x Yf6 u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YcUD Yf3 _ entry u C eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcUD Ymr _ a u Ca eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcUD YmX _ b u Cb eq_refl T2)as(c&Sponge&T3).
exact(Y7u entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qg6.
Module QaNs.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 QdS QJ QaHJ QaN QQ Qaa Qak QaO QY QaHM Qa4 Qge Q4g Qbb QaZ Qcd QRm QaNn QaNo QcX Qae Qad QaS QaNp QaNq QaNr QcE Qan Qa7 Qc9 Qag Qab.
Import Qnh QaL QoM Qc5 QaNm Qbc.
Fixpoint YcUF(p:prog 64):prog 64:=match p with|Seq _ q|Dec _ _ _ q=>YcUF q|DecCall _ _ f _ q=>if bool_decide(f=strlit "block_rlp_length")then p else YcUF q|_=>panLang.Skip end.
Definition YcUG:=Eval cbn[YcUF YOP]in YcUF YOP.
Definition YcUH p:=forall F(s t:state 64 F)ret hdr,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaJ(w2n hdr)(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached p s YcUG u/\evaluate(YcUG,u)=(Some(panSem.Return ret),last) /\
Ya u(strlit "h")hdr/\YaJ(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YcUI:YcUH YcUG.
Proof. intros F s t ret hdr M H Fit Floor E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YcUJ a v q off:Yyo(strlit "h")a=Some off ->off<248 ->YcUH q ->YcUH(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t ret hdr M H Fit Floor E.
destruct(YaD(panLang.Store a v)q s t ret eq_refl E)as(z&W&Run).
destruct(Ybl _ _ _ _ W)as(L&G).
destruct(More F z t ret hdr(YQ _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run)as(u&last&At&End&Hu&Credit&Keep).
exists u,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YcTy a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YcUK k sh e q:k<>strlit "h" ->YcUH q ->YcUH(Dec k sh e q).
Proof.
intros Ne More F s t ret hdr M H Fit Floor E.
destruct(YDD _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&last&_&_&At&Run).
destruct(More F(set_var k v s)last ret hdr M(Yat s k v _ hdr Ne H)Fit Floor Run)as(z&fin&Site&End&Hz&Credit&Keep).
exists z,fin;split;[eapply Yn;[exact At|exact Site]|auto 8].
Qed.
Lemma YcUL k n q:k<>strlit "h" ->n<dimword 64 ->YcUH q ->YcUH(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp&Hp&Low&Hi)E.
destruct(YcU0 s s t _ k q n hp ret M Hp Hi Small(reached_root _ _)E)as(b&last&At&Mb&L&Mem&G&Space&Lim&Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaJ(w2n hdr)(globals b))by(exists(Yab hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b last ret hdr Mb Hb Fit Credit Run)as(z&fin&Site&End&Hz&Cz&Keep).
exists z,fin;split;[eapply Yn;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.
Lemma YcUM name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->YcUH q ->YcUH(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YFt(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp&Hp&Low&Hi)E.
destruct(YcU0 s s t _(strlit name)_ n hp ret M Hp Hi ltac:(lia) (reached_root _ _)E)as(b&last&At&Mb&L&Mem&G&Space&Lim&Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YaD(YFt(loc name)(panLang.Const(n2w n)))q b last ret eq_refl Run)as(z&Clear&Tail).
destruct(YPC b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yab hp(n2w n)));lia)Clear)as(Lz&Gz&Same).
assert(Credit:YaJ(w2n hdr)(globals z))by(exists(Yab hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z last ret hdr(YQ _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail)as(u&fin&Site&End&Hz&Cz&Keep).
exists u,fin;split;[eapply Yn;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YcUN:YcUH YOP.
Proof.
unfold YOP,QdS.copy_tail;cbn[marked_tail prefix_target Yf6 Yi guestFn_payload_header body].
repeat first[exact YcUI|eapply YcUJ;[reflexivity|vm_compute;reflexivity|]|apply YcUK;[discriminate|]|apply YcUM;[discriminate|vm_compute;reflexivity|]|apply YcUL;[discriminate|vm_compute;reflexivity|]].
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
Import QN QT QU Qc5 QQ Qfu QXr QXq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters SourceSemantics.
Import Q9q QaD8 QaD6 QaD9 Qa7n Qml Q6m QJ Qbf Qa4 QZ QcJ Qa0 QaDA Qa7m QaDB Qad QaO QaDC QaD5 QaD4 Qa5d Qmb QaC QbJ Qec Qa2l Qaw QaDD QaDE Qm7 Qa7k Qgy Qay QaY Qa7d QaB Qpm QqD Qah QbW QcV QaDF QPU Q7q QcX QaDG.
Lemma YcUO {F}(s z:state 64 F)src size vs pc ls sh val p:mapped s ->Ya s(strlit "p")p ->w2n p+128<dimword 64 ->
(forall v,eval s size=Some v ->exists w,v=ValWord w) ->OPT_MMAP(eval s)[loc "p";src;size]=Some vs ->lookup_code(code s)(strlit "rlp_encode_bytes")vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->exists k,1<=k/\w2n p+k<=YbHE p/\val=ValWord(n2w k) /\globals z=globals s/\
forall a,w2n a+8<=w2n p ->memory z a=memory s a.
Proof.
intros M P Room Word Args Look Run;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(Word v V)as(n& ->).
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbHH entry z _ n val M D N Room Run)as(k&Lo&Hi&Val&G&W).
exists k;split;[exact Lo|split;[exact Hi|split;[exact Val|split;[exact G|intros a Low;apply W;left;exact Low]]]].
Qed.
Definition YcUP src size:=YNk(strlit "rlp_encode_bytes")[loc "p";src;size].
Lemma YcUQ {F} src size cap:
(forall(s:state 64 F)v,eval s size=Some v ->exists w,v=ValWord w) ->heapEnd+31<=cap ->cap+128<dimword 64 ->
@YPm F(Seq(YcUP src size)cursor_advance)cap(cap+9).
Proof.
intros Word Limit Fit s t base top p M P Pos Hp Floor E.
destruct(Ya3 _ _ _ _ E)as(u&B&A).
destruct(YbEd _ _ _ _ B)as(vs&pc&ls&sh&val&z&Args&L&Run& ->).
destruct(YcUO s z src size vs pc ls sh val p M P ltac:(lia) (Word s)Args L Run)as(k&Lo&End& -> &G&W).
destruct(YbEe s z t p k P A)as(Q&Gt&Mt);unfold YbHE in End.
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[congruence|intros a Low;rewrite Mt;apply W;lia]]].
Qed.
Lemma YcUR {F} e cap:cap+56<dimword 64 ->
@YPm F(Seq(YNk(strlit "rlp_put_u256")[loc "p";e])cursor_advance)cap(cap+33).
Proof.
intros Fit s t base top p M P Pos Hp Range E.
apply(YbgV e cap Fit s t base top p M P Pos Hp Range).
destruct(Ya3 _ _ _ _ E)as(u&Call&Step);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
assert(Equal:evaluate(YbEQ e,s)=evaluate(YNk(strlit "rlp_put_u256")[loc "p";e],s)).
{ unfold YbEQ,YNk;rewrite(evaluate_eqn(panLang.Call _(strlit "tx_put_u256")_)),(evaluate_eqn(panLang.Call _(strlit "rlp_put_u256")_));cbn[evaluate_body].
rewrite(proj1 M);destruct(OPT_MMAP _ _)as[vs|];[|reflexivity];cbn[option.OPTION_BIND];unfold lookup_code.
assert(A:FLOOKUP Yh(strlit "rlp_put_u256")=FLOOKUP Yh(strlit "tx_put_u256"))by(vm_compute;reflexivity).
rewrite A;reflexivity. }
rewrite Equal,Call;exact Step.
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
Import QN QT QU Qc5 QQ Qfu QXr QXq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters SourceSemantics.
Import Q9q QaD8 QaD6 QaD9 Qa7n Qml Q6m QJ Qbf Qa4 QZ QcJ Qa0 QaDA Qa7m QaDB Qad QaO QaDC QaD5 QaD4 Qa5d Qmb QaC QbJ Qec Qa2l Qaw QaDD QaDE Qm7 Qa7k Qgy Qay QaY Qa7d QaB Qpm QqD Qah QbW QcV QaDF.
Definition YcUS:=match declaration_named(strlit "payload_len")(Yi guestFn_encode_header)with|Some p=>p|None=>Skip end.
Lemma YcUT {F} (s t:state 64 F) (base:word 64)ret:code s=Yh ->Ya s(strlit "buf")base ->w2n base+20<dimword 64 ->evaluate(YcUS,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&u&Sub&Run& ->).
destruct(Yxh _ _ _ _ Sub)as(len& ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s)in*.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&h&z&last&Args&Look&Measure&Next& ->).
cbn[OPT_MMAP eval]in Args;unfold s1 in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yi guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
change(code s1)with(code s)in Look;rewrite C in Look.
pose proof(YbDv YbDw YbDx(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s1))z _ C Measure)as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEk entry z len h C L Measure)as(width&Small& ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(start&final&V&Tail& ->).
unfold s1 in V;cbn[eval loc OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as<-;rewrite(proj1 WORD_ADD_0)in Tail.
set(dst:=(base+n2w 9-n2w width)%w).
assert(B10:w2n(base+n2w 9)%w=w2n base+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st)in*end.
assert(S:Ya at_start(strlit "start")dst)by(unfold at_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"])_ _ _ _ eq_refl Tail)as(a&Call&After).
destruct(YbE _ _ _ _ _ Call Logic.I)as(args&hd&hs&sh&rv&done_&A&Look&Header&_& ->).
cbn[OPT_MMAP loc eval]in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len"))as[v|]in A;[injection A as<-|discriminate A].
assert(Ca:code at_start=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
assert(Fh:FLOOKUP Yh(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yi guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st)in*end.
assert(D:Ya he(strlit "dst")dst)by(unfold he,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfs he done_ dst rv Ca D ltac:(lia)Header)as(k&_&_&Gh&Mem).
rewrite evaluate_eqn in After;cbn[evaluate_body]in After.
destruct(eval(set_locals(locals at_start)done_)_)as[res|]in After;[|discriminate After];destruct(_<=? _)in After;[injection After as _<-|discriminate After].
split;[exact(eq_trans Gh(f_equal snd Data))|intros addr Low].
change(memory done_ addr=memory s addr);assert(Safe:w2n addr+8<=w2n dst)by lia.
exact(eq_trans(Mem addr(or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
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
Import QN QT QU Qc5 QQ Qfu QXr QXq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters SourceSemantics.
Import Q9q QaD8 QaD6 QaD9 Qa7n Qml Q6m QJ Qbf Qa4 QZ QcJ Qa0 QaDA Qa7m QaDB Qad QaO QaDC QaD5 QaD4 Qa5d Qmb QaC QbJ Qec Qa2l Qaw QaDD QaDE Qm7 Qa7k Qgy Qay QaY Qa7d QaB Qpm QqD Qah QbW QcV QaDF QPU Q7q QcX QaDG QaNt QaNu.
Definition YcUU {F} cmd cap:=forall(s t:state 64 F) (base top p:word 64)ret,mapped s ->Ya s(strlit "buf")base ->Ya s(strlit "p")p ->w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yz ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma YcUV {F} head tail a b:@YaXR F head ->(forall(s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "buf")=FLOOKUP(locals s)(strlit "buf")) ->
@YPm F head a b ->@YcUU F tail b ->@YcUU F(Seq head tail)a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(Ydv _ _ _ _ _ No E)as(u&H&End).
destruct(Head s u base top p M P Pos Hp Range H)as(q&Q&B&G&Mem).
assert(Bu:Ya u(strlit "buf")base)by(unfold Ya;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret(YQ _ _ _ _ H M)Bu Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(Gt&K).
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma YcUW {F} head tail a b:@YaXR F head ->framed(strlit "buf")head=true ->
@YPm F head a b ->@YcUU F tail b ->@YcUU F(Seq head tail)a.
Proof. intros No Fr;apply YcUV;[exact No|intros s t E;exact(Ybi _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma YcUX {F} head tail a b:falls_through head=true ->framed(strlit "buf")head=true ->
@YPm F head a b ->@YcUU F tail b ->@YcUU F(Seq head tail)a.
Proof. intros Fh;apply YcUW;intros s t v E;exact(Yiq _ Fh _ _ _ E). Qed.
Lemma YcUY {F} call tail a b:falls_through call=true ->framed(strlit "buf")call=true ->
@YPm F(Seq call cursor_advance)a b ->@YcUU F tail b ->@YcUU F(Seq call(Seq cursor_advance tail))a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite Ybh4 in E.
eapply(YcUX(Seq call cursor_advance)tail a b);[cbn[falls_through];rewrite Fall;reflexivity|cbn[framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Definition YcUZ:=match Yi guestFn_encode_header with|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ tail)))=>tail|_=>Skip end.
Local Ltac header_size:=intros st v Read;first[exact(Yg4 _ _ _ Read)|injection Read as<-;eexists;reflexivity].
Local Ltac header_pair:=first[apply YcUQ;[header_size|vm_compute;discriminate||reflexivity|vm_compute;reflexivity]|apply Ybgd;vm_compute;reflexivity|apply YcUR;vm_compute;reflexivity].
Theorem YcUa {F}:@YcUU F YcUZ(heapEnd+40).
Proof.
unfold YcUZ;cbv beta iota zeta delta[Yi guestFn_encode_header body].
repeat lazymatch goal with|-YcUU(Seq(Call _ ?f ?args)(Seq _ _))_=>eapply(YcUY(Call _ f args));[reflexivity|reflexivity|header_pair|]end.
eapply YcUX;[reflexivity|reflexivity| |].
- eapply YbgY;[shelve|eapply YbgU;[header_pair|header_pair]].
- intros s t base top p ret M Buf P Pos Hp Range E;apply(YcUT s t base ret(proj1 M)Buf);[change(w2n Yz)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia|exact E].
Unshelve. vm_compute;discriminate||reflexivity.
Qed.
End QaNv.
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
Import QN QT QU Qc5 QQ Qfu QXr QXq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters SourceSemantics.
Import Q9q QaD8 QaD6 QaD9 Qa7n Qml Q6m QJ Qbf Qa4 QZ QcJ Qa0 QaDA Qa7m QaDB Qad QaO QaDC QaD5 QaD4 Qa5d Qmb QaC QbJ Qec Qa2l Qaw QaDD QaDE Qm7 Qa7k Qgy Qay QaY Qa7d QaB Qpm QqD Qah QbW QcV QaDF QPU Q7q QcX QaDG QaNt QaNv Qa7a Qae Qhi QbI.
Theorem YcUb {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_encode_header,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 1024))) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ptr Ok E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Alloc&Run& ->).
cbn[OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 1024)v(proj1 M)eq_refl Alloc)as(base&At&Room&Limit& -> &Mem&Glob)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;unfold Yo in Ptr;rewrite Ptr in At;injection At as<-.
set(top:=Yab hp(n2w 1024))in*;specialize(Room Ok);change(w2n hp+1024<=w2n top)in Room.
lazymatch type of Run with evaluate(_,?en)=_=>set(buf:=en)in*end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p&u&V&Bind& ->).
change(eval buf(increment(strlit "buf")(n2w 9))=Some p)in V.
rewrite(Ybe buf(strlit "buf")hp(n2w 9)Buf)in V;injection V as<-.
set(p:=(hp+n2w 9)%w)in*;set(first:=set_var(strlit "p")(ValWord p)buf)in*.
assert(P:Ya first(strlit "p")p)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mf:mapped first)by(exact(YQ _ _ _ _ Alloc M)).
assert(Pos:w2n p=w2n hp+9)by(unfold p;apply Yq;pose proof(w2n_lt top);lia).
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(args&fn&params&sh&val&mid&done_&A&Look&Byte&Body& ->).
destruct(YcUO first mid _(panLang.Const(n2w 32))args fn params sh val p Mf P ltac:(change(w2n Yz)with 2952790016 in Ok;change(dimword 64)with 18446744073709551616;lia)ltac:(intros x[= <-];eexists;reflexivity)A Look Byte)as(k&Lo&End& -> &G&Older).
lazymatch type of Body with evaluate(_,?en)=_=>set(width:=en)in*end.
destruct(YaD cursor_advance YcUZ width done_ ret eq_refl Body)as(next&Advance&R).
destruct(YbEe first mid next p k P Advance)as(Q&Gn&Mn).
assert(Bn:Ya next(strlit "buf")hp).
{ unfold Ya;rewrite(Ybi(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I).
unfold width,first;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(H:globals next=globals s|+ (strlit "heap_ptr",ValWord top))by(exact(eq_trans Gn(eq_trans G Glob))).
assert(Mnxt:mapped next)by(exact(YQ _ width _ _ Advance(YQ _ _ _ _ Byte Mf))).
assert(Space:w2n Yz+512<heapEnd/\heapEnd+512<dimword 64)by(split;vm_compute;reflexivity).
assert(Cap:w2n p+k<=heapEnd+40)by(unfold YbHE in End;lia).
assert(Qn:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
destruct(YcUa next done_ hp top _ ret Mnxt Bn Q ltac:(lia)ltac:(rewrite H,FLOOKUP_UPDATE;reflexivity)ltac:(lia)R)as(Gt&W).
split;[exact(eq_trans Gt H)|intros addr Low;change(memory done_ addr=memory s addr);rewrite W,Mn by exact Low;rewrite Older by lia;change(memory z addr=memory s addr);rewrite Mem;reflexivity].
Qed.
End QaNw.
Module QaNx.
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
Import QN QT QU Qc5 QQ Qfu QXr QXq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters SourceSemantics.
Import Q9q QaD8 QaD6 QaD9 Qa7n Qml Q6m QJ Qbf Qa4 QZ QcJ Qa0 QaDA Qa7m QaDB Qad QaO QaDC QaD5 QaD4 Qa5d Qmb QaC QbJ Qec Qa2l Qaw QaDD QaDE Qm7 Qa7k Qgy Qay QaY Qa7d QaB Qpm QqD Qah QbW QcV QaDF QPU Q7q QcX QaDG QaNt QaNv Qa7a Qae Qhi QbI.
Import alignment.
Import Qam QaNw Q4g Qcd QfH Q7m QaP QdA QlM QEi QaZ.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Import Qbe QfI Qah.
Definition YcUc:=match Yi guestFn_block_rlp_length with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ r))=>r|_=>Skip end.
Example length_reads_checked:arithmetic_read_only(arithmetic_reader 8)YcUc=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcUd {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_block_rlp_length,s)=(Some(panSem.Return ret),t) ->Yo t hp/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)YOL L)as ->.
destruct(Yl7(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&enc&ps&sh&v&mid&end_&_&Find&Encode&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_header")=Some([(strlit "h",One)],(Yi guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(YcUb(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G&W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
change(evaluate(Seq(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YcUc,entry)=(Some(panSem.Return ret),end_))in Tail.
destruct(YaD(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YcUc entry end_ ret eq_refl Tail)as(r&Release&End).
assert(C:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(Mark:Ya entry(strlit "mark")hp)by(unfold entry,marked,Ya;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVL entry r hp C Mark Release)as(_&Mem&Gr).
pose proof(Ydq _(YbV 8)YcUc length_reads_checked r end_ _(eq_trans(evaluate_code_invariant _ _ _ _ Release)C)End)as Data.
pose proof(f_equal fst Data)as E;change(memory end_=memory r)in E;pose proof(f_equal snd Data)as Gl;change(globals end_=globals r)in Gl.
split;[change(FLOOKUP(globals end_)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,Gr,FLOOKUP_UPDATE;reflexivity|].
intros a Low;change(memory end_ a=memory s a);rewrite E,Mem;exact(W a Low).
Qed.
End QaNx.
Module QgG.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN QaC Qaw Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YKa {F} root(start s t:state 64 F)key sh f args q ret:reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q(set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros At Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&mid&last&A&L&Get&End&Exit).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&Visit&Get1&Post&End1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;reflexivity]]]]]].
Qed.
Lemma YjL {F}(s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->Yl t=Yl s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_<=? 32);[intros[=_<-];reflexivity|discriminate].
Qed.
Open Scope N_scope.
Lemma YcUe {F} root(start s t:state 64 F)key sh f arg p val psh ret:reached root start(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)))s ->FLOOKUP(code s)f=Some([(strlit "addr",One)],(p,psh)) ->Ya s arg val ->evaluate(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)),s)=(Some(panSem.Return ret),t) ->exists en fin v,reached root start p en/\Ya en(strlit "addr")val/\Yl en=Yl s/\
evaluate(p,en)=(Some(panSem.Return v),fin) /\Yl t=Yl fin.
Proof.
intros At Decl K Run;destruct(YKa _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&v&mid&last&A&L&Visit&Body&_&End&Exit).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in K;rewrite K in A;injection A as<-.
unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,mid,v end;split;[exact Visit|split;[reflexivity|split;[reflexivity|split;[exact Body|]]]].
rewrite Exit,(YjL _ _ _ _ End);reflexivity.
Qed.
End QgG.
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
Import QN QT QU Qc5 QQ Qfu QXr QXq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters SourceSemantics.
Import Q9q QaD8 QaD6 QaD9 Qa7n Qml Q6m QJ Qbf Qa4 QZ QcJ Qa0 QaDA Qa7m QaDB Qad QaO QaDC QaD5 QaD4 Qa5d Qmb QaC QbJ Qec Qa2l Qaw QaDD QaDE Qm7 Qa7k Qgy Qay QaY Qa7d QaB Qpm QqD Qah QbW QcV QaDF QPU Q7q QcX QaDG QaNt QaNv Qa7a Qae Qhi QbI.
Import alignment.
Import Qam QaNw Q4g Qcd QfH Q7m QaP QdA QlM QEi QaZ.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Theorem YcUf {F}(s t:state 64 F)hp st pad frontier out ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_header_hash,s)=(Some(panSem.Return ret),t) ->Yo t hp/\forall frame,owned_below frame hp ->Yx3 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M H Cap(St&Pad&As&Ap&Gap&Room)Out Fit Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)YOL L)as ->.
destruct(Yl7(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&enc&ps&sh&v&mid&end_&_&Find&Encode&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_header")=Some([(strlit "h",One)],(Yi guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(YcUb(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G&W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YaD digest_header_call _ entry end_ ret eq_refl Tail)as(u&Hash&Done).
destruct(YaD(discard "heap_release"[loc "mark"])_ u end_ ret eq_refl Done)as(r&Release&Exit).
assert(C:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(S:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(P:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(O:Ya entry(strlit "out")out)by(unfold Ya,entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));unfold entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVL u r hp(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)Mark Release)as(_&Mem&Gr).
apply YbVT in Exit;subst end_.
split;[change(FLOOKUP(globals r)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gr,FLOOKUP_UPDATE;reflexivity|].
intros frame Below Perm Own;destruct(Ybw5 entry u _ _ _ C Hash)as(n&Len).
change(holds frame(memory r));rewrite Mem.
eapply(Ybmo entry u(encoded_part 0)(encoded_part 1)(loc "out")st pad out n C S P O Len As Ap);[pose proof(w2n_lt pad);lia|pose proof(w2n_lt frontier);lia|exact Fit|exact Hash|exact Perm|].
apply(YbBp frame hp(memory s) (memory entry));[exact W|exact Below|exact Own].
Qed.
End QaNy.
Module QgW.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaEo QlD QbH Qdk Qa2 QcJ QaB Qdd QZ Qaw QA3 QdS QJ QaHJ QaN QQ Qaa Qak QaO QY QaHM Qa4 Qge Q4g Qbb QaZ Qcd QRm QaNn QaNo QcX Qae Qad QaS QaNp QaNq QaNr QcE Qan Qa7 Qc9 Qag Qab.
Import Qnh QaL QoM Qc5 QaNm Qbc.
Import asm.
Import QaNs QaNx Qgm QgG QbB Qam QcH QiH QaNy.
Local Opaque guestAst Yh evaluate.
Definition indexed_transactions:=match YcUG with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:YcUG=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F)size ret:Ya s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->w2n size<=8388608/\reached(Seq reject_size indexed_transactions)s indexed_transactions s/\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _)s)in E;cbn[evaluate_body]in E;rewrite G in E.
change(match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s)with|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Raise _ _)s)in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_&&_)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _)s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem YcUg {F}(s t:state 64 F)hp ret:mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yz ->YcA s hp ->YaJ(w2n hp)(globals s) ->evaluate(YOP,s)=(Some(panSem.Return ret),t) ->exists u fin size,reached YOP s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
Ya u(strlit "bl")size/\w2n size<=8388608/\YaJ(w2n hp)(globals u) /\YcA u hp.
Proof.
intros M H Hi R Credit E.
destruct(YcUN F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydm YOP=true)by(vm_compute;reflexivity).
assert(Re:YcA en hp).
{ apply(Yqk s en hp hp R(N.le_refl _));[exact(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YKa _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yh(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yi guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(Yfh v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcUd st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(Yn _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
apply(Yqk en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End QgW.
Module Qgs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 QgW Qan Qge QaKr Qay QaB QRm.
Definition YcUh:list(exp 64):=[Ykh(strlit "pl")32;Ykh(strlit "pl")40;Var Local(strlit "txr")].
Definition YwQ:=match indexed_transactions with Seq _ q=>q|_=>panLang.Skip end.
Example index_transactions_call:indexed_transactions=Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)YwQ.
Proof. reflexivity. Qed.
End Qgs.
Module QaNz.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT Qa0 QQ QXq QaD4 Qbb QZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition YcUi(validator address amount:exp 64) :=Seq(YZk validator) (Seq(Seq(Ybfm address 20)cursor_advance) (YZk amount)).
Theorem YcUj {F} (s t:state 64 F)p validator address amount:mapped s ->Ya s(strlit "p")p ->w2n p+160<dimword 64 ->evaluate(YcUi validator address amount,s)=(None,t) ->exists n,23<=n<=39/\ Ya t(strlit "p")(p+n2w n)%w/\
globals t=globals s/\ YdH s t(w2n p)n.
Proof.
intros M P Room E.
destruct(Ya3 _ _ _ _ E)as(u&First&Rest).
destruct(Ya3 _ _ _ _ Rest)as(v&Address&Amount).
destruct(Ya3 _ _ _ _ Address)as(z&Call&Advance).
destruct(YbEK _ _ _ _(proj1 M)P ltac:(lia)First)as(a&A&Pu&Gu&Mu).
assert(U:w2n(p+n2w a)%w=w2n p+a)by(apply Yq;lia).
pose proof(YQ _ _ _ _ First M)as M1.
destruct(Ybfn _ _ _ _ _ 20 M1 Pu ltac:(lia)ltac:(rewrite U;lia)Call Advance)as(Pv&_&Gv&Mv&_).
change(Ya v(strlit "p")((p+n2w a)+n2w 21)%w)in Pv.
change(YdH u v(w2n(p+n2w a)%w)21)in Mv.
assert(V:w2n((p+n2w a)+n2w 21)%w=w2n p+a+21)by(rewrite Yq by(rewrite U;lia);lia).
pose proof(YQ _ _ _ _ Address M1)as M2.
destruct(YbEK _ _ _ _(proj1 M2)Pv ltac:(rewrite V;lia)Amount)as(b&B&Pt&Gt&Mt).
exists(a+21+b);split;[lia|split].
- rewrite<- !word_add_n2w, !WORD_ADD_ASSOC;exact Pt.
- split;[congruence|intros x H;rewrite Mt by(rewrite V;lia);rewrite Mv by(rewrite U;lia);apply Mu;lia].
Qed.
End QaNz.
Module Q20.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import QaO.
Import Ast.
Import QN QT QU QaB QQ Qbb QXq QXr QaD4 QaNz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YcUk:=match Yi guestFn_encode_withdrawal_rlp with|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ rest))) =>rest|_=>Skip end.
Definition YcUl:=match YcUk with|Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ tail))))) =>tail|_=>Skip end.
Lemma YcUm {F} (s u t:state 64 F)a b:evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YcUn {F} (s t:state 64 F)p ret:mapped s ->Ya s(strlit "p")p ->w2n p+160<dimword 64 ->evaluate(YcUk,s)=(Some(panSem.Return ret),t) ->exists u n,evaluate(YcUl,u)=(Some(panSem.Return ret),t) /\
mapped u/\ FLOOKUP(locals u)(strlit "buf")=FLOOKUP(locals s)(strlit "buf") /\
23<=n<=39/\ Ya u(strlit "p")(p+n2w n)%w/\
globals u=globals s/\ YdH s u(w2n p)n.
Proof.
intros M P Room Run.
cbv[YcUk Yi guestFn_encode_withdrawal_rlp body]in Run.
do 6(lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>let a:=fresh "head" in let h:=fresh "Step" in destruct(YaD p q st t ret eq_refl Run)as(a&h&Rest);clear Run;rename Rest into Run end).
lazymatch type of Step with evaluate(Call _ _[_;?validator],_)=_=>lazymatch type of Step1 with evaluate(Call _ _[_;?addr;_],_)=_=>lazymatch type of Step3 with evaluate(Call _ _[_;?amount],_)=_=>assert(Fields:evaluate(YcUi validator addr amount,s)=(None,head4))by(unfold YcUi,YZk;repeat first[eassumption|eapply YcUm]);destruct(YcUj _ _ _ _ _ _ M P Room Fields)as(n&B);exists head4,n;split;[exact Run|split;[exact(YQ _ _ _ _ Fields M)|split;[exact(Ybi(strlit "buf") (YcUi validator addr amount)eq_refl _ _ _ Fields Logic.I)|exact B]]]end end end.
Qed.
End Q20.
Module QMh.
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
Import QN QQ Qaw Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaC.
Lemma YcUo {F}(s t:state 64 F)key e tail(size hp:word 64):mapped s ->Yo s hp ->w2n hp<=w2n Yz ->eval s e=Some(ValWord size) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(None,t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp size) /\w2n hp+w2n size<=w2n(Yab hp size) /\w2n(Yab hp size)<=w2n Yz/\
evaluate(tail,b)=(None,fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab hp size)) /\t=YcQ s fin key.
Proof.
intros M H Fit V E;destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z size val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl(conj Gl eq_refl)))))).
Qed.
End QMh.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters SourceSemantics.
Import QDW QaZ QaDM QdI Qi6 Qay QcV QnO QeA.
Definition YcUp:exp 64:=Panop Mul[loc "cnt";loc "sz"].
Definition YcUq:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YcUp].
Theorem YcUr {F}(s t:state 64 F)blob len:mapped s ->Ya s(strlit "blob")blob ->eval s YcUp=Some(ValWord len) ->w2n blob<=scratchStart ->evaluate(YcUq,s)=(None,t) ->w2n len<=heapEnd+31/\locals t=locals s/\globals t=globals s/\YdH s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yq;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YAP YcUq eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(YhL _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YcUp]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(loc "p"))as[v|]in Args;[injection Args as<-|discriminate].
rewrite(proj1 M)in Look;destruct(YbiY _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YbhL en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite<-Pos;apply(QeA.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (loc "p")YcUp(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaO0.
Module QaO1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU QaC Qa0.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcUs(f:N->N->N)(x y:option N):option N:=match x,y with Some a,Some b=>Some(f a b)|_,_=>None end.
 
Fixpoint counter_ceiling(key:mlstring)(p:prog 64):option N:=match p with|Seq a b=>YcUs N.add(counter_ceiling key a)(counter_ceiling key b)
|If _ a b=>YcUs N.max(counter_ceiling key a)(counter_ceiling key b)
|Dec name _ _ q|DecCall name _ _ _ q=>if decide(name=key)then None else counter_ceiling key q|_=>counter_effect key p
end.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaO1 Qds QaO.
Definition YcUt:=match Yi guestFn_encode_execution_requests with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YcUu:=match YcUt with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition YcUv:=match YcUu with While _ p=>p|_=>Skip end.
Example request_counter_checks:counter_ceiling(strlit "n")YcUv=Some 1/\counter_effect(strlit "i")YcUv=Some 1.
Proof. vm_compute;auto. Qed.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaO2 QaO0 QaL QaG Qa0.
Definition YcUw:=match YcUv with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _(Seq(If _ yes _)_)))))))=>yes|_=>Skip end.
Definition YcUx:=match YcUw with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition YcUy:=match YcUx with Seq _(Seq _ b)=>b|_=>Skip end.
Definition YcUz:exp 64:=Op asm.Add[YcUp;Const(n2w 8)].
Example request_blob_shape:YcUw=DecCall(strlit "blob")One(strlit "alloc")[YcUz]YcUx/\
YcUx=Seq(StoreByte(loc "blob")(loc "i"))(Seq YcUq YcUy).
Proof. split;reflexivity. Qed.
Lemma YcV0 {F}(s t:state 64 F):locals t=locals s ->eval t YcUp=eval s YcUp.
Proof. intros L;unfold YcUp;cbn[loc eval OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma YcV1 {F}(s t:state 64 F)buf:locals t=locals s|+(strlit "blob",ValWord buf) ->eval t YcUp=eval s YcUp.
Proof. intros L;unfold YcUp;cbn[loc eval OPT_MMAP];rewrite L,!FLOOKUP_UPDATE;reflexivity. Qed.
Theorem YcV2 {F}(s t:state 64 F)base n blob bytes:Ya s(strlit "arr")base ->Ya s(strlit "n")n ->Ya s(strlit "blob")blob ->eval s YcUp=Some(ValWord bytes) ->evaluate(YcUy,s)=(None,t) ->let slot:=(base+n*n2w 16)%w in
locals t=locals s|+(strlit "n",ValWord(n+n2w 1)%w) /\globals t=globals s/\
memory t slot=Word blob/\memory t(slot+n2w 8)%w=Word(bytes+n2w 1)%w/\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base Nn Blob Bytes Run;cbn zeta.
destruct(Ya3 _ _ _ _ Run)as(u&A&Rest);destruct(Ya3 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybl _ _ _ _ A)as(Lu&Gu);destruct(Ybl _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+n*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de _,s)=_=>assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity)end.
destruct(YbK _ _ _(loc "blob")_ _ D Blob A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de _,u)=_=>assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity)end.
assert(Bu:eval u YcUp=Some(ValWord bytes))by(rewrite(YcV0 s u Lu);exact Bytes).
assert(V:eval u(Op asm.Add[YcUp;Const(n2w 1)])=Some(ValWord(bytes+n2w 1)%w))by(cbn[eval OPT_MMAP];rewrite Bu;reflexivity).
destruct(YbK _ _ _ _ _ _ D' V B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w)by(intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate).
destruct(YcY _ _ _ _ Adv)as(val&Inc& ->);cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,Nn in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaO3.
Module QaO4.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QMh QaO0 QaO3 Qad Qae QaC Qa0.
Theorem YcV3 {F}(s t:state 64 F)hp base n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->evaluate(YcUw,s)=(None,t) ->exists len next,let slot:=(base+n*n2w 16)%w in
w2n hp+w2n len+8<=w2n next/\w2n next<=w2n Yz/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\
Ya t(strlit "n")(n+n2w 1)%w/\memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(len+n2w 1)%w/\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr Nn E;rewrite(proj1 request_blob_shape)in E.
assert(Valid:exists len,eval s YcUp=Some(ValWord len)).
{ destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&_).
change(OPT_MMAP(eval s)[Op asm.Add[YcUp;Const(n2w 8)]]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;destruct(eval s YcUp)as[[[len]| |]|]eqn:V in Args;try discriminate Args;eauto. }
destruct Valid as(len&Bytes).
assert(A:eval s YcUz=Some(ValWord(len+n2w 8)%w))by(unfold YcUz;cbn[eval OPT_MMAP];rewrite Bytes;reflexivity).
destruct(YcUo s t(strlit "blob")YcUz YcUx _ hp M H Cap A E)as(b&fin&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb&Exit).
rewrite(proj2 request_blob_shape)in Body;destruct(Ya3 _ _ _ _ Body)as(u&Tag&Rest).
destruct(Ya3 _ _ _ _ Rest)as(v&Copy&Pub).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YEV(loc "blob")(loc "i")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu&Gu&Bu).
assert(Bu':Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(U:eval u YcUp=Some(ValWord len))by(rewrite(YcV0 b u Lu),(YcV1 s b hp Lb);exact Bytes).
destruct(YcUr u v hp len(YQ _ _ _ _ Tag Mb)Bu' U Cap Copy)as(Small&Lv&Gv&W).
assert(Now:w2n(len+n2w 8)%w=w2n len+8)by(apply Yq;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
assert(Bv:Ya v(strlit "blob")hp)by(unfold Ya;rewrite Lv;exact Bu').
assert(Av:Ya v(strlit "arr")base)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Arr).
assert(Nv:Ya v(strlit "n")n)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Nn).
destruct(YcV2 v fin base n hp len Av Nv Bv ltac:(rewrite(YcV0 u v Lv);exact U)Pub)as(Lf&Gf&C0&C8&Keep).
exists len,(Yab hp(len+n2w 8)%w);cbn zeta;split;[lia|split;[exact Limit|split;[rewrite Gt,Gf,Gv,Gu,Gb;reflexivity|split]]].
- rewrite Exit;apply YcI;[discriminate|unfold Ya;rewrite Lf,FLOOKUP_UPDATE;reflexivity].
- split;[rewrite Mt;exact C0|split;[rewrite Mt;exact C8|intros a Low X Y;rewrite Mt,Keep by assumption;rewrite W by(left;lia);rewrite Bu by(left;lia);exact(f_equal(fun m=>m a)Mem)]].
Qed.
End QaO4.
Module QaO5.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaO4 QaO2 QaO3 QaC Qa0 Qah QcD QaO Q20 Qbc.
Definition YcV4:=match YcUv with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a(Seq b(Seq c(Seq d _))))))=>Seq a(Seq b(Seq c d))
|_=>Skip end.
Definition YcV5:=If(Cmp asm.NotEqual(loc "cnt")(Const(n2w 0)))YcUw Skip.
Theorem YcV6 {F}(s t:state 64 F)base n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->evaluate(YcUv,s)=(None,t) ->exists b v:state 64 F,mapped b/\memory b=memory s/\globals b=globals s/\Ya b(strlit "arr")base/\Ya b(strlit "n")n/\
evaluate(YcV5,b)=(None,v) /\memory t=memory v/\globals t=globals v/\
(forall x,Ya v(strlit "n")x ->Ya t(strlit "n")x).
Proof.
intros M Arr Nn Run.
do 3(let x:=fresh "value" in let u:=fresh "out" in destruct(YdV _ _ _ _ _ _ Run)as(x&u&_&Next& ->);clear Run;rename Next into Run).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
do 4(let u:=fresh "phase" in let a:=fresh "Guard" in destruct(Ya3 _ _ _ _ Run)as(u&a&Next);clear Run;rename Next into Run).
destruct(Ya3 _ _ _ _ Run)as(v&Choose&Inc).
assert(Width:evaluate(YcV4,entry)=(None,phase2))by(unfold YcV4;repeat first[eassumption|eapply YcUm]).
pose proof(Yf7 no_reads Yhb YcV4 eq_refl entry phase2 None(proj1 M)Width)as Data.
destruct(YcY _ _ _ _ Inc)as(x&_& ->).
exists phase2,v;split;[exact(YQ _ _ _ _ Width M)|split;[exact(f_equal fst Data)|split;[exact(f_equal snd Data)|split]]].
- unfold Ya;rewrite(Ybi(strlit "arr")YcV4 eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Arr.
- split;[unfold Ya;rewrite(Ybi(strlit "n")YcV4 eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn|].
split;[exact Choose|split;[reflexivity|split;[reflexivity|]]].
intros w W;do 3(apply YcI;[discriminate|]);apply Yat;[discriminate|exact W].
Qed.
End QaO5.
Module QK4.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD QGO Qan Qcd QfE QCh Qld Qqp QaKo QeB.
Example block_index_workspace_checks:List.forallb(YaG YH0 YGR)(functions guestAst)=true/\
List.forallb(YaG YH0 writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcV7 {F} a b(s u:state 64 F)p:code s=Yh ->YH0(Seq a b)=false ->excludes_site YH0 YGR a=true ->YH0 p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 block_index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcV8 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YH0 p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaJ(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcV7 Yf3 _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YcV7 Ymr _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcV7 YmX _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcV7 mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcV7 YCX _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHU d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YH0(proj2 block_index_workspace_checks)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QK4.
Module QFi.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH.
Import QDz Qc9 QeB Qa7 Qan Qab Qdg QaS Qdl QK4 QdD.
Theorem YcV9 {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_state_init)s ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists key bs,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YcV8 start u YOv M Base eq_refl Visit)as(key&Startup&_&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Yls(strlit "bs")80)YBc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists key,bs;split;[exact Startup|];split;[|exact Low];rewrite Gl,(Yar _ _(proj1 block_pointer_after_init) (YBc,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End QFi.
Module QI3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QFi QdD.
Theorem YcVA input ctxt s0 k st p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->reached Yeo st p u ->exists key bs,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcV9 start _ _ _ M(Yae _ _ _ D)E Run)as(key&bs&Key&Bs&Bound).
exists key,bs;split;[exact Key|split;[|exact Bound]].
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1(path_mapped _ _ _ _ M Site)) (proj2 block_pointer_after_init)To));exact Bs.
Qed.
End QI3.
Module QaO6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QFi QdD QI3 QBz QaKp.
Definition YcVB(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "klen" /\ f=strlit "rlp_encode_word")|_=>false end.
Definition YcVC f:=YM8 f&&negb(bool_decide(f=strlit "build_mpt_indexed" \/f=strlit "payload_header")).
Example index_row_after_init_checks:forallb(cut_entry Yd4 YcVB YcVC)(functions guestAst)=true/\
Yfc Yd4 YcVB YcVC QG.entry_call=true/\
Yfc Yd4 YcVB YcVC Yiu=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcVD input ctxt s0 k row:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yiu row ->exists key bs,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals row)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Seen;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct index_row_after_init_checks as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad Seen)as(q&st&Mark&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcVA input ctxt s0 k st Yiu row D Reach Sub)as(key&bs&K&B&Low).
destruct(YcHX start row Yiu M(Yae _ _ _ D)eq_refl Seen)as(actual&A&Here&_).
change(FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key))in K;rewrite A in K;injection K as<-.
exists actual,bs;auto.
Qed.
End QaO6.
Module QaO7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QFB QaY QeA Qfu QdI QaB Qi6.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Definition empty_digest_copy:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)].
Definition nonempty_root_hash:=match Yi guestFn_mpt_root with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:code s=Yh ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros C H Root Out Fit Eval;destruct(returned_decl _ _ _ _ _ _ _ Eval)as(v&last&Read&Tail& ->).
destruct(YcFR s v Read)as(m&old&Key&Cell& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-.
rewrite Root in Cell;injection Cell as<-.
set(entry:=set_var(strlit "root")(ValWord(n2w 0))s)in*.
assert(K:Ya entry(strlit "root")(n2w 0))by(unfold Ya,entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite K in Tail.
change(match evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry)with|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(nonempty_root_hash,z)end=(Some(panSem.Return ret),last))in Tail.
destruct(evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry))as[[r|]z]eqn:Done in Tail.
- injection Tail as -> <-.
destruct(YaD empty_digest_copy(panLang.Return(panLang.Const(n2w 0)))entry z ret eq_refl Done)as(u&Copy&End).
destruct(Yl7 u z(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
assert(D:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(QeA.copy_call_range entry u(Var Local(strlit "out")) (Var Global(strlit "empty_trie_root")) (panLang.Const(n2w 32))dst 32 C D eq_refl eq_refl Fit Copy)as Same.
split;[|intros a Away;apply Same;exact Away].
exact(Qi6.globals_check_sound _ YAP empty_digest_copy eq_refl entry u None C Copy).
- rewrite(evaluate_eqn(Seq _ _))in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate in Done.
destruct(evaluate(empty_digest_copy,entry))as[[r|]mid];[discriminate|rewrite(evaluate_eqn(panLang.Return _))in Done;cbn[evaluate_body eval]in Done;discriminate].
Qed.
End QaO7.
Module QaO8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QFB QaY QeA Qfu QdI QaB Qi6.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Import QaO7.
Definition empty_digest_copy:=QaO7.empty_digest_copy.
Definition nonempty_root_hash:=QaO7.nonempty_root_hash.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:code s=Yh ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof. exact(QaO7.empty_index_root_around s t handle dst ret). Qed.
Theorem YcVE {F}(s t:state 64 F)handle dst ret:code s=Yh ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros C H R O Fit Run;destruct(empty_index_root_around s t handle dst ret C H R O Fit Run)as(G&Frame).
split;[exact G|intros a Low;apply Frame;left;exact Low].
Qed.
End QaO8.
Module QaO9.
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
Definition Ym3 {F}(s:state 64 F)(hp:word 64):=if track then YcA s hp else True.
Lemma YcVF {F}(s t:state 64 F)(hp next:word 64):Ym3 s hp ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ym3 t next.
Proof.
unfold Ym3;destruct track;[apply Yqk|auto].
Qed.
End Frame.
End QaO9.
Module QaOA.
Import QaO9 Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM6 QaG Qw0 QaM4 QcE QaMA.
Lemma YcVG(track:bool) {F}(s t:state 64 F)h hp live kinds node offsets p ret hdr:Yd3 s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=Ydr(kinds node)) ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(p,s)=(ret,t) ->globals t=globals s ->YvQ(YcKR node offsets)(memory s)(memory t) ->(Ym3 track)t hdr.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&_)In Off Le Table E G W.
specialize(Above node In);pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Lim.
apply((YcVF track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply W;intros(i&Member&Eq);specialize(Off i Member).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Theorem YcVH(track:bool) {F}(s t:state 64 F)h hp live kinds br i child a rhs hdr:Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->eval s a=Some(ValWord(Qw0.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
(Ym3 track)t hdr.
Proof.
intros Pool In K I Le Table A R E.
destruct(Ybl _ _ _ _ E)as(_&G).
apply((YcVG track)s t h hp live kinds br[32+i*8] (panLang.Store a rhs)None hdr Pool In);[|exact Le|exact Table|exact E|exact G|].
- intros off[<-|[]];rewrite K;change(32+i*8+8<=176);lia.
- destruct(YbK s t a rhs _ _ A R E)as(_&_&Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End QaOA.
Module QaOB.
Import QaO9 Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QcE QaOA.
Theorem YcVI(track:bool) {F}(s t:state 64 F)h hp live kinds br v vl ptr size hdr:Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(YcDT(strlit "br")v vl,s)=(None,t) ->(Ym3 track)t hdr.
Proof.
intros Pool In Kind Br V L Low Table Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(Ya3 _ _ _ _ Run)as(u&A&B).
destruct(YcJ8 s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaP.YvQ(QaM6.YcKR br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
apply((YcVG track)s t h hp live kinds br[160;168] (YcDT(strlit "br")v vl)None hdr Pool In);try assumption.
intros off[<-|[<-|[]]];rewrite Kind;cbn;lia.
Qed.
Definition YcVJ {F} := @YcVI true F.
End QaOB.
Module QaOC.
Import QaO9 Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaOA QaOB QcE.
Theorem YcVK(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcDS lf k l v vl)s ->Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->Ye2 s h hp live kinds key len ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(YcDS lf k l v vl,s)=(None,t) ->(Ym3 track)t hdr.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Low Table Run.
destruct(YBG _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcDR extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yi guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
pose proof Pool as(out0&dst0&sec0&Hp0&_&_&Room0&_).
destruct(YTY start en(Yi guestFn_node_new_leaf)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite Hp0 in Ptr;injection Ptr as<-.
assert(Sc:YCu(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros q[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(YaAP en z hp ret(YP _ _(proj1 M)_ _ Enter)Hp0 Cap Sc Alloc)as(_&_&_&Gl&Away).
assert(Tz:(Ym3 track)z hdr).
{ apply((YcVF track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(YcKW start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcKb s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(YboE after key Bytes)as(i&I&Byte).
pose proof(YcDP after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->YhB kinds hp leaf_block n=kinds n).
{ intros n H;unfold YhB;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
exact((YcVH track)after u h(Yab hp(n2w 64))(fun x=>live x \/x=hp)(YhB kinds hp leaf_block)br i hp _(Var Local lf)hdr New(or_introl In) (eq_trans(Old br In)Kind)I Low Tz Addr Leaf Write).
Qed.
End QaOC.
Module QaOD.
Import QaO9 Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaOC QaOB QaMD QcE.
Lemma YcVL(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Y8M lf k l v vl)s ->Yd3 s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->lf<>strlit "br" ->lf<>k ->YcKe s h hp live kinds k l v vl ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Y8M lf k l v vl,s)=(None,t) ->(Ym3 track)t hdr.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf)Low Table Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold Y8M in Site,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yr8 _ _ _ _ G)in Run;exact((YcVI track)s t h hp live kinds br v vl ptr size hdr P In Kind Br V VL Low Table Run).
- rewrite(YnW _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ _ _ G))as Side.
eapply((YcVK track)start s t h hp live kinds br lf k l v vl key len ptr size hdr);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
Theorem YcVM(track:bool) {F}(start s t:state 64 F)h hp live kinds ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->Yd3 s h hp live kinds ->YcKe s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->YcKe s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
(Ym3 track)t hdr.
Proof.
intros M B At Pool First Second Low Table Run.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yh(strlit "node_new_branch")=Some([],(Yi guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(out&dst&sec&H0&_&_&Room&_).
destruct(YTY start en(Yi guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGn en z hp val(YP _ _(proj1 M)_ _ Enter)H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tz:(Ym3 track)z hdr).
{ apply((YcVF track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(YcKV start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=Y8M(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=Y8M(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaD one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaD two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yab hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=YhB kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,YhB;destruct(decide _);congruence).
assert(F1:YcKe entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply YcKg;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YcKe entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcKg;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
pose proof((YcVL track)start entry x h h0 live0 ks0 hp _ _ _ _ _ hdr M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 Low Tz A)as Tx.
destruct(YcKf start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 A)as(h1&live1&ks1&P1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YcKe x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcKg;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
pose proof((YcVL track)start x y h h1 live1 ks1 hp _ _ _ _ _ hdr M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Low Tx B2)as Ty.
destruct(YcKf start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 B2)as(h2&live2&ks2&P2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
exact Ty.
Qed.
End QaOD.
Module QaOE.
Import QaO9 Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaLR Qa7A QaLQ Qa7T Qfu QcE.
Theorem YcVN(track:bool) {F}(start s t:state 64 F)h hp live kinds nib len child ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_node_new_ext)s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YgI live child ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Yi guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->(Ym3 track)t hdr.
Proof.
intros M B Site Pool(Data&Low)Ni Ln Ch Valid Le Table Run.
pose proof Pool as(out&dst&sec&Hp&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YTY start s(Yi guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
assert(Sc:YCu(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAQ s t hp ret C Hp Cap Sc Run)as Fresh.
destruct Fresh as(_&_&_&Gl&Away).
apply((YcVF track)s t hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Away;left;lia].
Qed.
Definition YcVO {F} := @YcVN true F.
Theorem YcVP(track:bool) {F}(start s t:state 64 F)h hp live kinds x y z nib len child ret hdr:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib len ->YgI live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(call,s)=(Some(panSem.Return ret),t) ->(Ym3 track)t hdr.
Proof.
intros args call M B At Pool Buf Valid X Y Z Le Table E.
destruct(YcJ4 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:(Ym3 track)u hdr ->(Ym3 track)t hdr).
{ intro H;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E.
destruct(clock s=?0)eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _)in E;[discriminate|];injection E as<-;exact H. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yi guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
apply End;exact((YcVN track)start entry u h hp live kinds nib len child ret hdr M B Site Pool Buf N Len Ch Valid Le Table Run).
Qed.
Theorem YcVQ(track:bool) {F}(start s t:state 64 F)h hp live kinds nib pl child ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3u s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds nib pl ->YgI live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(Y3u,s)=(Some(panSem.Return ret),t) ->(Ym3 track)t hdr.
Proof.
intros M B At Pool Buf Valid X Y Z Le Table E.
let p:=eval hnf in Y3u in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->(Ym3 track)t hdr).
{ intro R;destruct(Yl7 s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exact Table. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8q s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
eapply((YcVP track)start s t h hp live kinds _ _ _ nib pl child ret hdr M B Side Pool Buf Valid X Y Z Le Table Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaOE.
Module QaOF.
Import QaO9 Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QCe QWH QRn QaMC QH2 QaB QaKQ QaMD QaME QaLS QaLR QcX QaMF QaOD QaOE QcE.
Theorem YcVR(track:bool) {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ6 s ->Yd3 s h hp live kinds ->Ye2 s h hp live kinds ek el ->Ye2 s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(YcJ6,s)=(Some(panSem.Return ret),t) ->(Ym3 track)t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 Low Table E.
let p:=eval hnf in YcJ6 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y3u,s)=(Some(panSem.Return ret),t))in E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yg4 _ _ _ P)as(oldp& ->);destruct(Yg4 _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcKe en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcKm s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcKe en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcKm s h hp live kinds rk rl pl Incoming B2)]]]]. }
pose proof((YcVM track)start en z h hp live kinds val hdr M B Enter Pool F1 F2 Low Table Run)as Tz.
destruct(YcKh start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&_&_&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
exact((YcVQ track)start after u h next more ks ek pl hp ret hdr M B Site Post(Keep ek pl(YcKl s h hp live kinds ek el pl Old B1)) (or_intror Live)X Y Z Low Tz End).
Qed.
End QaOF.
Module QaOG.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6I QjY QaMH QaOF QcE QCe QKM Qa6J QaL Qah.
Definition YcVS {F}(u:state 64 F)(parent key level len:word 64):=Ya u YbL parent/\Ya u(strlit "key")key/\Ya u(strlit "level")level/\Ya u(strlit "klen")len.
Theorem YcVT {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yh ->reached origin start YcDu s ->Yd3 s h hp live kinds ->YcA s hdr ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s YbL parent ->evaluate(YcDu,s)=(None,t) ->
(Ya t(strlit "res")node/\memory t=memory s/\globals t=globals s/\Yd3 t h hp live kinds/\YcA t hdr/\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->Ya s k w ->Ya t k w) \/
(w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(Ys3 true)u/\
Yd3 u h hp live kinds/\YcA u hdr/\Ya u(strlit "node")node/\
YcVS u parent key level len/\evaluate(Ys3 true,u)=(None,z) /\t=YcQ s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(YBG _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Enter&Run&_&Site&Arm& ->).
pose proof(YP _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(YPF(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(YIk _ _ _ _ _ _ _ E)as Tick.
assert(Call:QJ.entry_call s(strlit "common_prefix_length")Yb0t pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(Yb0u s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl& -> &Bsl&Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YVR s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&_).
assert(T:YcA u hdr).
{ apply(Yqk s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u YcDs=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,YcDs;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then(n2w 1:word 64)else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold YcDt in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(Yr8 _ _ _ _ Guard)in Arm.
assert(Nu:Ya u(strlit "node")node)by exact N.
rewrite(YOq _ _ _ _ _ Nu Arm);left.
split;[apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply YcI;[congruence|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(YnW _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|auto]]]].
Qed.
End QaOG.
Module QaOH.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe.
Definition ext_delete_arm:=match Y5O with If _ _(If _ arm _) =>arm|_=>panLang.Skip end.
Theorem YcVU {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yh ->reached origin start ext_delete_arm s ->Yd3 s h hp live kinds ->YcA s hdr ->Ya s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s YbL parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(Ya t(strlit "res")node/\Yd3 t h hp live kinds/\YcA t hdr/\
(forall k w,List.In k[strlit "go";strlit "top"] ->Ya s k w ->Ya t k w)) \/
(w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(Ys3 true)u/\
Yd3 u h hp live kinds/\YcA u hdr/\Ya u(strlit "node")node/\YcVS u parent key level len/\evaluate(Ys3 true,u)=(None,z)).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&z&Read&At1&R1& ->).
pose proof(Yzj s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by exact Nd.
destruct(Yyq _ _ _ _ _ _ _ _ At1 R1)as(v&mid&Read2&Site&Run& ->).
pose proof(Yzj a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
change(reached origin start YcDu en)in Site.
assert(S:Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl/\Ya en(strlit "node")node/\Ya en(strlit "key")key/\Ya en(strlit "level")level/\Ya en(strlit "klen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S&L&N&X&Y&Z).
destruct(YcVT start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R&_&_&P&T&Keep)|(Fit&u&last&A&P&T&N' &Cursor&Call&_)].
- left;split;[repeat(apply YcI;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w[<-|[<-|[]]]W;repeat(apply YcI;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last;auto 8].
Qed.
End QaOH.
Module QaOI.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QcE QPG QaOH Qqo Qyk.
Definition YcVV:=match Yi guestFn_node_hash with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YcVW {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->reached root start(Yi guestFn_node_hash)s ->Yd3 s h hp live kinds ->live node ->Ya s(strlit "node")node ->YcA s hdr ->
(forall u,reached root start YcVV u ->memory u(node+n2w 24)%w=Word(n2w 0) ->Ya u(strlit "node")node ->Yd3 u h hp live kinds ->YcA u hdr ->forall fin,evaluate(YcVV,u)=(Some(panSem.Return ret),fin) ->YcA fin hdr) ->evaluate(Yi guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->YcA t hdr.
Proof.
intros M At P In Nd T Cold E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yzj s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVV en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(YcA last hdr);apply(Cold en Next Cell);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact P|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;exact T.
Qed.
End QaOI.
Module QaOJ.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl.
Import Q4g QaN ProtectedGlobal Qa2 QaZ Qa8h QaG.
Definition publish_root_digest:=match YcVV with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YcVX {F}(s t:state 64 F)hdr node dst len ret:code s=Yh ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcA s hdr ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->ret=ValWord dst/\memory t(node+n2w 24)%w=Word dst/\YcA t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit T E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(YhL _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbK u v _(Var Local(strlit "h"))_ dst(Ybe u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybl _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yl7 v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
apply(Yqk s v hdr hdr T(N.le_refl _)).
- rewrite Gv;exact(YbI(strlit "bs")_(@Ybx F _ 6) (discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])eq_refl s u None C Hash).
- rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a S H;rewrite Away by(intro Eq;subst a;lia).
exact(Ybmp s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
End QaOJ.
Module QaOK.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QH2 QaO8 QaOI QPG Qyk QCe Qzl.
Definition YcVY {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,reached root start YcVV s ->Yd3 s h hp live kinds ->live node ->Ya s(strlit "node")node ->memory s(node+n2w 24)%w=Word(n2w 0) ->YcA s hdr ->evaluate(YcVV,s)=(Some(panSem.Return ret),t) ->YcA t hdr.
Theorem YcVZ {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->YcVY root start h hdr ->reached root start nonempty_root_hash s ->Yd3 s h hp live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcA s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->YcA t hdr.
Proof.
intros M Cold At Pool In R Out Low Fit T E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "node_hash")=Some([(strlit "node",One)],(Yi guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:YcA z hdr).
{ apply(YcVW root start en z h hp live kinds hdr node val M Enter Pool In N T);[intros u Hit Cell Nu Pu Tu fin X;exact(Cold u fin hp live kinds node val Hit Pu In Nu Cell Tu X)|exact Run]. }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaD copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(Yl7 u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
pose proof(QeA.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(Yqk after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qi6.globals_check_sound _ YAP call eq_refl after u None C Copy);reflexivity end.
Qed.
End QaOK.
Module QaOL.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL.
Definition allocate_root_digest:=match YcVV with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YcVa {F}(s t:state 64 F)hdr node hp ptr len ret:code s=Yh ->Yb5 s Yc9 Yc8 YG ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->YcA s hdr ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->YcA t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base T E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdU(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yo s p)in Gp;unfold Yo in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb5 en Yc9 Yc8 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc9));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc8));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
assert(Tab:YcA en hdr).
{ apply(Yqk s en hdr hdr T(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Glob,FLOOKUP_UPDATE;reflexivity|exact Dz|intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity]. }
destruct(YcVX en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yz);lia)Tab Tail)as(_&_&Fini);exact Fini.
Qed.
End QaOL.
Module QaOM.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qam Qmt QcX Qa8G Q5q Qda Qay QlM.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a& ->);destruct(Y _ eq_refl)as(b& ->);intros[= <- <-];exists a,b;auto.
Qed.
Theorem YcVb {F} (root:prog 64)(start s t:state 64 F)node ret:mapped start ->reached root start(Yi guestFn_node_rlp)s ->Ya s(strlit "node")node ->evaluate(Yi guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\
((memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s) \/exists en z rv,reached root start(Yi guestFn__node_rlp_fill)en/\Ya en(strlit "node")node/\
en=set_locals(locals en)(dec_clock s) /\memory en(node+n2w 8)%w=Word(n2w 0) /\
evaluate(Yi guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) /\
memory t=memory z/\globals t=globals z/\memaddrs t=memaddrs z).
Proof.
intros M At Nd E;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 8)%w)as[cached]eqn:Cell;pose proof(Yzj s node 8 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in*;destruct(Y5B entry last g early later ret eq_refl Run)as(w&G&More)end.
assert(K:Ya entry(strlit "cached")cached)by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Eq;injection G as<-.
2:{ destruct(return_pair_words entry last(Var Local(strlit "cached"))(Ykp 16)ret ltac:(intros v B;cbn[eval]in B;rewrite K in B;injection B as<-;eauto) (Yg4 entry _)More)as(a&b& -> & ->);exists a,b;split;[reflexivity|left;auto]. }
apply bool_decide_spec in Eq;subst cached.
lazymatch type of More with context[evaluate(Seq ?test(Seq ?call ?end_),_)]=>change(evaluate(Seq test(Seq call end_),entry)=(Some(panSem.Return ret),last))in More;destruct(YaD test _ entry last ret eq_refl More)as(u&Test&More2);assert(Same:u=entry)by(exact(YMP _ _ entry u C Test));subst u;destruct(YaD call end_ entry last ret eq_refl More2)as(mid&Fill&End)end.
destruct(YbE _ _ _ _ _ Fill Logic.I)as(args&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
cbn[extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yi guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Site with reached _ _(Seq ?test _)_=>assert(Skip:evaluate(test,entry)=(None,entry))by(rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity)end.
assert(Path:reached root start(Yi guestFn__node_rlp_fill)(set_locals ls(dec_clock entry))).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Skip]|apply seq_right_run;exact Test]|apply seq_left_run]|].
apply called_run with(rt:=sh);exists[ValWord node];split;[cbn[extra.OPT_MMAP eval];rewrite N;reflexivity|];split;[exact Look|exact(YkH _ _ _ _ Fill)]. }
unfold lookup_code in Look;change(code entry)with(code s)in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct(return_pair_words _ last(Ykp 8)(Ykp 16)ret(Yg4 _ _)(Yg4 _ _)End)as(a&b& -> & ->).
exists a,b;split;[reflexivity|right];eexists _,z,rv;split;[exact Path|];repeat first[exact Body|exact Cell|split|reflexivity].
Qed.
End QaOM.
Module QaON.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2.
Definition YcVc {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,reached root start(Yi guestFn_node_rlp)s ->Yd3 s h hp live kinds ->live node ->Ya s(strlit "node")node ->YcA s hdr ->evaluate(Yi guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yo t next/\
w2n hdr<=w2n next/\w2n next<=w2n Yz/\Yb5 t Yc9 Yc8 YG/\YcA t hdr.
Theorem YcVd {F} (root:prog 64)(start:state 64 F)h hdr:mapped start ->w2n hdr<=w2n h ->YcVc root start h hdr ->YcVY root start h hdr.
Proof.
intros M Low Enc s t hp live kinds node ret At Pool In Nd Cell T E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "node_rlp")=Some([(strlit "node",One)],(Yi guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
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
exact(YcVa after last hdr node next ptr len ret(YP _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End QaON.
Module QaOO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 QgW Qan Qge QaKr Qay QaB QRm Qgs QBz QaKt Qds.
Definition index_root_tail:=match YcHb with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
End QaOO.
Module QaOP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE Qi3.
Definition YcVe(p:prog 64):=match p with Dec k One(panLang.Load One _)_=>bool_decide(k=strlit "cached")|_=>false end.
Lemma YcVf:forallb(YaG YcVe YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcVg:forallb(YaG YcVe Qi3.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcVh {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site YcVe YJx a=true ->YcVe p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ YcVf _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YcVi {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YcVe p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u) /\Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YcVh Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcVh Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcVh YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwo entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
split;[|exact(Y7u entry a b c M Base Mem Sha Sponge p u T3)].
refine(Ynf YEk c(w2n YG)Cc _ YcVe YcVg Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaOP.
Module QaOQ.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qam Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON.
Definition YcVj {F}(s:state 64 F)hdr:=exists hp,Yo s hp/\w2n hdr<=w2n hp/\w2n hp<=w2n Yz/\
Yb5 s Yc9 Yc8 YG/\YcA s hdr.
Lemma YcVk {F}(s t:state 64 F)hdr:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->YcVj s hdr ->YcVj t hdr.
Proof.
intros Mem Gl Dom(hp&Hp&Low&Fit&Scr&Tab);exists hp;split;[unfold Yo;rewrite Gl;exact Hp|split;[exact Low|split;[exact Fit|split]]].
- unfold Yb5 in*;rewrite Gl;exact Scr.
- apply(Yqk s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
Qed.
Theorem YcVl {F} (root:prog 64)(start:state 64 F)h hdr:mapped start ->w2n hdr<=w2n h ->
(forall s hp live kinds,reached root start(Yi guestFn_node_rlp)s ->Yd3 s h hp live kinds ->w2n hp<=w2n Yz/\Yb5 s Yc9 Yc8 YG) ->
(forall en z hp live kinds node rv,reached root start(Yi guestFn__node_rlp_fill)en ->Yd3 en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->YcVj en hdr ->evaluate(Yi guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->YcVj z hdr) ->YcVc root start h hdr.
Proof.
intros M Low Init Fill s t hp live kinds node ret At Pool In Nd T E.
destruct(YcVb root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
assert(Initial:YcVj s hdr).
{ destruct(Init s hp live kinds At Pool)as(Cap&Scratch);destruct Pool as(o&d&sec&Hp&_&_&Floor&_).
exists hp;repeat first[assumption|split|lia]. }
assert(Result:YcVj t hdr).
{ destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- exact(YcVk s t hdr Mem Gl Dom Initial).
- apply(YcVk z t hdr Mem Gl Dom);apply(Fill en z hp live kinds node rv Ent);[rewrite Same;exact Pool|exact In|exact N|exact Miss|rewrite Same;exact Initial|exact Run]. }
destruct Result as(next&Facts);exists ptr,len,next;auto.
Qed.
End QaOQ.
Module QaOR.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOK QRR QPG Qyk.
Theorem YcVm {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->YcVY origin start h hdr ->reached origin start(Yi guestFn_mpt_root)s ->YcJj s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcA s hdr ->evaluate(Yi guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YcA t hdr.
Proof.
intros M Cold At(hp&out&scratch&root&sec&live&kinds&Hp&Hs&K&Room&Lo&Kl&High& (Cell&Secure) &Blocks&Graph&Valid&Paths&Height)H O Low Fit T E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(YcVE s t h dst ret C H Cell O Fit E)as(G&Before).
apply(Yqk s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
assert(Pool:Yd3 s h hp live kinds)by(exists out,scratch,sec;repeat first[assumption|split]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFR s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(YnW _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YcVZ origin start en last h hp live kinds hdr root dst ret M Cold Next Pool In R O Low Fit T Run).
Qed.
End QaOR.
Module QaOS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaw Qam QgG QaNx QEi Qml Qad QaKr Qrr QcE Qae QbH QQ QJ QbB QZ QaZ QdA Qfu QaS Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import QaOO QaO8 QaKt QBz QaY QlM Qay QaB QaL QaP Qi6.
Local Opaque evaluate Yh.
Theorem YcVn {F}(s t:state 64 F)mark dst ret:mapped s ->Yo s mark ->w2n mark<=w2n Yz ->Ya s(strlit "n")(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yo t mark/\(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n mark ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M Hp Cap Zero Dest Fit Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(av&pc&ls&rt&v&z&last&_&Look&Get&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)YOL Look)as ->.
destruct(Yl7(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark v Hp Get)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs&b&ps&sh&h&fin&end_& [= <-] &L&New&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFN inside fin mark _ _ h(proj1 M)Hp Cap R S New)as((-> &Room&Limit&G&Keep) &Handle).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq Yu4 index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
assert(I:Ya head(strlit "i")(n2w 0))by reflexivity.
assert(N:Ya head(strlit "n")(n2w 0))by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Zero).
assert(Skip:evaluate(Yu4,head)=(None,head)).
{ change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yiu,head)=(None,head)).
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite I,N;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate,Skip in Phase.
destruct(YaD(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ head final ret eq_refl Phase)as(after&Root&Rest).
assert(Mh:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Dh:Ya head(strlit "out")dst)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Dest).
destruct(YbE _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(C:code head=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 M)).
assert(Decl:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yi guestFn_mpt_root,One)))by(vm_compute;reflexivity).
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(root_entry:=st)in*end.
destruct(YcVE root_entry mid mark dst value C eq_refl(proj1 Handle)eq_refl Fit Call)as(Gl&Before).
destruct(YaD(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ final ret eq_refl Rest)as(released&Release&End).
assert(Mark:Ya(set_locals(locals head)mid)(strlit "mark")mark)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVL(set_locals(locals head)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Yl7 released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(FLOOKUP(globals released)(strlit "heap_ptr")=Some(ValWord mark));rewrite Gr,FLOOKUP_UPDATE;reflexivity|split].
- intros k Ne;change(FLOOKUP(globals released)k=FLOOKUP(globals s)k);rewrite Gr,FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=k))eqn:SameKey;[congruence|].
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k);rewrite Gl;change(FLOOKUP(globals fin)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE,SameKey;reflexivity.
- intros a Old Low;change(memory released a=memory s a);rewrite Mem;change(memory mid a=memory s a);rewrite Before by exact Low;apply Keep;left;lia.
Qed.
End QaOS.
Module QaOT.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOK QRR QPG Qyk QaOR QaOS Qda QlM Qay QaOO Qam QaKt QBz.
Theorem YcVo {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->YcVY origin start h hdr ->reached origin start index_root_tail s ->YcJj s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcA s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->YcA t hdr.
Proof.
intros M Cold At Graph Mh Dh Mark Low Fit T E.
destruct(YaD(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YbE _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yi guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yi guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkH _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YcVm origin start _ mid h hdr dst value M Cold Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(YaD(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVL(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Yl7 released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(Yqk(set_locals(locals s)mid)released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End QaOT.
Module QaOU.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qam Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT QRR QfZ Qaa.
Definition YcVp {F}(start:state 64 F)h hdr(en:state 64 F):=forall z hp live kinds node rv,reached QG.entry_call start(Yi guestFn__node_rlp_fill)en ->Yd3 en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->YcVj en hdr ->evaluate(Yi guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->YcVj z hdr.
Theorem YcVq {F}(start s t:state 64 F)h hdr dst mark ret lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
(forall en,lower<=clock en ->YcVp start h hdr en) ->reached QG.entry_call start index_root_tail s ->YcJj s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->YcA s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcA t hdr.
Proof.
intros M Base Low Fill At Graph H O Mark D Fit T E Time.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(YcVo index_root_tail s s t h hdr dst mark ret Ms);try assumption;[|apply reached_root].
apply(YcVd index_root_tail s h hdr Ms Low).
apply(YcVl index_root_tail s h hdr Ms Low).
- intros u hp live kinds P(o&d&sec&Ptr&Rest).
destruct(YcVi start u(Yi guestFn_node_rlp)M Base eq_refl(Yn _ _ _ _ _ _ At P))as((next&Hp&_&Cap) &Scr).
rewrite Ptr in Hp;injection Hp as<-;auto.
- intros en z hp live kinds node rv Site Pool Member N Miss Layout Run.
pose proof(Ywm _ _ _ _ Site)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Fill en ltac:(lia)z hp live kinds node rv(Yn _ _ _ _ _ _ At Site)Pool Member N Miss Layout Run).
Qed.
End QaOU.
Module QaOV.
Import alignment.
Import QZ Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QZo.
Import QaLa QaLb QaLc QC6 Qak.
Import asm.
Import QaLd Qyk QVf Qdr QzY QWH QaLe Qw0 Qc5 QaLf QaX Qbw Q5q QaLg QaLV QjY QaLh QaLi QH2 Q3M QaP Qa7A QaLj QaLk Qzl QaL4 QaL3 QaLl QS9 QaLm QaLn QaLo QZo QO3 Qoi QaKz QF1 QaJC QRR QaKq QaS Qfu.
Theorem YcVr {F}(s t:state 64 F)h dst w ret:code s=Yh ->YcJj s h ->YaJ(w2n dst+16)(globals s) ->FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(Y2C,s)=(Some(panSem.Return ret),t) ->YcJj t h.
Proof.
intros C(hp&out&d&root&sec&live&kinds&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Blocks&Graph&Valid&Paths&AboveKeys)
(hp2&P2&_&Hi)Dst D W E;rewrite Ptr in P2;injection P2 as<-;rewrite Dst in Key;injection Key as<-.
pose proof(w2n_lt hp)as Limit;destruct(YbDn s t dst w ret C D W ltac:(lia)E)as(k&B&_&G&Outside).
destruct(YcJm s t(w2n h+16)(w2n hp)kinds live Y2C(Some(panSem.Return ret))ltac:(lia)Blocks NodeLow Paths AboveKeys E ltac:(intros a La;apply Outside;right;lia))as(New&AboveNew).
exists hp,out,dst,root,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(Y80 h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yq by lia;lia]|split;[exact Blocks|split;[|exact(conj Valid(conj New AboveNew))]]].
eapply(holds_local(YlK kinds live));[|exact Graph].
intros a(n&In&Edge);pose proof(proj1 Blocks n In)as Fit;pose proof(NodeLow n In)as Above.
destruct(YcI0(kinds n)n a ltac:(lia)Edge)as(Lo&_);apply Outside;right;lia.
Qed.
End QaOV.
Module QaOW.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QZo QaKw QaKv QaKu QbJ QRR QaOV.
Lemma YcVs {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yiu row ->Ya row(strlit "m")h ->Ya row(strlit "i")i ->YcJj row h ->follows_route[binding_tail;seq_first]Yiu row indexed_set_call st ->Ya st(strlit "m")h/\YcJj st h.
Proof.
intros M B Seen H Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
pose proof(YP _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcHX start row Yiu M B eq_refl Seen)as(dst&_&Key&Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(YcVr entry z h dst i val C Own Floor Key D W Run)].
Qed.
End QaOW.
Module QaOX.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):YcA s hp ->w2n hp<=w2n next ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YcA t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as<-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst Yh evaluate.
Theorem YcVt input ctxt s0 k row st hdr i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yiu row ->Ya row(strlit "i")i ->YcA row hdr ->follows_route[binding_tail;seq_first]Yiu row indexed_set_call st ->YcA st hdr.
Proof.
intros D start Seen Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcVD input ctxt s0 k row D Seen)as(dst&bs&Key&Bs&Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDn entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia)Run)as(n&Limit&_&G&Mem).
apply(block_table_storage_frame row _ hdr hdr bs Own(N.le_refl _)Bs).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals row)(strlit "bs"));rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a High _;apply Mem;right;lia.
Qed.
End QaOX.
Module QaOY.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QZo QaKx Qzl QaKz QaL0 QRR QaLp QaLn.
Import alignment.
Import Q1H QS9 Q3M QIs QaKr QBz Qa6R QaLq QaKt QaKs QaKk.
Lemma YcVu {F}(s:state 64 F)h k a b c d ls rt:code s=Yh ->Ya s k h ->QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->Ya(set_locals ls(dec_clock s))(strlit "m")h.
Proof.
intros C H(vs&Args&Look&_);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yb1b in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaOY.
Module QaOZ.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Q0C QaLt QaKy QcE.
Lemma YcVv {F}(s t:state 64 F)hdr:mapped s ->Ya s(strlit "root")(n2w 0) ->YcA s hdr ->evaluate(YBy,s)=(None,t) ->YcA t hdr/\Ya t(strlit "root")(n2w 0).
Proof.
intros M Old Table E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)Y5k=Some vs)in Args;unfold Y5k in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(proj1 M),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcJv entry z v(proj1 M)N Run)as(-> &Mem&G).
split;[|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
apply(Yqk s _ hdr hdr Table(N.le_refl _)).
- exact(G(strlit "bs")ltac:(discriminate)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma YcVw {F}(s t:state 64 F)hdr handle newroot ret:Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->w2n hdr<=w2n handle ->YcA s hdr ->evaluate(YcHs,s)=(Some(panSem.Return ret),t) ->YcA t hdr.
Proof.
intros H R Low Table E;destruct(YcHt s t handle newroot ret H R E)as(G&_&Mem).
apply(Yqk s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;rewrite Mem;destruct(decide(a=handle));[subst a;lia|reflexivity].
Qed.
End QaOZ.
Module QaOa.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QcE QaS.
Theorem YcVx {F}(s t:state 64 F)hdr dst args:code s=Yh ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")args,s)=(None,t) ->exists r,Ya t dst r/\YcA t hdr.
Proof.
intros C(hp&Ptr&Floor&Cap)Table E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(D:FLOOKUP Yh(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with S:One=shape_of ?val|- _=>let w:=fresh "word" in destruct(Yfh val(eq_sym S))as(w& ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
destruct(YaAP entry z hp v C Ptr Cap ltac:(intros k In;destruct(Sc k In)as[w H];exists(Word w);exact H)Leaf)as(-> &_&_&G&Mem).
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
apply(Yqk s _ hdr hdr Table(N.le_refl _)).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Leaf)).
- intros a _ Bound;apply Mem;left;lia.
Qed.
End QaOa.
Module QaOb.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLy QaLv QRR Q6q QcE QaS QaOa.
Definition YcVy {F}(t:state 64 F)h:=exists r,Ya t(strlit "result")r/\YcA t h/\inactive(strlit "go")t.
Lemma YcVz {F}(s t:state 64 F)h r:code s=Yh ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r ->YcA s h ->inactive(strlit "go")s ->evaluate(YZF,s)=(None,t) ->YcVy t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya3 _ _ _ _ E)as(u&Write&Rotate).
unfold Y4J in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yr8 _ _ _ _ G)in Write;rewrite(YOq _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(Yf7 no_reads(@Yhb F)Ybtk eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybi(strlit "result")Ybtk eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[apply(Yqk en t h h Ready(N.le_refl _));[rewrite(f_equal snd Obs:globals t=globals en);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Rotate))|intros;rewrite(f_equal fst Obs:memory t=memory en);reflexivity]|].
unfold inactive,Ya;rewrite(Ybi(strlit "go")Ybtk eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition YcW0 {F}(start:state 64 F)h p:=forall s t,reached QG.entry_call start p s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YaJ(w2n h)(globals s) ->YcA s h ->evaluate(p,s)=(None,t) ->YcVy t h.
Lemma YcW1 {F}(start:state 64 F)h k sh e p:k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->YcW0 start h p ->YcW0 start h(Dec k sh e p).
Proof.
intros N S G R Next s t At Node Slot Credit Own E;destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Credit Own Run)as(r&Res&Ready&Off).
exists r;split;[now apply YcI|split;[exact Ready|apply YcI;assumption]].
Qed.
Theorem YcW2 {F}(start:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->YcW0 start h Yec.
Proof.
intros M B;unfold Yec,outer_step;cbn[first_loop Yi guestFn__mpt_insert_node body].
do 4(apply YcW1;[discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Credit Own E;destruct(Ya3 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya3 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yr8 _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
destruct(YcVx en last h(strlit "r")_(YP _ _(proj1 M)_ _ Leaf)Credit Own Choice)as(r&R&Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(YcVz last t h r);[rewrite Code;exact(YP _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybi(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybi(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaOb.
Module QaOc.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Qa6S Qds Qua QaY Qfu QZo QaLy QaLz Q6q QaOb QcE QaS.
Lemma YcW3 {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Ye3 Yec)s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YaJ(w2n h)(globals s) ->YcA s h ->evaluate(While Ye3 Yec,s)=(None,t) ->YcVy t h.
Proof.
intros M B At Nd Slot Go Credit Own E;assert(G:eval s Ye3=Some(ValWord(n2w 1)))by(cbn[Ye3 Yyf eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yec,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfT Yec eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Yec(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcW2 start h M B(dec_clock s)u Site Nd Slot Credit Own Row)as(r&R&Ready&Off).
assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem YcW4 {F}(start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__mpt_insert_node)s ->Ya s(strlit "node")(n2w 0) ->YaJ(w2n h)(globals s) ->YcA s h ->evaluate(Yi guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\YcA t h.
Proof.
intros M B At Nd Credit Own Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1f,Yb1e in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1d in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Ye3 Yec,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfT(While Ye3 Yec)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
destruct(YcW3 start entry u h M B Site N ltac:(reflexivity)ltac:(reflexivity)Credit Own Loop)as(r&R&Ready&Off).
destruct(Yl7 u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaOc.
Module QaOd.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Q0C QaKy QZo QaLu Q6q QaLv QaLq QaLy QaM0 QaOc QcE QaS.
Lemma YcW5 {F}(start s t:state 64 F)hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yx4 s ->Ya s(strlit "root")(n2w 0) ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->evaluate(Yx4,s)=(None,t) ->exists r,Ya t(strlit "root")r/\YcA t hdr.
Proof.
intros M B Site Old Credit Table E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
assert(D:FLOOKUP Yh(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yi guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "root")))with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)eqn:?;try discriminate Args end;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Site),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcW4 start entry z hdr v M B Visit N Credit Table Run)as(r& -> &Kept).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Kept].
Qed.
End QaOd.
Module QaOe.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QZo QaKx Qzl QaKz QaL0 QRR QaLp QaLn.
Import alignment.
Import Q1H QS9 Q3M QIs QaKq QaLq QcE QaS Qc9 Qag Qa7.
Local Opaque guestAst Yh evaluate.
Theorem YcW6 {F}(start st before:state 64 F)handle(hdr:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->YaJ(w2n hdr)(globals st) ->child_run setter_body st Y2n before ->YaJ(w2n hdr)(globals before).
Proof.
intros M B Site Hm(hp&Hp&Floor&Bound)Edge.
destruct(YcEc start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcDo entry z hp n val C Hp Lim En Fit Exec)as(hashed&Room&Ret&_).
destruct Ret as(_&Next&Cap&_).
eexists;split;[exact Next|split;[|exact Cap]].
change(w2n hdr<=w2n(Yab hp(n2w(2*key_words hashed n))));lia.
Qed.
End QaOe.
Module QaOf.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QdD QM0 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Q0C QaKy.
Import QZo Q6q QaLq QaLu QaM1 QaOZ QaOd QcE QaS QaOe QGO QaKq QJt QaKx QO3 Qab QaY QaN QaB QFB.
Lemma YcW7 {F}(start s t:state 64 F)hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YHP s ->Ya s(strlit "root")(n2w 0) ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->evaluate(YHP,s)=(None,t) ->exists r,Ya t(strlit "root")r/\YcA t hdr.
Proof.
intros M B Site Root Credit Table E.
let g:=eval hnf in YHP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBy Yx4,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YBy Yx4)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YBy Yx4 s w G))as At.
destruct(negb _)eqn:Side.
- destruct(YcVv s t hdr(path_mapped _ _ _ _ M At)Root Table E)as(Keep&Key);exists(n2w 0);auto.
- exact(YcW5 start s t hdr M B At Root Credit Table E).
Qed.
End QaOf.
Module QaOg.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ QaKU.
Theorem YcW8 {F}(s t:state 64 F)hp ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists out dst,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n out+40<=w2n dst.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcEk YcEl _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcEl hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaD YcEn _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ysx u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yab out(n2w 40))in*.
assert(Hb:Yo b after_hash)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaD YcEo _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ysx b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEm=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbI k _(Ybx k 6)_ Q z t _ Cz End). }
exists out,after_hash;split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|exact Room]].
Qed.
End QaOg.
Module QaOh.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK QdD QGO Qan Qcd QfE QCh Qld Qqp QaKo QaKp QaOg Qam QBz.
Theorem YcW9 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcHV p=true ->reached QG.entry_call start p u ->exists out key,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcHW Yf3 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YcHW Ymr _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcHW YmX _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcHW mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcHW YCX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(YQ _ _ _ _ Mpt Md)as Me.
destruct(YbE _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&rt&v&fin&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_init")=Some([],(Yi guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Md)Fn L)as ->.
destruct(YcW8(set_locals ls(dec_clock d))fin hp v(proj1 Md)Ptr Hi Run)as(out&key&Hash&Key&Low).
destruct mpt_scratch_checks as(Ch&Sh&_);destruct mpt_index_checks as(Ck&Sk&_).
exists out,key;split;[rewrite(proj2(Yal _ _ Ch _ _ _ _(proj1 Me)Sh T5));exact Hash|split;[rewrite(proj2(Yal _ _ Ck _ _ _ _(proj1 Me)Sk T5));exact Key|exact Low]].
Qed.
End QaOh.
Module QaOi.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QaO6 QaOh.
Definition YcWA {F}(s:state 64 F):=exists out bs,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs.
Local Opaque guestAst Yh evaluate.
Theorem YcWB input ctxt s0 k row st i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yiu row ->Ya row(strlit "i")i ->follows_route[binding_tail;seq_first]Yiu row indexed_set_call st ->YcWA st.
Proof.
intros D start Seen Ix(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcW9(set_clock k s0)row Yiu M(Yae _ _ _ D)eq_refl Seen)as(out&scratch&Hash&K0&Range).
pose proof(YP _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcVD input ctxt s0 k row D Seen)as(dst&bs&Key&Bs&Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDn entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia)Run)as(n&Limit&_&G&Mem).
rewrite Key in K0;injection K0 as<-.
exists out,bs;change(FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs);rewrite G;split;[exact Hash|split;[exact Bs|lia]].
Qed.
End QaOi.
Module QaOj.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QZo QaKx Qzl QaKz QaL0 QRR QaLp QaLn.
Import alignment.
Import Q1H QS9 Q3M QIs QaKq QaLq QcE QaS Qc9 Qag Qa7.
Local Opaque guestAst Yh evaluate.
Import QaOX QaOi QL4 Qan QMd QfH QeA.
Theorem YcWC {F}(start st before:state 64 F)handle hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->YcWA st ->YaJ(w2n hdr)(globals st) ->YcA st hdr ->child_run setter_body st Y2n before ->YcA before hdr.
Proof.
intros M B Site Hm(out&bs&Hash&Bs&OutSpan) (hp&Hp&Floor&Bound)Table Edge.
destruct(YcEc start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcEx start st setter_body M B eq_refl Site)as(Layout&_).
assert(Base:w2n YG<=w2n bs).
{ destruct Table as(b&tab&G&_&Below&_);rewrite Bs in G;injection G as<-;exact Below. }
apply(block_table_storage_frame st _ hdr hdr bs Table(N.le_refl _)Bs).
- assert(Q:keeps_key(strlit "bs")Ydm(Yi guestFn_mpt_nibble_key)=true)by(vm_compute;reflexivity).
exact(Yar _ _(proj1 block_pointer_after_init) (_,entry)C Q _ _ Exec).
- exact(proj1(evaluate_invariants _ _ _ _ Exec)).
- intros a Above Low;set(frame:=YiE a(memory st a)).
refine(YcF0 entry z hp n val Yc9 Yc8 YG out frame C Hp Lim En Fit Layout Hash _ _ _ eq_refl Exec).
+pose proof(w2n_lt bs);lia.
+intros x ->;lia.
+destruct Layout as(_&_&_&_&StateEnd&PadEnd);unfold Yx3;repeat split;intros x -> (Overlap&_);lia.
Qed.
End QaOj.
Module QaOk.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QaKp QaKs QaKk QaKu.
Import QO3 QaKv QaAC QaY QaB QaN QU1 Qa6R Qay Qam QaKx QZo QaL0 Q0C QaKz Qzl QRR QaLq Q1H QS9.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\
Ygy out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec/\Yke(w2n hp)live kinds/\holds(YlK kinds live)(memory s) /\YgI live root/\Yvs s(w2n hp)live kinds/\Ywk s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcHs,s)=(Some(panSem.Return ret),t) ->YcJj t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcHt s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcJm s t(w2n h+16)(w2n hp)kinds live YcHs(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(YlK kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcI0(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.
Import QaOj QaOi QaOf QaOe QaOZ QcE QaS.
End QaOk.
Module QaOl.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1.
Definition indexed_set_call:=match Yiu with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark Yiu indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaKt QaOY Qgs QaOX QcE Qab Qaj QG QaS Qav QGO QaKk.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import QaOf Qda Qay Qa6R Qam QaOk QaOi QaOW QRR Q6q QaKv Qa0 QbJ.
Local Opaque guestAst Yh evaluate.
End QaOl.
Module QaOm.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QbJ QaOX QaKv QcE.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import Qds QaOl QaOk Q6q QRR.
Definition YcWD {F}(s:state 64 F)hdr h:=YcJj s h/\YcA s hdr/\Ya s(strlit "m")h.
End QaOm.
Module QaOn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 QgW Qan Qge QaKr Qay QaB QRm Qgs QBz QaKt Qds.
Definition index_root_tail:=match YcHb with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Import QaM2 QaOW QaOm QaOk QRR QaKq.
End QaOn.
Module QaOo.
Import QaO9 Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QPG QaLz QaM7 Q6q.
Lemma stored_delete_arm {F}(s t:state 64 F)h node:code s=Yh ->Ya s(strlit "node")node ->path_returned_root s h node ->evaluate(YcKJ,s)=(None,t) ->exists r,Ya t(strlit "res")r/\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(Yf7 YaEx(@YPF F)YcKJ eq_refl s t None C E)as Obs.
pose proof(YcK9 s t h node YcKJ None Own E(f_equal fst Obs)(f_equal snd Obs))as Ready.
destruct(YcKL s t node C N E)as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply Y59 in Ready as(hp&live&ks&Pool&_);apply Y59;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Import QcE QaZ QZ Qzl.
Lemma YcWE(track:bool) {F}(s t:state 64 F)hdr h node:code s=Yh ->path_returned_root s h node ->node<>n2w 0 ->Ya s(strlit "node")node ->w2n hdr<=w2n h ->(Ym3 track)s hdr ->evaluate(YXX,s)=(None,t) ->(Ym3 track)t hdr.
Proof.
intros C(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Lo&Idx&Above&Sec&Blocks&Graph& [Z|In] &_)Nz N Low Table E;[contradiction|].
destruct(Ybi5 s t node C N E)as(G&W).
destruct(Ybi3 s t node C N E)as(Loc&Away).
pose proof(proj1 Blocks node In)as Fit;assert(Span:32<=Ydr(kinds node))by(destruct(kinds node);cbn;lia).
pose proof(w2n_lt hp)as Limit;specialize(Above node In).
apply((YcVF track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Definition YcWF {F} := @YcWE true F.
Theorem YcWG {F}(s t:state 64 F)h node hdr:code s=Yh ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->Ya s(strlit "top")(n2w 0) ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(Yi8,s)=(None,t) ->exists r,Ya t(strlit "res")r/\YcA t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top Low Table E;destruct(Ya3 _ _ _ _ E)as(mid&Reset&Choice).
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ne:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node(n2w 0)Ne)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(YnW _ _ _ _ G)in Choice.
destruct(Yyq _ _ _ _ _ _ _ _(reached_root _ _)Choice)as(val&z&Read&_&Run& ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1))by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite<-Tag;destruct(memory s node);reflexivity).
pose proof(Yzj entry node 0(n2w 1)val Ne Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya3 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGJ en x(n2w 1)C K Reject)as(_& ->).
destruct(Ya3 _ _ _ _ Rest)as(u&W&Arm).
assert(Nn:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(YcKT en u h node C Own Nz Nn W)as(Post&Mem&Loc).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nn).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yr8 _ _ _ _ Test)in Arm.
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm)as(r&R&Ready).
pose proof(YcWF en u hdr h node C Own Nz Nn Low Table W)as Tu.
pose proof(Yf7 YaEx(@YPF F)YcKJ eq_refl u z None Cu Arm)as Obs.
assert(Tz:YcA z hdr).
{ apply(Yqk u z hdr hdr Tu(N.le_refl _));[rewrite(f_equal snd Obs:globals z=globals u);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Arm))|intros;rewrite(f_equal fst Obs:memory z=memory u);reflexivity]. }
exists r;split;[apply YcI;[discriminate|exact R]|split;[exact Tz|split]].
- apply YcI;[discriminate|]. unfold Ya;rewrite(Ybi(strlit "go")YcKJ eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply YcI;[discriminate|]. unfold Ya;rewrite(Ybi(strlit "top")YcKJ eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End QaOo.
Module QaOp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qcl QaT QcP QaM QHP Qao QqT Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD QrF QL3 QMb QMx Qt9 Qau QfT QLy Qub QbH QvU QMz QII QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qah Qa1 Qlb Qec QcX QMW QaKW QbJ Qir QF2 QGt QaKb Qch QM9 QaY Qfu.
Import Qa2 QPV QaFm Qa6G Qa6H Qlf QlR QcD Q0C QaLt QaKy QZo.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qay Qam QaLr QaLs Qaw QaB QaM8 Q6q QPG QaLq QaLu QaMH QRR QaLv QjY QWH QzY QS9 QaOo QcE.
Lemma YcWH {F}(s mid:state 64 F)h node hdr:code s=Yh ->w2n hdr<=w2n h ->YcA s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(While Ye3 Yi8,delete_start s)=(None,mid) ->exists r,Ya mid(strlit "res")r/\YcA mid hdr/\eval mid YiT=Some(ValWord(n2w 0)).
Proof.
intros C Low Table Own Nz Tag N Run;set(entry:=delete_start s)in*.
assert(Top:Ya entry YbL(n2w 0))by reflexivity.
assert(Node:Ya(dec_clock entry)(strlit "node")node)by(unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry Ye3=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(Yi8,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfT Yi8 eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- destruct(YcWG(dec_clock entry)u h node hdr C Own Nz Tag Node Top Low Table Row)as(r&R&Ready&Off&Stack).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u Ye3=Some(ValWord(n2w 0)))by(cbn[Ye3 Yyf eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as<-;exists r;split;[exact R|split;[exact Ready|cbn[YiT Yyf eval];rewrite Stack;reflexivity]].
Qed.
Theorem YcWI {F}(s t:state 64 F)h node hdr ret:code s=Yh ->w2n hdr<=w2n h ->YcA s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Yi guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\YcA t hdr.
Proof.
intros C Low Table Own Nz Tag Nd E;do 3(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Next& ->);injection Read as<-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Ye3 Yi8)(Seq(While YiT Yp8)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Ye3 Yi8,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfT(While Ye3 Yi8)eq_refl _ _ _ D)).
- destruct(YcWH s u h node hdr C Low Table Own Nz Tag Nd D)as(r&Res&Ready&Off).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(Yl7 u _(Var Local(strlit "res"))r ret Res E)as(-> & ->);exists r;auto.
Qed.
Theorem YcWJ {F}(s t:state 64 F)h node hdr ret:code s=Yh ->w2n hdr<=w2n h ->YcA s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Y5l,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\YcA t hdr.
Proof.
intros C Low Table Own Nz Tag Node E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&Mark&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&Body& ->);injection Read as<-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;destruct(Ydv a b caller end_ ret ltac:(intros x y v R;destruct(YcJr _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcJr _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn[OPT_MMAP eval]in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "_mpt_delete_node_body")=Some(YNH,(Yi guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yh)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcWI entry finish h node hdr rv C Low Table Own Nz Tag N Inner)as(r& -> &Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaD a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yh)by(change(code finish=Yh);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcJs done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yl7 u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
exists r;split;[reflexivity|change(YcA u hdr)].
apply(Yqk done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
Theorem YcWK {F}(start s t:state 64 F)h node hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBy s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXL s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->w2n hdr<=w2n h ->YcA s hdr ->evaluate(YBy,s)=(None,t) ->YcA t hdr.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;assert(Own:path_returned_root s h node).
{ destruct(YcJz s h Forest)as(k&len&_&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&GLo&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &_);rewrite Cell in R;injection R as<-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YET;exact E]]]. }
change(OPT_MMAP(eval s)Y5k=Some vs)in Args;unfold Y5k in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcWJ entry z h node hdr v(YP _ _(proj1 M)_ _ Visit)Low Table Own Nz Tag N Run)as(r& -> &Ready).
exact Ready.
Qed.
End QaOp.
Module QaOq.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QaKp QaKs QaKk QaKu.
Import QO3 QaKv QaAC QaY QaB QaN QU1 Qa6R Qay Qam QaKx QZo QaL0 Q0C QaKz Qzl QRR QaLq Q1H QS9.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\
Ygy out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec/\Yke(w2n hp)live kinds/\holds(YlK kinds live)(memory s) /\YgI live root/\Yvs s(w2n hp)live kinds/\Ywk s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcHs,s)=(Some(panSem.Return ret),t) ->YcJj t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcHt s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcJm s t(w2n h+16)(w2n hp)kinds live YcHs(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(YlK kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcI0(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.
Import QaOj QaOi QaOf QaOe QaOZ QcE QaS QaM2 QqT QaKy QaMI Qzl QaLv QaMS QaLq Q6q Q0C QaOp QaOk QaML.
End QaOq.
Module QaOr.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM6 QaG Qw0 QaM4 QcE QaMA QaKz.
Theorem YcWL {F}(s t:state 64 F)h hp live kinds hdr p res:Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->evaluate(p,s)=(res,t) ->
(forall k,List.In k(List.map strlit["heap_ptr";"mpt_hash_scratch";"mpt_key_scratch";"bs"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YvQ(fun a=>w2n hp<=w2n a)(memory s)(memory t) ->Yd3 t h hp live kinds/\YcA t hdr/\
forall key len,Ye2 s h hp live kinds key len ->Ye2 t h hp live kinds key len.
Proof.
intros(out&dst&sec&Ptr&Hash&Idx&Room&Low&KLow&Above&Secure&Blocks&Graph&Paths&High)Table Order E G W.
pose proof(w2n_lt hp)as Lim.
assert(Keep:forall key len,Yx9 s key len(w2n hp) ->Yx9 t key len(w2n hp)).
{ intros key len S;apply(YcF2 s t p res key len(w2n hp)_ E S W).
intros a Byte Touch;pose proof(YcF3 key len(w2n hp)a(proj1 S)Lim Byte);lia. }
assert(Header:forall n,live n ->Yuo(kinds n) ->~(w2n hp<=w2n(n+n2w 32)%w) /\~(w2n hp<=w2n(n+n2w 40)%w)).
{ intros n In Kind;pose proof(proj1 Blocks n In)as Fit;destruct Kind as[K|K];rewrite K in Fit;cbn[Ydr]in Fit;split;rewrite Yq by lia;lia. }
split.
- exists out,dst,sec;rewrite(G(strlit "heap_ptr")ltac:(cbn;tauto)),(G(strlit "mpt_hash_scratch")ltac:(cbn;tauto)),(G(strlit "mpt_key_scratch")ltac:(cbn;tauto)).
split;[exact Ptr|split;[exact Hash|split;[exact Idx|split;[exact Room|split;[exact Low|split;[exact KLow|split;[exact Above|]]]]]]].
split;[rewrite W;[exact Secure|rewrite Yq by lia;lia]|split;[exact Blocks|split]].
+apply(Y3k(YlK kinds live)_ _ _ W);[|exact Graph].
intros a(n&In&Edge);pose proof(proj1 Blocks n In)as Fit.
destruct(YcI0(kinds n)n a ltac:(lia)Edge);lia.
+split;[|exact(YcKP s t(w2n h+16)live kinds _ W Header High)].
intros n In K;destruct(Paths n In K)as(key&len&P&L&S&Away).
destruct(Header n In K)as(A&B);exists key,len;rewrite(W _ A),(W _ B);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
- split.
+apply(Yqk s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Bound;apply W;lia].
+intros key len((S&Away) &Floor);split;[split;[|exact Away]|exact Floor];destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
Qed.
End QaOr.
Module QaOs.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM6 QaG Qw0 QaM4 QcE QaMA QaKz Qa2 QaOr QLy.
Theorem YcWM {F} ext(s t:state 64 F)h hp live kinds hdr fp sp parent:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n hp<=w2n fp ->w2n fp<=w2n sp ->Ya s YbL parent ->push_locals s ext ->Yd3 s h hp live kinds ->YcA s hdr ->w2n hdr<=w2n h ->evaluate(Ys3 ext,s)=(None,t) ->Yd3 t h hp live kinds/\YcA t hdr/\
forall key len,Ye2 s h hp live kinds key len ->Ye2 t h hp live kinds key len.
Proof.
intros C Sp Fp Low Order Top Fields Pool Table H E.
pose proof(YcF4 ext s t fp sp parent C Sp Fp Order Top Fields E)as W.
apply(YcWL s t h hp live kinds hdr _ None Pool Table H E).
- intros k Member;refine(YbI k _(Ybx k 6)_ _ s t _ C E).
destruct Member as[<-|[<-|[<-|[<-|[]]]]];destruct ext;vm_compute;reflexivity.
- intros a Away;apply W;lia.
Qed.
End QaOs.
Module QaOt.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe Qai QaOH QaKg QaKh QaOs.
Example ext_arm_push_route:unique_route[declaration_tail;declaration_tail;binding_tail;conditional_no]YcDv ext_delete_arm(Ys3 true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcWN {F}(start u:state 64 F)node:code start=Yh ->reached QG.entry_call start(Ys3 true)u ->Ya u(strlit "node")node ->push_locals u true.
Proof.
intros C At N;split;[exists node;exact N|].
destruct(YeG _ _ _ _ _ _ ext_arm_push_route C At)as(s&Site&Path).
destruct Path as(p&a& [= <-] &First&q&b& [= <-] &Second&r&mid& [= <-] &Bind&v&last& [= <-] &Cond&_& <-).
assert(Cb:code b=Yh)by(exact(Yfi _ _ _ _(Yfi _ _ _ _(YP _ _ C _ _ Site)First)Second)).
destruct(Yma _ _ _ _ _ _ _ _ _ _ delete_extension_route Cb Bind)as(pc&ls&rt&val&z&_&_& ->).
apply YcGM in Cond;[|discriminate];destruct Cond as(-> &_).
inversion First;subst;inversion Second;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(Yfh v(eq_sym Sh))as(w& ->);clear Sh end.
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem YcWO {F}(start u z:state 64 F)h hp live kinds hdr node:mapped start ->Y8 u ->reached QG.entry_call start(Ys3 true)u ->Ya u(strlit "node")node ->Yd3 u h hp live kinds ->YcA u hdr ->w2n hdr<=w2n h ->evaluate(Ys3 true,u)=(None,z) ->Yd3 z h hp live kinds/\YcA z hdr/\
forall key len,Ye2 u h hp live kinds key len ->Ye2 z h hp live kinds key len.
Proof.
intros M Arenas At N Pool Table Low Run.
destruct Arenas as(base&fp&sp& (Heap&Fp&Sp) &_&Bound&Floor&Order&_).
pose proof Pool as(out&dst&sec&Hp&_);rewrite Hp in Heap;injection Heap as<-.
destruct(YcH0 start u true M At)as(parent&Top).
exact(YcWM true u z h hp live kinds hdr fp sp parent(YP _ _(proj1 M)_ _ At)Sp Fp ltac:(lia)Order Top(YcWN start u node(proj1 M)At N)Pool Table Low Run).
Qed.
End QaOt.
Module QaOu.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNA Qt5 Qt8 Qub QaX QzY QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD QZo QaLS QNp Qqo QDV QaM3 Qjb QaO QaLz QaM7 Q6q QaOo QaMP QPG QcE.
Theorem YcWP {F}(s t:state 64 F)h hp live kinds hdr node:code s=Yh ->Ya s(strlit "node")node ->Yd3 s h hp live kinds ->live node ->w2n hdr<=w2n h ->YcA s hdr ->follows_route Ybob Yi8 s Y5O t ->let tag:=theWord(memory s node)in
Ya t(strlit "k")tag/\Ya t(strlit "go")(n2w 0) /\
Yd3 t h hp live kinds/\YcA t hdr/\
(forall key len,Ye2 s h hp live kinds key len ->Ye2 t h hp live kinds key len) /\
(forall k w,k<>strlit "go" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros C N Pool In Low Table Path tag.
destruct(YcGO s t node C N Path)as(Nz&_&Run).
set(pre:=YcGN s tag)in*.
assert(Np:Ya pre(strlit "node")node)by exact N.
assert(Own:path_returned_root pre h node)by(apply Y59;exists hp,live,kinds;exact(conj Pool(or_intror In))).
destruct(YcL7 pre t h hp live kinds node C Pool In Np Run)as(P&Loc&Key).
pose proof(YcWF pre t hdr h node C Own Nz Np Low Table Run)as T.
split;[unfold Ya;rewrite Loc;reflexivity|split;[unfold Ya;rewrite Loc;reflexivity|]].
split;[exact P|split;[exact T|split;[exact Key|]]].
intros k w Ng Nk W;unfold Ya;rewrite Loc;exact(YcGP s tag k w Nk Ng W).
Qed.
End QaOu.
Module QaOv.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaOu QaOH QbJ.
Theorem YcWQ {F}{origin:prog 64}(start s t:state 64 F)node:code start=Yh ->reached origin start Yi8 s ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(Yi8,s)=(None,t) ->exists u z,reached origin start Y5O u/\
follows_route Ybob Yi8 s Y5O u/\evaluate(Y5O,u)=(None,z) /\
t=YcQ(set_var(strlit "go")(ValWord(n2w 0))s)z(strlit "k").
Proof.
intros C Site N Nz E;pose proof(YP _ _ C _ _ Site)as Cs.
destruct(Ya3 _ _ _ _ E)as(mid&Reset&Choice).
lazymatch type of Choice with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reset)as Edge1 end.
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Nd:Ya entry(strlit "node")node)by exact N.
pose proof(branch_guard entry _ node(n2w 0)Nd)as G;destruct(bool_decide(node=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
lazymatch type of Edge1 with child_run _ _ ?q _=>let p:=eval hnf in q in lazymatch p with If ?g ?y ?n=>pose proof(branch_run g y n entry _ G)as Edge2 end end.
rewrite(YnW _ _ _ _ G)in Choice.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site Edge1)Edge2)as Next.
destruct(Yyq _ _ _ _ _ _ _ _ Next Choice)as(val&fin&Read&Inner&Body& ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory entry(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity).
pose proof(Yzj entry node 0 tag val Nd Cell Read)as ->.
lazymatch type of Body with evaluate(?p,?x)=_=>set(pre:=x)in*;pose proof(dec_run(strlit "k")One _ p entry(ValWord tag)Read eq_refl)as Edge3 end.
destruct(Ya3 _ _ _ _ Body)as(x&Reject&Rest);lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reject)as Edge4 end.
destruct(YcGJ pre x tag Cs ltac:(reflexivity)Reject)as(_& ->).
destruct(Ya3 _ _ _ _ Rest)as(u&W&Arm);lazymatch type of Arm with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ W)as Edge5 end.
exists u,fin;split;[eapply reached_child;[eapply reached_child;[exact Inner|exact Edge4]|exact Edge5]|].
split;[|split;reflexivity||exact Arm].
unfold Ybob;cbn[follows_route].
do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
End QaOv.
Module QaOw.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw QaL3 Qzl QZo QaLv QRR QaLq Q6q QaLw QaLo QS9 Q3M QaLj Q1H QaLl QaLn QaM5 QPG QaL4 Qdr QaM9 QaMA QaLT QaKM QaKN QaKL QaKK QaMB QWH QRn QaMC QH2 QaB QaKQ QaMD QaLS QaLR QcX QaMF QaME QaMG Qa6J Qa6I QjY Qah QaMH QaOF QcE QaOG QNK QCe QaOu QaOH.
Theorem YcWR {F}{origin:prog 64}(start row s t:state 64 F)h hp live kinds hdr node key level len top:code start=Yh ->reached origin start Y5O s ->follows_route Ybob Yi8 row Y5O s ->code row=Yh ->Ya row(strlit "node")node ->theWord(memory row node)=n2w 2 ->Ya row(strlit "key")key ->Ya row(strlit "level")level ->Ya row(strlit "klen")len ->Ya row(strlit "top")top ->Yd3 row h hp live kinds ->live node ->w2n hdr<=w2n h ->YcA row hdr ->evaluate(Y5O,s)=(None,t) ->
(Ya t(strlit "res")node/\Yd3 t h hp live kinds/\YcA t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")top) \/
(exists u z,reached origin start(Ys3 true)u/\
Yd3 u h hp live kinds/\YcA u hdr/\Ya u(strlit "node")node/\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcVS u top key level len/\evaluate(Ys3 true,u)=(None,z)).
Proof.
intros C At Path Cr Nd Tag K Lv Len Top Pool In Low Table E.
destruct(YcWP row s h hp live kinds hdr node Cr Nd Pool In Low Table Path)as(Kind&Off&P&T&_&Keep).
rewrite Tag in Kind.
pose proof(branch_guard s _(n2w 2)(n2w 1)Kind)as G1.
pose proof(branch_guard s _(n2w 2)(n2w 2)Kind)as G2.
let q:=eval hnf in Y5O in lazymatch q with If ?g ?p ?n=>change(evaluate(If g p n,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g p n s _ G1))as Next end.
rewrite(YnW _ _ _ _ G1)in E.
lazymatch type of E with evaluate(If ?g ?yes ?no,_)=_=>pose proof(reached_child _ _ _ _ _ _ Next(branch_run g yes no s _ G2))as Arm end.
rewrite(Yr8 _ _ _ _ G2)in E.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
change(reached origin start ext_delete_arm s)in Arm.
change(evaluate(ext_delete_arm,s)=(None,t))in E.
destruct(YcVU start s t h hp live kinds hdr node seg sl key level len top C Arm P T(Keep(strlit "node")_ ltac:(discriminate)ltac:(discriminate)Nd)Seg Sl(Keep(strlit "key")_ ltac:(discriminate)ltac:(discriminate)K)(Keep(strlit "level")_ ltac:(discriminate)ltac:(discriminate)Lv)
(Keep(strlit "klen")_ ltac:(discriminate)ltac:(discriminate)Len) (Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)E)as[(R&Post&Tab&Loc)|(Fit&u&z&A&Post&Tab&N&Cursor&Run)].
- left;split;[exact R|split;[exact Post|split;[exact Tab|split;apply Loc;[left;reflexivity|exact Off|right;left;reflexivity|exact(Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)]]]].
- right;exists u,z;auto 10.
Qed.
End QaOw.
