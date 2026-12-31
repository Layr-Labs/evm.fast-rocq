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
Module QUp.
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
Import QaO.
Import asm.
Import QO2 QG QzX QPC Qof Qsu Qli QbJ QPu QZ.
Definition YcSW:=strlit "system_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition YcSX k sh e:=match sh with One=>bool_decide(k=YcSW) &&Yb5O e output_scratch|_=>false end.
Definition YcSY(e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=YcSW) &&bool_decide(w=n2w 0)|_=>false end.
Lemma YcSZ e:YcSY e=true ->e=Ya6l YcSW.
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
Lemma YcSe {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->YcSd unseen b=true.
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
Definition observed phase(s:state 64 F):=match phase with unseen=>True|_=>exists out w capture sh q,reached root start(Dec YcSW sh output_scratch q)capture/\ Ya capture(strlit "out")out/\Yj capture out 80=panSem.Word w/\Ya s(strlit "out")out/\Ya s YcSW w/\(phase=guarded ->w<>n2w 0)end.
Lemma YcSf phase(s u:state 64 F):FLOOKUP(locals u)YcSW=FLOOKUP(locals s)YcSW ->FLOOKUP(locals u)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->observed phase s ->observed phase u.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros L O(out&w&st&sh&q&At&K&Cell&Out&M&N);exists out,w,st,sh,q;unfold Ya in*;rewrite L,O;auto 8.
Qed.
Lemma YcSg phase k sh e q(s:state 64 F)v:reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed phase s ->observed(capture_phase phase k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold capture_phase;destruct(YcSX k sh e)eqn:Q.
- destruct sh;try discriminate Q;apply andb_true_iff in Q as(Key&ReadExpr);apply bool_decide_spec in Key;apply Yb5P in ReadExpr;subst k e.
destruct(YfC v(eq_sym Sh))as(w& ->);destruct(YJJ _ _ _ _ V)as(out&O&Cell).
exists out,w,s,One,q;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
- unfold YcSa;destruct(bool_decide _)eqn:Good;[apply bool_decide_spec in Good|exact I].
apply(YcSf phase s _);try exact Old;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Lemma YcSh phase g(s:state 64 F)w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->observed phase s ->observed(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On(out&mark&capture&sh&q&R&K&Cell&O&M&_).
unfold guard_phase;destruct(YcSY g)eqn:Q;[|exact I];apply YcSZ in Q;subst g.
exists out,mark,capture,sh,q;split;[exact R|split;[exact K|split;[exact Cell|split;[exact O|split;[exact M|intros _ Z;subst mark]]]]].
cbn[Ya6l eval]in G;rewrite M in G;injection G as<-;discriminate On.
Qed.
Theorem YcSi p s:code start=Yi ->reached root start p s ->exists phase,YcSd phase p=true/\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(phase&Check&Ob);pose proof(YJ _ _ C _ _ Site)as Code;destruct H;cbn[YcSd]in Check.
+exists(capture_phase phase x sh e);split;[exact Check|eapply YcSg;eassumption].
+exists phase;apply andb_true_iff in Check;tauto.
+exists(YcSb phase p);apply andb_true_iff in Check;split;[tauto|].
unfold YcSb;destruct(_&&_)%bool eqn:Kept;[apply andb_true_iff in Kept as(K&O)|exact I].
apply(YcSf phase s u);[exact(Ybf _ _ K _ _ _ H I)|exact(Ybf _ _ O _ _ _ H I)|exact Ob].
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
Theorem YcSj {F} (start s:state 64 F)scratch frame:code start=Yi ->reached QG.entry_call start(Y4h(strlit "scratch_release")(Yb5M system_pair))s ->pair_words system_pair s scratch frame ->scratch<>n2w 0/\ exists out capture sh q,reached QG.entry_call start(Dec YcSW sh output_scratch q)capture/\ Ya capture(strlit "out")out/\Yj capture out 80=panSem.Word scratch/\Ya s(strlit "out")out/\Yj s out 88=panSem.Word frame.
Proof.
intros C Site(M&out&O&Fm);destruct(YcSi start _ s C Site)as(phase&Q&Ob).
destruct phase;try discriminate Q;destruct Ob as(p&mark&st&sh&q&At&K&Cell&P&Local&NZ).
unfold Ya in M,O,P,Local;change(FLOOKUP(locals s)YcSW=Some(ValWord scratch))in M;rewrite M in Local;injection Local as<-.
rewrite O in P;injection P as<-;split;[exact(NZ eq_refl)|exists out,st,sh,q;auto 7].
Qed.
End QUp.
Module QaNf.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ Qof QF8 QaCp QUp QGk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example system_mark_definition:YoD=Dec(strlit "system_mark")One output_scratch YbfH.
Proof. vm_compute;reflexivity. Qed.
Example system_len_definition:YbfF=Dec(strlit "system_ret_n")One(panLang.Load One(YbiV 48))Ybf9.
Proof. vm_compute;reflexivity. Qed.
Example system_guard_definition:exists g,YbfG=If g YbfF panLang.Skip.
Proof. eexists;vm_compute;reflexivity. Qed.
Example system_guard_sequence:exists q,YbfH=Seq YbfG(panLang.Return q).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YcSk {F} key sh e p(s t:state 64 F):child_run(Dec key sh e p)s p t ->exists value,eval s e=Some value/\t=set_var key value s.
Proof. intro Edge;inversion Edge;subst;eauto. Qed.
Lemma YcSl {F} g l r p(s t:state 64 F):child_run(If g l r)s p t ->t=s.
Proof. intro Edge;inversion Edge;reflexivity. Qed.
Local Opaque YoD YbfH YbfG YbfF Ybf9.
End QaNf.
Module QaNg.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ QG Qof QaCp QUp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbT Qbt.
Local Opaque YoD YeH YbfK YbfL Ybe.
Lemma YcSm {F} key shape f args tail(s t:state 64 F)p:child_run(DecCall key shape f args tail)s p t -> (exists ls rt,QJ.entry_call s f args p ls rt/\t=set_locals ls(dec_clock s)) \/ (exists body ls rt value returned,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),returned) /\ p=tail/\ t=set_var key value(set_locals(locals s)returned)).
Proof.
intro Step;inversion Step;subst;[left;do 2 eexists;split;[eassumption|reflexivity]|right;do 5 eexists;repeat split;try eassumption;reflexivity].
Qed.
Example system_tail_distinct_from_wrapper:YbfK<>Ybe.
Proof. vm_compute;discriminate. Qed.
End QaNg.
Module QaNh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ QF8 Qof.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO.
Example retention_keeps_scratch_mark:framed(strlit "system_mark")YbfA=true.
Proof. vm_compute;reflexivity. Qed.
End QaNh.
Module QUw.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbN Qof QbG QF8 QaCp QUp Qli QZ QaNf QbT QfF Qbt QaO Qak.
Import Parameters.
Import QN QQ QU QJ Qaf QfF Qbt QF8 Qof QbG Qai QG QZ QaDZ QbT QaCp Qli QaO QaNf QaNh QaNg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YcSn {F} (start before:state 64 F)out scratch:code start=Yi ->reached QG.entry_call start Ybf9 before ->Ya before(strlit "out")out ->Ya before(strlit "system_mark")scratch ->exists captured,reached QG.entry_call start YoD captured/\ clock before=clock captured/\ memory before=memory captured/\Ya captured(strlit "out")out/\Yj captured out 80=panSem.Word scratch.
Proof.
intros Code At O S;destruct system_mark_ancestry as(Len&Guard&SeqC&Declaration).
destruct(YkQ _ _ _ _ _ Len Code At eq_refl)as(a&PA&XA).
destruct(YkQ _ _ _ _ _ Guard Code PA eq_refl)as(b&PB&XB).
destruct(YkQ _ _ _ _ _ SeqC Code PB eq_refl)as(c&PC&XC).
destruct(YkQ _ _ _ _ _ Declaration Code PC eq_refl)as(d&PD&XD).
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
destruct(YJJ _ _ _ _ Read)as(ptr&Ptr&Field).
change(FLOOKUP(locals d)(strlit "out")=Some(ValWord out))in O.
unfold Ya in Ptr;rewrite O in Ptr;injection Ptr as Eq;subst ptr.
exists d;split;[exact PD|split;[reflexivity|split;[reflexivity|split;[exact O|exact Field]]]].
Qed.
Theorem YcSo {F} (start mark:state 64 F)out:code start=Yi ->reached QG.entry_call start YoD mark ->Ya mark(strlit "out")out ->exists entry returned before,reached QG.entry_call start Ybe entry/\ evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\ reached QG.entry_call start YeH before/\ Ya before(strlit "out")out/\ clock before=clock returned/\ evaluate(Yba,before)=(None,mark) /\memory before=memory returned/\globals before=globals returned.
Proof.
intros C At Out;destruct system_output_ancestry as(Inc&SeqC&Bind).
destruct(YkQ _ _ _ _ _ Inc C At eq_refl)as(before&P0&X0).
destruct(YkQ _ _ _ _ _ SeqC C P0 eq_refl)as(cont&P1&X1).
destruct(YkQ _ _ _ _ _ Bind C P1 eq_refl)as(call&P2&X2).
rewrite system_incorporate_shape in X0;destruct(seq_child_cases _ _ _ _ _ X0)as[[Bad _]|[_ Incorporated]].
{ unfold Yba in Bad;rewrite system_mark_definition in Bad;discriminate Bad. }
assert(IncAt:reached QG.entry_call start Yba before).
{ rewrite system_incorporate_shape in P0;eapply reached_child;[exact P0|apply seq_left_run]. }
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1)as[[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct system_binding_shape as(args&Shape);rewrite Shape in X2.
pose proof(YJ _ _ C _ _ P2)as CallCode.
destruct(YcSm _ _ _ _ _ _ _ _ X2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
{ destruct Entry as(vs&_&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl L)as Eq.
exact(False_rect _(system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _ CallCode output_wrapper_decl Look)as ->.
unfold Ya in Out;rewrite(Ybf(strlit "out")Yba eq_refl _ _ _ Incorporated Logic.I)in Out.
cbn[set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as Eq;subst value.
exists(set_locals ls(dec_clock call)),returned,(set_var(strlit "out")(ValWord out)(set_locals(locals call)returned)).
repeat split;try assumption;try reflexivity.
rewrite Shape in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
Qed.
Theorem YcSp {F} (start s:state 64 F)scratch frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Ybf0 system_pair)s ->YC QG.entry_call start(clock s+1) ->YB QG.entry_call start(clock s+1) ->eval s(Yb5M system_pair)=Some(ValWord scratch) ->eval s(Yb5N system_pair)=Some(ValWord frame) ->exists out entry returned incorporated finish,reached QG.entry_call start Ybe entry/\ evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\ reached QG.entry_call start YeH incorporated/\ Ya incorporated(strlit "out")out/\clock s<=clock finish/\clock incorporated=clock returned/\ evaluate(Yba,incorporated)=(None,finish) /\ memory incorporated=memory returned/\globals incorporated=globals returned/\ Yj finish out 80=panSem.Word scratch/\Yj finish out 88=panSem.Word frame.
Proof.
intros M B At Prior Saved S Fm.
destruct(Ybiz start s M B At Prior Saved)as(before&out&entry&returned&Entry&Run&Time&Parent&CopySite&Copy&Out&OutS&Keep).
destruct(Yb5V system_pair s scratch frame S Fm)as(Mark&p&P&Cell).
unfold Ya in P,OutS;rewrite OutS in P;injection P as Eq;subst p.
assert(SavedMark:Ya before(strlit "system_mark")scratch).
{ unfold Ya in Mark|-*;rewrite<-(Ybf _ _ retention_keeps_scratch_mark _ _ _ Copy Logic.I);exact Mark. }
pose proof(evaluate_clock _ _ _ _ Copy)as CopyClock.
destruct(YcSn start before out scratch(proj1 M)Parent Out SavedMark)as(finish&Cap&Tm&Mem&OutFinish&Field).
destruct(YcSo start finish out(proj1 M)Cap OutFinish)as(en&ret&inc&En&Body&IncAt&BoundOut&SameClock&IncRun&Memory&Globals).
exists out,en,ret,inc,finish;repeat split;try assumption;try lia.
unfold Yj in*;rewrite<-Mem,<-(Keep 88(or_intror eq_refl));exact Cell.
Qed.
End QUw.
Module Qkb.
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
Import QN QT QJ QaP Qt3 Qao.
Import Qeg.
Local Opaque evaluate Yi.
Local Abbreviation Yih:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation YcSq:= (Yh guestFn_update_builder_from_tx).
Definition YcSr:=map strlit["htab_item";"memeq";"u256_eq"].
Definition YuC(names:list mlstring)f:=existsb(fun name=>bool_decide(f=name))names.
Example builder_decl:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(YcSq,One)).
Proof. vm_compute;reflexivity. Qed.
End Qkb.
Module QUG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qk5 ProtectedGlobal.
Open Scope N_scope.
Definition incorporation_functions:=Eval vm_compute in grow_preparation 24[strlit "incorporate_tx_into_block"].
End QUG.
Module QwU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qf2 QJ Qaf QN QT QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YcSs(p:prog 64):=match p with panLang.Break|panLang.Continue=>true|_=>false end.
Lemma YcSt {F} root(s:state 64 F)a p:YcSs p=true ->YbkD root s a p.
Proof.
destruct p;cbn[YcSs];try discriminate;intros _ u t r At Call _;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;injection Call as<- <-;reflexivity.
Qed.
Section FrameChecker.
Variable writer:funname->bool.
Fixpoint returning_tree(depth:nat)(name:funname):bool:=if writer name then true else match depth with|O=>false|S k=>match FLOOKUP Yi name with|Some(_,(body,_))=>effect_body YcSs(fun _ _=>false)(returning_tree k)body|None=>false end end.
Lemma YcSu {F} root(s:state 64 F)a:code s=Yi ->YbkE root s a writer ->forall depth,YbkE root s a(returning_tree depth).
Proof.
intros C Frontier depth;induction depth as[|d IH];intros f vs body ls rt Allowed Lookup u t ret At Call;cbn[returning_tree]in Allowed;destruct(writer f)eqn:W.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- discriminate Allowed.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Decl in Allowed;[|discriminate Allowed].
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YbkG root s a C YcSs(fun _ _=>false)(returning_tree d)IH(YcSt root s a)ltac:(intros;discriminate)p Allowed u t _ At Call I).
Qed.
End FrameChecker.
Import Qeg.
End QwU.
Module Qek.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qof QUp QZ QaP QkP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao.
Definition YmR {F}(s:state 64 F)frame:=exists sp fp,Yj s frame 208=panSem.Word sp/\Yj s frame 224=panSem.Word fp/\ w2n sp<=scratchEnd/\aligned 3 sp/\YYN sp fp.
Local Opaque guestAst.
End Qek.
Module Qfx.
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
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbK QfQ QxX Q4e Qx5 Qai QkP QBb Qek Qfp QXK Qjm QZ QCX QU QaI QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao QgE.
Definition opened_child_layout {F}(t:state 64 F)child:=YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Theorem Y1K input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->YmR t child/\ opened_child_layout t child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start YfJ en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YWU en t _ Run)as Strict.
pose proof(Y5L start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YJ _ _ C _ _ Site),Ybpx in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfC v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&msg&Arg&Msg).
destruct(Ybda start x msg C Site Arg)as(proc&Clock&At&Ptr&_).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YcST start proc msg(lower+1)M(YLI start(lower+1)M B U P)ltac:(lia)At Ptr)as Extent.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yj en msg 120)as[len]eqn:L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YHr en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Length.
destruct(Yaym en t parent(n2w 0)msg fp sp len g bank _ Me Empty Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Length G Bank Run)as(rec&E&Active&X&Y).
injection E as<-;split;[exists sp,fp;unfold YYN;auto 7|].
assert(Arena0:YbQJ en)by(exists fp,sp;auto 7).
destruct(YbQK en t _(proj1 Me)Arena0 Run)as(f&Eq&Record);injection Eq as<-.
destruct(YVa en t parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Length G Bank Run)as(f&_&Eq&_&_&_&_&_&Rec).
injection Eq as<-;split;[exact Record|split;assumption].
Qed.
End Qfx.
Module QtW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa4 QnG Qak Qbt Qfv QY QaN QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QbJ Qao QcW QCX QdF QjJ Qaf Qfx Qek QY Qai QaI Qfp Qab.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
Lemma YcSv {F}(s t:state 64 F)p name args ps callee tail child:code s=Yi ->prefix_target(YoR name)[]p=Some(DecCall(strlit "child")One name args tail) ->FLOOKUP Yi name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->evaluate(p,s)=(Some(panSem.Return(ValWord child)),t) ->exists caller ls rt opened after last,reached p s(DecCall(strlit "child")One name args tail)caller/\ QJ.entry_call caller name args callee ls rt/\ reached p s callee(set_locals ls(dec_clock caller)) /\ evaluate(callee,set_locals ls(dec_clock caller))=(Some(panSem.Return(ValWord child)),opened) /\ reached p s tail after/\Yl after=Yl opened/\Ya after(strlit "child")child/\ evaluate(tail,after)=(Some(panSem.Return(ValWord child)),last) /\memory t=memory last.
Proof.
intros C Prefix D Check Run;destruct(Yg9 _ _ _ _ Prefix _ _ _ _ _(reached_root p s)Run)as(b&z&Path&At&_&E).
destruct(Ysm _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(eq_trans(Ymf _ _ _ _ At)C)as Cb.
pose proof(Yak _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(YfC v(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQH 12(strlit "child")tail Check after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0d _ _ _ _ _ _ _ _ E);lia).
exists b,ls,sh,mid,after,last;split;[exact At|split;[exists vs;auto|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Ptr|split;[exact Exec|]]]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory z)in M;rewrite M.
exact(YbRl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
Definition YcSw {F}(start:state 64 F)lower tail:=forall s t frame,reached QG.entry_call start tail s ->Ya s(strlit "child")frame ->YmR s frame ->evaluate(tail,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->YmR t frame.
Lemma YcSx {F}(s t:state 64 F)frame:memory t=memory s ->YmR s frame ->YmR t frame.
Proof. intros M(sp&fp&X&Y&Bound&A&O);exists sp,fp;unfold Yj in*;rewrite M;auto. Qed.
Definition YcSy {F}(start:state 64 F)lower:=forall s t frame,reached QG.entry_call start YaA s ->Ya s(strlit "child")frame ->opened_child_layout s frame ->YmR s frame ->evaluate(YaA,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->YmR t frame.
Theorem YcSz input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YcSy start lower ->forall s t frame,reached QG.entry_call start Ycl s ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->YmR t frame.
Proof.
intros D start Prior Saved ProcessTail.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
intros s t frame At Run Time.
destruct(YcSv s t _ _ _ _ _ _ frame(YJ _ _ C _ _ At)process_open_site Ybpx(proj2 child_return_checks)Run)as(b&ls&rt&mid&after&last&Visit&Enter&Open&Body&Post&M&Ptr&Tail&Last).
pose proof(YCk _ _ _ _ Open)as Before;rewrite Run,Body in Before;cbn[snd]in Before.
pose proof(YCk _ _ _ _ Post)as After;rewrite Run,Tail in After;cbn[snd]in After.
destruct(Y1K input ctxt s0 k b ls rt mid frame lower D Prior Saved(reached_trans _ _ _ _ _ _ At Visit)Enter Body ltac:(lia))as(Packet&Layout).
apply(YcSx last t frame Last).
exact(ProcessTail after last frame(reached_trans _ _ _ _ _ _ At Post)Ptr ltac:(change(opened_child_layout(Yl after)frame);rewrite M;exact Layout) (YcSx mid after frame(f_equal(@memory _ _)M)Packet)Tail ltac:(lia)).
Qed.
End QtW.
Module Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QaS ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 Qbg QgV QbN QbG Qgu Qaz Qak QQ Qdk Qgj QaX QG.
Example system_entry_after_state_init:forallb(cut_entry Yd7 YII YOC)(functions guestAst)=true/\ Yft Yd7 YII YOC QG.entry_call=true/\ Yft Yd7 YII YOC(Yh guestFn_process_unchecked_system_transaction)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcT0 {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YeB st ->exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\YaK(w2n buf+64)(globals st).
Proof.
intros M Base Site.
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcPx start _ last v M Base E Run)as(buf&Key&Floor).
exists buf;auto.
Qed.
Import QaI Qab.
End Qff.
Module QcR.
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
Import QT QN Qae Qad Qcm QaD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKV Qa2.
Import QaKW ProtectedGlobal Qc4 QaS.
Definition YaF:=strlit "mpt_nib_scratch".
Definition YcT1:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32)].
Definition YcT2:=Seq YcEq(Seq YcEr YcEp).
Theorem YcT3 {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists buf,FLOOKUP(globals t)YaF=Some(ValWord buf) /\YaK(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix YcT1(Seq(Yl8 YaF 64)YcT2),s)=(Some(panSem.Return ret),t))in E.
pose proof(YcEn YcT1 _ s t hp ret eq_refl C H Hi E)as First.
destruct(allocation_result YcT1 hp(globals s))as[buf gs].
destruct First as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaE(Yl8 YaF 64)YcT2 u t ret eq_refl Tail)as(b&Alloc&Rest).
destruct(Ytl u b YaF 64 buf Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(nh:=Yac buf(n2w 64))in*.
assert(Hb:Yn b nh)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaE YcEq _ b t ret eq_refl Rest)as(v&Hash&Next).
destruct(Ytl b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh&Vh&_&Gv).
set(kh:=Yac nh(n2w 40))in*.
assert(Hv:Yn v kh)by(unfold Yn;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cb)as Cv.
destruct(YaE YcEr _ v t ret eq_refl Next)as(z&Key&End).
destruct(Ytl v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk&Zk&_&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEp=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(YbP k _(YbL k 6)_ Q z t _ Cz End)).
exists buf;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
exists(Yac kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QcR.
Module Qgo.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ QaND.
Import alignment.
Import Qab.
Definition Yyb:=YcQH(strlit "hdr").
End Qgo.
Module Qdh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")Ydu)(functions guestAst)=true/\keeps_key(strlit "bs")Ydu YeB=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qab.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
End Qdh.
Module Qdp.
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
Import QN QT QQ QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG.
Import Qhi Qgq QY Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD QeE Qag Qfw QxC Qde QGe Qbk QGq QGr QGx Qfv QaN Qcm.
Import QF5 Qdh Qe2 Qa8 Qan Qac.
Example initialized_block_key_frame:keeps_key(strlit "bs")Ydu YCc=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcT4 {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yg9 _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YcS1 start u YP2 M Base eq_refl Visit)as(bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[|exact Low];rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCc,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End Qdp.
Module QaNi.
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
Import QN QT QQ QaP Qad QhS Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qae Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD Qam QeE Qag QxC Qde QGe Qbk QGq QGr Qcm QgV Qbx Qc4.
Lemma YcT5 {F}(s t:state 64 F)buf ret:mapped s ->Yn s buf ->w2n buf<=w2n Yy ->evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)sk_key=Some(ValWord buf).
Proof.
intros M H Hi E;change(evaluate(Seq Ybnu YcPv,s)=(Some(panSem.Return ret),t))in E.
destruct(YaE Ybnu YcPv s t ret eq_refl E)as(mid&A&Tail).
destruct(Ytl s mid sk_key 64 buf(proj1 M)H Hi eq_refl A)as(_&_&_&G).
rewrite(Yap _ _ sk_alloc_callees(YcPv,mid) (proj1(YI _ _ _ _ A M))eq_refl _ _ Tail).
change(FLOOKUP(globals mid)sk_key=Some(ValWord buf));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcT6 {F}(s t:state 64 F)base hp ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n Yy ->evaluate(Ybni,s)=(Some(panSem.Return ret),t) ->exists buf,FLOOKUP(globals t)sk_key=Some(ValWord buf) /\records_in_order t base hp buf[YaJ].
Proof.
intros M G Hp Al Low Room Limit Run;destruct(YcY _ _ _ _ _ _ Run)as(u&W1&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(v&W2&Last).
destruct(YcRu s u base 56 G W1)as(G1&_).
destruct(YcRu u v base 64 ltac:(rewrite G1;exact G)W2)as(G2&_).
destruct(Ybnf(strlit "bs")80[YaJ]journal_tail v t base hp ret(or_intror eq_refl)eq_refl(YI _ _ _ _ W2(YI _ _ _ _ W1 M))ltac:(rewrite G2,G1;exact G)ltac:(unfold Yn;rewrite G2,G1;exact Hp)Al Low Room Limit Last)as(mid&buf& (Ptr&Abuf&Bounds&Row&_) &Map&_&Bind&Tail).
exists buf;split;[exact(YcT5 mid t buf ret Map Ptr(proj2 Bounds)Tail)|].
destruct(Ybnk mid t base buf ret Map Bind Ptr Abuf ltac:(lia)ltac:(lia) (proj2 Bounds)Tail)as(stop&H&A&End&Rows&Frame).
apply(YcRw mid t base hp buf[YaJ]80(fun _=>True)Row Room(proj1(evaluate_invariants _ _ _ _ Tail))).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a Bound _;apply(Frame a Bound);intros r[].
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
Import QN QT QQ QaP Qad QhS Qeg QaM Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qae Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD Qam QeE Qag Qfw QxC Qde QGe Qbk QGq QGr Qac QGx Qbp Qcz QF3 Qfv QaN Qcm Qas Qbq Qe2 QaNi Qbx Qdp.
Theorem YcT7 {F}(s t:state 64 F)ret:mapped s ->Y7 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists base lo buf,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord buf) /\ w2n base+80<=w2n lo/\records_in_order t base lo buf[YaJ].
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yg9 _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(YvQ _ YcQy(before_mark YIV root)ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaH in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yac base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yn mid h)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YI _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yap _ _ block_state_unchanged_by_tables(YCc,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(YcY _ _ _ _ _ _ Init)as(y&Store&Tail).
destruct(Ybl _ _ _ _ Store)as(_&Gy).
destruct(Ybnf(strlit "bs")80 block_rows Ybni y last base h ret(or_intror eq_refl)block_rows_checked(YI _ _ _ _ Store Mm)ltac:(rewrite Gy;exact B)ltac:(unfold Yn;rewrite Gy;exact H)Al ltac:(lia)Room High Tail)as(q&lo& (PtrLo&AlLo&Bounds&_) &Mq&_&Gq&Extra).
destruct(YcT6 q last base lo ret Mq Gq PtrLo AlLo ltac:(lia)ltac:(lia) (proj2 Bounds)Extra)as(buf&Kbuf&Table).
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd Keep)as G2;change(globals t=globals last)in G2.
pose proof(YI _ _ _ _ Run M)as Mt;pose proof(YI _ _ _ _ Whole Mu)as Ml.
assert(Dom:memaddrs t=memaddrs last)by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,lo,buf;split;[rewrite G2;exact Binding|split;[rewrite G2;exact Kbuf|split;[lia|]]].
apply(YcRw last t base lo buf _ 80(fun _=>True)Table ltac:(lia)Dom).
- intros r[<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End QaNj.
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
Import QT QU Qam QaH QaM.
Open Scope N_scope.
Import QhS Qad QN Qa6.
Local Opaque evaluate Yi.
Import Qae.
Import alignment.
Import Qk1 Qd8 QaCb.
Theorem YcT8 {F} (s t:state 64 F)tab nodes cap ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "ncap") (n2w cap) ->Yn s nodes ->w2n tab+88<=w2n nodes ->w2n nodes<=w2n Yy -> (cap+1)*32<dimword 64 ->evaluate(YaZN,s)=(Some(panSem.Return ret),t) ->Yn t(Yac(Yac nodes(n2w((cap+1)*32))) (n2w((cap+1)*8))).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YbcZ _ _ _ _ _ _ _ _ C Hp Fit(YaZM _ _ 32 Cap)E)as(u&final&order&OrderExact&Lu&Mu&Cu&Ou&Room&Limit&Run&Out&Gout).
assert(Tu:Ya u(strlit "t")tab/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu&Nu&Capu).
destruct(YcY _ _ _ _ _ _ Run)as(v&Put&Tail).
destruct(YbS _ _ _(Var Local(strlit "nodes"))_ _(Ybh u _ _(n2w 40)Tu)Nu Put)as(_&Node&Other).
destruct(Ybl _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yn v order)by(unfold Yn;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YbcZ _ _ _ _ _ _ _ _ Cv Ov Limit(YaZM v cap 8 Kv)Tail)as(w&z&stop&StopExact&Lw&Mw&Cw&Hstop&OrdRoom&End&Init&Mfinal&Gfinal).
assert(W:Ya w(strlit "t")tab/\ Ya w(strlit "order")order/\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw&Ow&Kw).
destruct(YaAU w w z _ _ _ YaZO ret eq_refl(YaZQ _ _ _ _ Tw Ow Kw)Init)as(-> &_&Writes).
assert(G:globals z=globals w)by(exact(globals_check_sound _ YBQ YaZO eq_refl w z _ Cw Init)).
unfold Yn;rewrite<-Gout,<-Gfinal,G;rewrite<-OrderExact,<-StopExact;exact Hstop.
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
Import QT QU Qam QaH QaM.
Open Scope N_scope.
Import QhS Qad QN Qa6.
Local Opaque evaluate Yi.
Import Qae Qgv Qa1 QaAY QaCb QzF QaNk Qnm.
Import alignment.
Definition YcT9 nodes cap:=Yac(Yac nodes(n2w((cap+1)*32))) (n2w((cap+1)*8)).
Definition YcTA tab len raw:=YcT9(initial_node_array tab len raw) (N.max 2(w2n raw)).
Theorem YcTB {F} (s t:state 64 F)tab keys len stride raw cap ret:aligned 3 keys ->code s=Yi ->Yn s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yy ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->evaluate(YaZZ,s)=(Some(panSem.Return ret),t) ->Yn t(YcT9(Yac keys(n2w(cap+1)*stride)%w)cap).
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YaZW(YaZa len stride raw)).
{ unfold YaZW,YaZa;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZV s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZX=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZX eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yn u keys)by(unfold Yn;rewrite Gu;exact Hp).
destruct(YbcZ _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)as(v&last&nodes&Exact&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End&GE).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(YcY _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbS _ _ _(Var Local(strlit "keys"))_ _(Ybh v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybl _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yn z nodes)by(unfold Yn;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)as Cz.
pose proof(YcT8 z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as Result.
unfold Yn;rewrite<-GE,<-Exact;exact Result.
Qed.
Theorem YcTC {F} (s t:state 64 F)tab len raw ret:code s=Yi ->Yn s tab ->w2n tab<=w2n Yy ->Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw -> (N.max 2(w2n raw)+1)*32<dimword 64 ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->Yn t(YcTA tab len raw).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbcZ _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)as(entry&final&keys&Exact&L&M&Cu&Hu&Room&Limit&Tail&End&GE).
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
assert(Result:Yn z(YcT9(Yac keys(n2w(N.max 2(w2n raw)+1)*table_stride len)%w) (N.max 2(w2n raw)))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(YcTB _ _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YcTB before _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold Yn,YcTA,initial_node_array;rewrite<-GE,<-Exact;exact Result.
Qed.
End QaNl.
Module QaNm.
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
Import QN QT QQ QaP Qad QhS Qeg QaM Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qae Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qbl QnF Qyw Qmp Qam QaD QaT QeE Qca QaNl QxC Qde QGe.
Definition row_end(hp:word 64)(r:record_table):=YcTA hp(n2w(record_key_size r)) (n2w(2*record_half r)).
Definition YbAC(rows:list record_table)(hp:word 64):=List.fold_left row_end rows hp.
Lemma YcTD {F}(s t:state 64 F)hp size half:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->(N.max 2(w2n(n2w(2*half):word 64))+1)*32<dimword 64 ->evaluate(YbnN size half,s)=(None,t) ->Yn t(YcTA hp(n2w size) (n2w(2*half))).
Proof.
intros M Hp Lim Small Run;destruct(Ydi s t(Some(strlit "t"))_ _ Run)as(p&ls&sh&ret&fin& (vs&A&Lookup&Tick) &E&Frame&Loc).
cbn[YHL extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
change(Yn(Yl t)(YcTA hp(n2w size)(n2w(2*half))));rewrite Frame;lazymatch type of E with evaluate(_,?en)=_=>exact(YcTC en fin hp(n2w size)(n2w(2*half))ret(proj1 M)Hp Lim eq_refl eq_refl Small E)end.
Qed.
Theorem YcTE {F}name rows tail(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy -> (forall r,List.In r rows ->(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64) ->evaluate(fold_right(YbnU name)tail rows,s)=(Some(panSem.Return ret),t) ->exists mid,mapped mid/\Yn mid(YbAC rows hp) /\w2n(YbAC rows hp)<=w2n Yy/\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction rows as[|r more IH];intros s hp M Hp Lim Small E;[exists s;auto|].
change(evaluate(YbnU name r(fold_right(YbnU name)tail more),s)=(Some(panSem.Return ret),t))in E.
unfold YbnU in E;destruct(YaE(YbnN _ _)_ s t ret eq_refl E)as(u&A&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(v&Put&Next).
pose proof(YcTD s u hp _ _ M Hp Lim(Small r(or_introl eq_refl))A)as End.
pose proof(YI _ _ _ _ A M)as Mu;destruct(Ybl _ _ _ _ Put)as(_&G).
assert(Hi:w2n(row_end hp r)<=w2n Yy).
{ destruct(Y4z s u(YbnN _ _)None(w2n hp)eq_refl M ltac:(exists hp;split;[exact Hp|lia])A(or_introl eq_refl))as(q&Q&_&Bound).
change(Yn u(row_end hp r))in End;unfold Yn in Q,End;rewrite End in Q;injection Q as<-;exact Bound. }
apply(IH v(row_end hp r) (YI _ _ _ _ Put Mu)ltac:(unfold Yn;rewrite G;exact End)Hi(fun a H=>Small a(or_intror H))Next).
Qed.
End QaNm.
Module Qay.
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
Import QN QT QQ QaP Qad QhS Qeg QaM Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qae Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD Qam QeE Qag Qfw QxC Qde QGe Qbk QGq QGr Qac QGx Qbp Qcz QF3 Qfv QaN Qcm Qas Qbq Qe2 QaNi Qbx Qdp QaNm.
Definition YD(base:word 64):=YbAC[YaJ] (YbAC block_rows(Yac base(n2w 80))).
Lemma YcTF r:List.In r(block_rows++[YaJ]) -> (N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64.
Proof. cbn[block_rows List.app List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
Theorem YcTG {F}(s t:state 64 F)ret:mapped s ->Y7 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists base,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord(YD base)).
Proof.
intros M Arenas Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yg9 _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(YvQ _ YcQy(before_mark YIV root)ltac:(vm_compute;reflexivity)s pre _ M Arenas Cut Logic.I)as(base&fp&sp&Ptr&Ord).
pose proof(f_equal snd Data)as G;change(globals pre=globals u)in G;unfold YaH in Ptr;rewrite G in Ptr.
destruct Ord as(Low&Limit&_);pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 base(proj1 Mu)(proj1 Ptr)Limit eq_refl Alloc)as(Room&High&Al&Gl).
set(h:=Yac base(n2w 80))in*.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:Yn mid h)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(YI _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(Yap _ _ block_state_unchanged_by_tables(YCc,mid)(proj1 Mm)initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(YcY _ _ _ _ _ _ Init)as(y&Store&Tail).
destruct(Ybl _ _ _ _ Store)as(_&Gy).
destruct(YcTE(strlit "bs")block_rows Ybni y last h ret(YI _ _ _ _ Store Mm)ltac:(unfold Yn;rewrite Gy;exact H)High(fun r In=>YcTF r(List.in_or_app _ _ _(or_introl In)))Tail)as(q&Mq&Hq&Hiq&Extra).
destruct(YcY _ _ _ _ _ _ Extra)as(v&Z1&Rest);destruct(YcY _ _ _ _ _ _ Rest)as(w&Z2&One).
destruct(Ybl _ _ _ _ Z1)as(_&G1);destruct(Ybl _ _ _ _ Z2)as(_&G2).
destruct(YcTE(strlit "bs") [YaJ]journal_tail w last(YbAC block_rows h)ret(YI _ _ _ _ Z2(YI _ _ _ _ Z1 Mq))ltac:(unfold Yn;rewrite G2,G1;exact Hq)Hiq(fun r In=>YcTF r(List.in_or_app _ _ _(or_intror In)))One)as(end_&Me&He&Hie&J).
pose proof(YcT5 end_ last _ ret Me He Hie J)as Buf.
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G2';change(globals t=globals last)in G2'.
exists base;rewrite G2';exact(conj Binding Buf).
Qed.
End Qay.
Module QcG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 QgV QbN QbG Qgu Qaz Qak QQ Qdk QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QcS Qe2 Qca QaT QaK Qaa QG Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qdp Qan QaNj Qay.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=YAD s hp tab 20 24 YA5/\w2n tab+88<=w2n(YD bs) /\ YAD s(YD bs)tab 20 24 YA5.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s -> (forall off,off<=80 ->Yj t tab off=Yj s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E&Bound&Tight)Grow Dom Cells;split;[exact(YPh _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(YPh _ _ _ _ _ _ _ _ Tight(N.le_refl _)Dom Cells)]].
Qed.
Definition Ycz {F}(s:state 64 F)(hp:word 64):=exists bs tab,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yao s bs 72 tab/\ w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\bounded_empty_read s hp bs tab.
Lemma Yqe {F}(s t:state 64 F)(hp next:word 64):Ycz s hp ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycz t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow G Dom Mem.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
Theorem YcTH input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->exists hp,Yn st hp/\w2n hp<=w2n Yy/\Ycz st hp.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcRz _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run)as(owner&hp&G&OwnerLow&H&_&Limit&Rows).
destruct(YcT4 start _ _ _ M(Yab _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
pose proof(YbL0 input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(YcT7 _ _ _ Mi Ar Run)as(bs&lo&buf&B2&Key&Old&block&frontier&Below& (Slot&Room&Table) &Bound&_).
rewrite G in B2;injection B2 as<-.
destruct(YcTG _ _ _ Mi Ar Run)as(bs&B2&Address);rewrite G in B2;injection B2 as<-.
rewrite Key in Address;injection Address as Eq.
destruct(YcPx start _ _ _ M(Yab _ _ _ D)E Run)as(w&K&stop&Ptr&Floor&Fits);change(FLOOKUP(globals last)sk_key=Some(ValWord w))in K;rewrite Key in K;injection K as<-.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp;split;[exact H|split;[lia|]];exists owner,block;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]].
split;[apply(YPh _ _ _ hp _ _ _ _ Table ltac:(lia)eq_refl);reflexivity|].
rewrite<-Eq;split;[lia|apply(YPh _ _ _ buf _ _ _ _ Table Bound eq_refl);reflexivity].
Qed.
Import QbN.
End QcG.
Module QMd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qca QaT Qc5 Qab QaK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM Qg9 Qan.
Definition YFP {F}(s:state 64 F)(hp bs tab:word 64):=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yao s bs 72 tab/\ w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\ (YAD s hp tab 20 24 YA5 \/YIs s hp tab 20 24).
End QMd.
Module QaNn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qca QaT Qc5 Qab QaK Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl QuW.
Import lemmas.
Import panLang.
Import Qqa Qan QMd.
Theorem YcTI {F}(s t:state 64 F)hp bs tab ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yao s bs 72 tab ->w2n YG<=w2n bs ->w2n bs+80<=w2n tab ->w2n tab+88<=w2n hp ->YAD s hp tab 20 24 YA5 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YFP t hp bs tab.
Proof.
intros M B Slot Low Gap Fit Initial Run.
destruct(YcPg s t bs tab hp 20 24 ret M B Slot Initial Run)as(G&Live&_).
split;[exact G|split;[rewrite G;exact B|split]].
- destruct(YpK s t bs tab ret(proj1 M)B Slot Run)as(en&fin&v&key&Entry&Exit&_&T&K&V&Body).
change(YAD(Yl s)hp tab 20 24 YA5)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell.
change(memory(Yl t)(bs+n2w 72)%w=memory(Yl s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
refine(YbcO en fin tab(n2w 1)20 24 ks ns ord(n2w 0)(2*half)_ v Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Body _ _).
left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Low(conj Gap(conj Fit(or_intror Live)))).
Qed.
End QaNn.
Module QaNo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgH Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Qqa Qag Qyi.
Import Parameters.
Import alignment.
Import QaX QDx.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QeM Qqa Qg9 Qon.
Theorem YcTJ {F}(s t:state 64 F)bs tab hp key ret:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yao s bs 72 tab ->88<=w2n bs ->w2n bs+80<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->YIs s hp tab 20 24 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall ks ns ord cap pos next,Yws s tab ks ns ord 20 24 cap pos next ->YpJ tab hp ks ns ord cap 24 key 20) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yao t bs 72 tab/\YIs t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Q Run.
destruct(YpK s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&v&actual&Entry&Exit&Addr&T&K&V&Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Hp).
change(YIs(Yl s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,Yws en tab ks ns ord 20 24 cap pos next ->YpJ tab hp ks ns ord cap 24 key 20).
{ intros ks ns ord cap pos next R;apply(Q ks ns ord cap pos next);change(Yws(Yl s)tab ks ns ord 20 24 cap pos next);rewrite<-Entry;exact R. }
destruct(Yblf en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold Ylf;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yn(Yl t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yap(strlit "bs")setter_member(proj1(YcR4 _(or_intror eq_refl))) (Yh guestFn_record_pre_state_read,s) (proj1 M) (proj2(YcR4 _(or_intror eq_refl)))_ _ Run);exact Bs.
- split;[|change(YIs(Yl t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in*;rewrite<-Cell;change(memory(Yl t)(bs+n2w 72)%w=memory(Yl s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(Yblh en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v bs 80 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold Ylf;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YoF,YU;repeat split;lia.
+unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaNo.
Module QaNp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgH Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qct.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM Qon Qan QaNn QaNo QMd Qct QgQ.
Definition YcTK {F}(s:state 64 F)hp tab key:=forall ks ns ord cap pos next,Yws s tab ks ns ord 20 24 cap pos next ->YpJ tab hp ks ns ord cap 24 key 20.
Lemma YcTL {F}(s:state 64 F)hp tab key:w2n key+27<=w2n tab ->w2n tab<=w2n hp ->YcTK s hp tab key.
Proof.
intros Older Fit ks ns ord cap pos next Ready;pose proof Ready as((Layout&_) &_);pose proof Layout as(_&Gap&_).
split;[apply Ybl0;lia|split;[lia|apply(Ybl2 s tab ks ns ord pos 20 24 cap key Layout);[apply Ybl0;lia|lia]]].
Qed.
Theorem YcTM {F}(s t:state 64 F)hp bs tab key ret:mapped s ->YFP s hp bs tab ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->YcTK s hp tab key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\YFP t stop bs tab.
Proof.
intros M(B&S&Low&Gap&Fit& [Empty|Live])Hp A Hi K Q Run.
- destruct(YcTI s t hp bs tab ret M B S Low Gap Fit Empty Run)as(G&L).
exists hp;split;[unfold Yn;rewrite G;exact Hp|split;[exact A|split;[lia|exact L]]].
- assert(88<=w2n YG/\ sourceBase<=w2n YG)by(vm_compute;split;discriminate).
destruct(YcTJ s t bs tab hp key ret M B S ltac:(lia)Gap ltac:(lia)Fit Live Hp A Hi K Q Run)as(stop&P&Al&Lim&Bt&St&Lt).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|unfold YFP;split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[lia|right;exact Lt]]]]]]]].
Qed.
End QaNp.
Module Qmc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qc5 Qab QaK Qar Qf9 Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Qf9.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar Qg9 Qjj QMd QcG Qbb Qd8 Qan.
Definition YyY {F}(s:state 64 F)(hp bs tab:word 64)(owns:word 64->N->Prop):=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yao s bs 72 tab/\ w2n YG<=w2n bs/\w2n bs+80<=w2n tab/\w2n tab+88<=w2n hp/\ (forall base bytes,owns base bytes ->YU base bytes bs 80) /\ (YAD s hp tab 20 24 owns \/YHX s hp tab 20 24(Ywa owns tab 24)).
Lemma YcTN {F}(s t:state 64 F)base bytes seg len a:YdS s t(w2n base)bytes ->YU base bytes seg len ->YA seg len a ->memory t a=memory s a.
Proof. intros Keep[A|B] [Low High];apply Keep;lia. Qed.
Theorem YcTO {F}(s t:state 64 F)hp bs tab owns base bytes:YyY s hp bs tab owns ->owns base bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n base)bytes ->YyY t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Outside&Shape)Member G Dom End Keep.
assert(Cell:forall ptr off len,YU base bytes ptr len ->off+8<=len ->w2n ptr+len<=w2n hp ->Yj t ptr off=Yj s ptr off).
{ intros ptr off len Away Bound Room;unfold Yj;apply(YcTN _ _ _ _ _ _ _ Keep Away).
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|rewrite(Cell bs 72 80(Outside _ _ Member)ltac:(lia)ltac:(lia));exact Slot]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Sep&Ready&Count&Twice&Min&Ak&An&Ao&Hi)].
- left;pose proof Empty as(ks&ns&ord&half&_&_&_&_&_&_&_&_&Sep).
apply(YPh s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;apply(Cell tab off 88(proj1(Sep _ _ Member)));lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Yblp s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold Ylf;lia)Dom End).
destruct(Sep _ _ Member)as(A&Bk&C&O);intros seg len a Segment In.
apply(YcTN _ _ _ _ seg len _ Keep);[destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption|exact In].
Qed.
Theorem YcTP {F}(s t:state 64 F)hp bs tab owns buf ret:YyY s hp bs tab owns ->owns buf 64 ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YyY t hp bs tab owns.
Proof.
intros Layout Member M G Room Run;destruct(YjL s t buf ret(proj1 M)G ltac:(lia)Run)as(Gl&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&End&_).
apply(YcTO s t hp bs tab owns buf 64 Layout Member);[rewrite Gl;reflexivity|exact D|exact End|].
intros a[A|B];apply Keep;lia.
Qed.
Lemma YcTQ {F}(s:state 64 F)limit hp(owns:word 64->N->Prop):Ycz s limit ->w2n limit<=w2n hp -> (forall b n,owns b n ->w2n limit<=w2n b) ->exists bs tab,YyY s hp bs tab owns.
Proof.
intros(bs&tab&Bs&Slot&Low&Gap&Fit& (ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_) &_)Grow Above.
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split]]]]].
- intros b n Member;right;specialize(Above _ _ Member);lia.
- left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros b n Member;specialize(Above _ _ Member);pose proof Lay as((_&Nend&_) &_&Kend&_).
unfold YoF;repeat split;right;lia.
Qed.
End Qmc.
Module Q9r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qc5 Qae Qad Qab QU Qf9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgH Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Qqa Qf9.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM Qqa Qg9 Qan QaNo QMd QaNp Qmc.
Lemma YcTR {F}(s:state 64 F)hp bs tab owns:YyY s hp bs tab owns ->YFP s hp bs tab.
Proof.
intros(B&S&Lo&Gap&Fit&_&Shape);split;[exact B|split;[exact S|split;[exact Lo|split;[exact Gap|split;[exact Fit|]]]]].
destruct Shape as[(ks&ns&ord&h&Lay&Head&Zero&Min&Ak&An&Ao&End&_)|(ks&ns&ord&h&pos&next&_&Live)].
- left;exists ks,ns,ord,h;split;[exact Lay|split;[exact Head|split;[exact Zero|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n H;contradiction.
- right;exists ks,ns,ord,h,pos,next;exact Live.
Qed.
Theorem YcTS {F}(s t:state 64 F)hp bs tab key ret owns:mapped s ->YyY s hp bs tab owns ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ya s(strlit "addr")key ->YcTK s hp tab key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\YyY t stop bs tab owns.
Proof.
intros M L Hp Ah Hi Bounds Key Query Run.
destruct(YcTM s t hp bs tab key ret M(YcTR _ _ _ _ _ L)Hp Ah Hi Key Query Run)as(stop&Ptr&Al&Span&Bt&St&Low&Gap&Fit&_).
destruct L as(B&Slot&_&_&_&Outside&Table).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Span|split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[exact Outside|right]]]]]]]]].
destruct(YpK s t bs tab ret(proj1 M)B Slot Run)as(en&fin&v&actual&Entry&Exit&Addr&T&K&V&Body).
unfold Ya in Addr,Key;rewrite Key in Addr;injection Addr as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Hp).
assert(Hf:Yn fin stop)by(change(Yn(Yl t)stop)in Ptr;rewrite Exit in Ptr;exact Ptr).
change(YHX(Yl t)stop tab 20 24(Ywa owns tab 24));rewrite Exit.
destruct Table as[Empty|Live].
- change(YAD(Yl s)hp tab 20 24 owns)in Empty;rewrite<-Entry in Empty.
destruct(Yblq en fin tab hp 20 24 owns key(n2w 1)v Empty Bounds He Hi Me T K V Body)as(P&R&_).
unfold Yn in P,Hf;rewrite Hf in P;injection P as<-;exact R.
- change(YHX(Yl s)hp tab 20 24(Ywa owns tab 24))in Live;rewrite<-Entry in Live.
assert(Base:sourceBase<=w2n tab)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yble en fin tab hp key(Word(n2w 1))v 20 24 3 _ Live ltac:(intros ks ns ord cap ns' ord' Sep Nodes Order b len H;destruct(Sep b len H)as(Header&_);destruct(Bounds b len H)as(_&_&End);split;[exact Header|split;[left;lia|split;left;lia]])He Ah Hi Base ltac:(unfold Ylf;lia)eq_refl ltac:(intros ks ns ord cap pos next Ready _;apply(Query ks ns ord cap pos next);change(Yws(Yl s)tab ks ns ord 20 24 cap pos next);rewrite<-Entry;exact Ready)Me T K V Body)as(q&P&_&_&R).
unfold Yn in P,Hf;rewrite Hf in P;injection P as<-;exact R.
Qed.
End Q9r.
Module QaNq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QaK QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM Qg9 QaNp Qez.
Definition YcTT(lo hi:word 64) (keys nodes order:word 64)(cap:N):=w2n order+(cap+1)*8<=w2n lo \/w2n hi<=w2n keys.
Theorem YcTU {F}(s t:state 64 F)owner tab frontier hp key ct ce:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yao s owner 8 tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n frontier ->w2n frontier<=w2n ct ->w2n ct+88<=w2n ce ->w2n ce<=w2n hp ->YIs s frontier tab 20 24 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->w2n key+27<=w2n tab ->evaluate(Yd5 8 "addr",s)=(None,t) ->exists stop,Yn t stop/\YHX t stop tab 20 24(YcTT ct ce).
Proof.
intros M Ts Slot Base Fit Older Ct Limit Live Hp Ah Hi K Old Run.
destruct(YlX s t _ _ owner tab key(proj1 M)Ts Slot K Run)as(en&fin&v&T&Key&Value&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Hp).
change(YIs(Yl s)frontier tab 20 24)in Live;rewrite<-Entry in Live.
assert(Owned:YHX en hp tab 20 24(YcTT ct ce)).
{ destruct Live as(ks&ns&ord&half&pos&next&R&N&Twice&Min&Ak&An&Ao&End).
exists ks,ns,ord,half,pos,next;split;[left;lia|split;[exact R|split;[exact N|split;[exact Twice|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]]]. }
destruct(Yble en fin tab hp key(Word(n2w 1))v 20 24 3(YcTT ct ce)Owned ltac:(intros;right;lia)He Ah Hi Base ltac:(unfold Ylf;lia)eq_refl ltac:(intros ks ns ord cap pos next Ready _;apply(YcTL en hp tab key Old ltac:(lia)ks ns ord cap pos next Ready))Me T Key Value Body)as(stop&H&Al&Bounds&Out).
exists stop;split;[change(Yn(Yl t)stop)|change(YHX(Yl t)stop tab 20 24(YcTT ct ce))];rewrite Exit;assumption.
Qed.
End QaNq.
Module QaNr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qg9 Qjj Qmp QMd QaNq.
Lemma YcTV {F}(s t:state 64 F)tab hp P:YHX s hp tab 20 24 P ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YHX t hp tab 20 24 P.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)Dom Byte Keep.
exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Yblp s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Range)Ak eq_refl ltac:(unfold Ylf;lia)Dom Byte).
intros seg bytes a Member(Start&Last);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)hp Lay End seg bytes Member)as Z.
pose proof Lay as((NF&NE&_) &KF&KE&_);apply Keep;destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End QaNr.
Module QaNs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QaNo QMd QaNp Qmc Q9r QaNr.
Definition YcTW(low high b:word 64)(bytes:N):=88<=w2n b/\24<=bytes/\w2n low<=w2n b/\w2n b+bytes<=w2n high.
Lemma YcTX {F}(s t:state 64 F)hp bs tab owns:YyY s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YyY t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YPh s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcTV s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End QaNs.
Module Qa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QaK Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgH Qh8 Qd0 Qem Qdg Qhl QdG.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QeM QaNo QMd QaNp Qmc Q9r QaNr QaNs Qjj.
Import alignment.
Import Qem Qdg QaT QdG QaK.
Record table_arrays:={array_keys:word 64;array_nodes:word 64;array_order:word 64;array_half:N}.
Definition Yc9 a:=2*array_half a.
Definition YIS tab stride a:=Yth tab(array_keys a)(array_nodes a)(array_order a)(Yc9 a)stride.
Definition Y0v {F}(s:state 64 F)(hp tab:word 64)size stride a:=let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=Yc9 a in 1<=array_half a/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n hp/\ ((YdT s tab ks ns ord(n2w 0)size stride cap/\Ydt s tab(n2w 0)(n2w 1)cap stride/\Yej s tab) \/exists pos next,Yws s tab ks ns ord size stride cap pos next/\0<w2n next<=cap/\w2n next=2*w2n pos).
Lemma YhH {F}(s:state 64 F)hp tab size stride a:Y0v s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->forall b n,YIS tab stride a b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Low Str.
assert(L:exists pos,YdT s tab(array_keys a)(array_nodes a)(array_order a)pos size stride(Yc9 a)).
{ destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(pos& (F0&N0&O0) &K0&K1&_).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yc9 in*;repeat split;nia.
Qed.
Lemma Yf3 {F}(s t:state 64 F)hp stop tab size stride lanes a:Y0v s hp tab size stride a ->w2n hp<=w2n stop ->Ylf size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s -> (forall b n cell,YIS tab stride a b n ->YA b n cell ->memory t cell=memory s cell) ->Y0v t stop tab size stride a.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Grow Width Lanes Dom Byte Same.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]].
destruct Shape as[(Layout&Head&Empty)|(p&q&Ready&Range&Twice)].
- left;pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Cell:forall i,i<=80 ->Yj t tab i=Yj s tab i).
{ intros i B;unfold Yj;apply(Same tab 88 _(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yo by(pose proof(w2n_lt(array_nodes a));lia);lia. }
assert(Slot:forall i v,i<=80 ->Yao s tab i v ->Yao t tab i v).
{ intros i v B[D V];split;[now rewrite Dom|now rewrite Cell]. }
split.
+pose proof(proj1 Layout)as R;unfold YdT;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+split;[intros i v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head i v Cases)]|unfold Yej;rewrite Cell by lia;exact Empty].
- right;exists p,q;split;[exact(Yblp s t tab _ _ _ size stride lanes _ p q Ready(proj2 Range)Ak Lanes Width Dom Byte Same)|auto].
Qed.
End Qa7.
Module Qv6.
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
Import QN QT QU QaP QhS Qeg Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QaK QoE QeU Qjj Q0a QZO Q5o.
Import Qmp Qc5 QTE QaCB QB7.
Definition YsG(slots:list(word 64)):=hd(n2w 0)slots.
Fixpoint pool_links {F}(s:state 64 F)nodes(slots:list(word 64)):Prop:=match slots with[]=>True|i::rest=>YfR s nodes i 0(YsG rest) /\pool_links s nodes rest end.
Definition YvZ {F}(s:state 64 F)tab nodes(frontier:word 64) (live:word 64->Prop)slots:=Yao s tab 72(YsG slots) /\NoDup slots/\ Forall(fun i:word 64=>0<w2n i<w2n frontier/\~live i)slots/\pool_links s nodes slots.
Definition Yuu(count frontier:word 64)(slots:list(word 64)):=w2n frontier=(if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots).
Lemma YcTY {F}(s t:state 64 F)nodes slots:pool_links s nodes slots ->(forall i,List.In i slots ->memory t(YbZ nodes i(n2w 0))=memory s(YbZ nodes i(n2w 0))) ->pool_links t nodes slots.
Proof.
induction slots as[|i rest IH];intros L Frame;[exact I|].
destruct L as(Head&Tail);split;[unfold YfR in*;rewrite Frame by(now left);exact Head|].
apply IH;[exact Tail|intros j J;apply Frame;now right].
Qed.
Theorem YcTZ {F}(s t:state 64 F)tab nodes frontier live i rest cap ret:YvZ s tab nodes frontier live(i::rest) ->Yv1 tab nodes cap ->w2n frontier<=cap+1 ->Yao s tab 40 nodes ->memaddrs s(YbZ nodes i(n2w 0)) ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord i/\globals t=globals s/\ ~List.In i rest/\ ~live i/\ YvZ t tab nodes frontier live rest/\forall a,a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros([D H] &Dist&All&Link&Tail)Sep N Ns Access Code T Run.
inversion Dist as[|? ? Fresh Unique];subst.
inversion All as[|? ? [Inside Dead]Other];subst.
assert(NZ:i<>n2w 0)by(intro E;subst i;change(0<0<w2n frontier)in Inside;lia).
destruct(YbVz s t tab i ret T D H NZ Run)as(-> &Frame).
destruct(YbbV s t tab nodes i(YsG rest)_ Code Ns(conj Link Access)T D H NZ Run)as(G&Top).
split;[reflexivity|split;[exact G|split;[exact Fresh|split;[exact Dead|split;[|exact Frame]]]]].
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|exact Top]|].
split;[exact Unique|split;[exact Other|]];apply(YcTY s t nodes rest Tail).
intros j J;rewrite Forall_forall in Other;specialize(Other j J);apply Frame;intro E.
apply(Yz2 tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E.
Qed.
End Qv6.
Module QWt.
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
Import QN QT QaP QhS Qeg Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE QeU QZ Qjj Q0a QZO Q5o.
Import Qmp Qc5 Qv6.
Lemma YcTa(m:word 64->word_lab 64)addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Fixpoint check_pool_nodes(m:word 64->word_lab 64)(nodes frontier:word 64)(live:word 64->bool)(slots:list(word 64)):bool:=match slots with[]=>true|i::rest=> (0<?w2n i) && (w2n i<?w2n frontier) &&negb(live i) &&negb(existsb(fun j=>bool_decide(i=j))rest) &&bool_decide(theWord(m(YbZ nodes i(n2w 0)))=YsG rest) &&check_pool_nodes m nodes frontier live rest end.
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
split;[unfold YfR;rewrite<-(Link);apply YcTa|exact Links].
+intros(Uni&Safe&Lk&More);inversion Uni as[|? ? Fresh Unique];subst;inversion Safe as[|? ? [[L U]Dead]Valid];subst.
assert(B:live i=false)by(destruct(live i);auto;contradiction).
assert(Link:bool_decide(theWord(memory s(YbZ nodes i(n2w 0)))=YsG rest)=true)by(apply bool_decide_spec;unfold YfR in Lk;rewrite Lk;reflexivity).
tauto.
Qed.
Definition YcTd(m:word 64->word_lab 64)(tab nodes count frontier:word 64)live slots:=bool_decide(theWord(m(tab+n2w 72)%w)=YsG slots) && (w2n frontier=? (if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots)) &&check_pool_nodes m nodes frontier live slots.
Theorem YcTe {F}(s:state 64 F)tab nodes count frontier live slots:memaddrs s(tab+n2w 72)%w -> (YcTd(memory s)tab nodes count frontier live slots=true<->YvZ s tab nodes frontier(fun i=>live i=true)slots/\Yuu count frontier slots).
Proof.
intro D;unfold YcTd;rewrite !Bool.andb_true_iff,N.eqb_eq,YcTc.
split.
- intros(Pair&Unique&Ok&Links);destruct Pair as[Head Bal];apply bool_decide_spec in Head.
split;[split;[split;[exact D|unfold Yj;rewrite<-Head;apply YcTa]|auto]|exact Bal].
- intros(([Domain H] &Unique&Ok&Links) &Bal);split;[split;[apply bool_decide_spec;unfold Yj in H;rewrite H;reflexivity|exact Bal]|auto].
Qed.
End QWt.
Module Qgg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qem Qdg Qhl QdG.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QaNo QMd QaNp Qmc Q9r QaNr QaNs.
Import alignment.
Import QaT Qa7 QPx Qv6 Qem Qdg QmD QdG.
Definition YYM {F}(s:state 64 F)(hp tab:word 64)size stride a:=let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=Yc9 a in 1<=array_half a/\aligned 3 ks/\aligned 3 ns/\aligned 3 ord/\w2n ord+(cap+1)*8<=w2n hp/\ exists pos next live slots,YdT s tab ks ns ord pos size stride cap/\Ydt s tab(YsG slots)next cap stride/\ YvZ s tab ns next live slots/\Yuu pos next slots/\0<w2n next<=cap/\ (forall i,live i ->0<w2n i<w2n next) /\ ((pos=n2w 0/\Yej s tab/\forall i,~live i) \/(0<w2n pos/\exists root tag,Yvz s tab ns ord root size pos cap live tag(fun i=>QmD.slot_address ks i stride))).
Lemma YcTf {F}(s:state 64 F)tab ns next cap stride live:Ydt s tab(n2w 0)next cap stride ->YvZ s tab ns next live[].
Proof.
intros H;split;[exact(H 72 _(or_introl eq_refl))|split;[constructor|split;constructor]].
Qed.
Theorem YKF {F}(s:state 64 F)hp tab size stride a:Y0v s hp tab size stride a ->YYM s hp tab size stride a.
Proof.
intros(Min&Ak&An&Ao&End&Shape);split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(Layout&Head&Empty)|(pos&next& ((Layout&Head) &root&live&tag&Idx&Bound) &Range&Twice)].
- exists(n2w 0),(n2w 1),(fun _:word 64=>False),([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YcTf;exact Head|split;[reflexivity|]]]].
split;[change(0<1<=2*array_half a);lia|split;[intros i Bad;contradiction|left;auto]].
- exists pos,next,live,([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply YcTf;exact Head|]]].
assert(P:0<w2n pos)by lia;assert(Nz:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);split;[unfold Yuu;rewrite Nz;change(w2n next=2*w2n pos+0);lia|].
split;[exact Range|split;[exact Bound|right;split;[exact P|exists root,tag;exact Idx]]].
Qed.
Lemma YcTg {F}(s:state 64 F)hp tab size stride a:Y0v s hp tab size stride a ->Yj s tab 72=panSem.Word(n2w 0).
Proof.
intros(_&_&_&_&_& [(L&Head&_)|(p&q& ((_&Head) &_) &_)]);exact(proj2(Head 72 _(or_introl eq_refl))).
Qed.
Lemma YcTh {F}(s:state 64 F)hp tab ns size stride a next live leaf slots:leaf<>n2w 0 ->YvZ s tab ns next live(leaf::slots) ->~Y0v s hp tab size stride a.
Proof.
intros Nz((D&H) &_)Fresh;pose proof(YcTg s hp tab size stride a Fresh)as Old;rewrite Old in H;injection H as Eq;apply Nz;exact(eq_sym Eq).
Qed.
End Qgg.
Module QWV.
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
Import QN QT QU QaP QhS Qeg Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QaK QoE QeU Qjj Q0a QZO Q5o.
Import Qmp Qc5 QB7 QhR Qv6 QWc.
Theorem YcTi {F}(s t:state 64 F)tab nodes root bytes cap next slots:YvZ s tab nodes next(fun i=>i=root)slots ->Yuu(n2w 1)next slots ->0<w2n root<w2n next ->w2n next<=cap+1 ->Yv1 tab nodes cap ->code s=Yi ->Ya s(strlit "t")tab ->Yao s tab 0 bytes ->Yao s tab 40 nodes ->Yao s tab 56 root ->Yao s tab 24(n2w 1) ->YrH s nodes(bytes*n2w 8)%w(fun i=>i=root)(fun _=>(bytes*n2w 8)%w) ->YfR s nodes root 16(n2w 0) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yao t tab 24(n2w 0) /\Yao t tab 56(n2w 0) /\ YvZ t tab nodes next(fun _=>False)(root::slots) /\Yuu(n2w 0)next(root::slots).
Proof.
intros(Free&Unique&All&Links)Bal Iroot Max Sep C T Len Nodes Root Count Tree Back Run.
destruct(YbX0 s t tab nodes root bytes(YsG slots)cap C T Sep ltac:(lia)Len Nodes Root Count Free Tree Back Run)as(Zero&Empty&Head&Link&Frame).
split;[exact Zero|split;[exact Empty|split]].
- split;[exact Head|].
rewrite Forall_forall in All;split.
+constructor;[intro H;exact(proj2(All root H)eq_refl)|exact Unique].
+split.
*constructor;[split;[exact Iroot|auto]|rewrite Forall_forall;intros j J;split;[exact(proj1(All j J))|auto]].
*split;[exact Link|apply(YcTY s t nodes slots Links)].
intros j J;destruct(All j J)as(R&Diff);apply Frame.
1:exact(fun E=>Yz2 tab nodes cap j(n2w 0)24 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>Yz2 tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>Yz2 tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity) (eq_sym E)).
intro E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
destruct Sep as(_&Safe&_);rewrite(Yr4 nodes j(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity)),(Yr4 nodes root(n2w 0)cap Safe ltac:(lia)ltac:(reflexivity))in E;lia.
- unfold Yuu in*;change(w2n next=2+N.of_nat(length slots))in Bal.
change(w2n next=1+N.of_nat(S(length slots)));lia.
Qed.
End QWV.
Module Qi9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qc5 Qae Qad Qab QU Qar Qf9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Qf9 Qct.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QeM Qg9 QaNo QMd Qct QaNp Qmc Q9r QaNr QaNs.
Import alignment.
Import Qc5 QaT Qf9 Qa7.
Definition YcTj(owns:word 64->N->Prop)tab stride a:=Ywa owns tab stride(array_keys a)(array_nodes a)(array_order a)(Yc9 a).
Lemma YcTk {F}(s:state 64 F)hp tab size stride owns:YHX s hp tab size stride(Ywa owns tab stride) ->exists a,Y0v s hp tab size stride a/\YcTj owns tab stride a.
Proof.
intros(ks&ns&ord&half&pos&next&Sep&Ready&Range&Twice&Min&Ak&An&Ao&End).
exists(Build_table_arrays ks ns ord half);split;[|exact Sep];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;auto]]]]].
Qed.
Theorem YcTl {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:Y0v s hp tab size stride a ->YcTj owns tab stride a -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcJ key size cell ->exists b n,owns b n/\YA b n cell) ->w2n key+size<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n tab ->Ylf size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Y0v t stop tab size stride new/\YcTj owns tab stride new/\ forall b n cell,owns b n ->YA b n cell ->memory t cell=memory s cell.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay&Head&Empty)|(p&q&Ready&Range&Twice)].
- assert(E:YAD s hp tab size stride owns).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj Lay(conj Head(conj Empty(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))). }
destruct(Yblq s t tab hp size stride owns key value ret E Bounds H High M T K V Run)as(Ht&R&Frame).
destruct(YcTk _ _ _ _ _ _ R)as(new&Post&S).
exists hp,new;exact(conj Ht(conj A(conj(conj(N.le_refl _)High)(conj Post(conj S Frame))))).
- assert(L:YHX s hp tab size stride(Ywa owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
destruct(Ybll s t tab hp key value ret size stride lanes owns L Bounds Query Fit H A High Base Width Str M T K V Run)as((stop&P&Al&Span&R) &Frame).
destruct(YcTk _ _ _ _ _ _ R)as(new&Post&S);exists stop,new;exact(conj P(conj Al(conj Span(conj Post(conj S Frame))))).
Qed.
End Qi9.
Module Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Qct.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QeM QaNo QMd Qct QaNp Qmc Q9r QaNr QaNs Qjj.
Import alignment.
Import QaT Qa7 Qi9.
Record table_instance:={Yq:word 64;Yav:N;table_lanes:N;table_arrays_at:table_arrays}.
Definition table_stride r:=8*table_lanes r.
Definition YV r:=YIS(Yq r)(table_stride r)(table_arrays_at r).
Definition YaC {F}(s:state 64 F)hp r:=sourceBase<=w2n(Yq r) /\Ylf(Yav r) /\8<=table_stride r/\ Y0v s hp(Yq r)(Yav r)(table_stride r)(table_arrays_at r).
Definition Yau(F:word 64->N->Prop)r:=forall b n c k,F b n ->YV r c k ->YU b n c k.
Lemma YfH owns r:Yau owns r<->YcTj owns(Yq r)(table_stride r)(table_arrays_at r).
Proof.
split.
- intros A b n Own;unfold YoF;repeat split;apply(A b n _ _ Own);unfold YV,YIS,Yth;auto 6.
- intros A b n c k Own Seg;destruct(A b n Own)as(Head&Keys&Nodes&Ord);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
Lemma YCG r q:Yau(YV r)q ->Yau(YV q)r.
Proof. intros A b n c k B C;destruct(A c k b n C B);unfold YU;auto. Qed.
Definition Yd1 {F}(s:state 64 F)hp(owns:word 64->N->Prop)rows:= (forall r,List.In r rows ->YaC s hp r/\Yau owns r) /\ forall r q,List.In r rows ->List.In q rows ->Yq r<>Yq q ->Yau(YV q)r.
Definition YnK(owns:word 64->N->Prop)rows(b:word 64)(n:N):Prop:=owns b n \/exists r,List.In r rows/\YV r b n.
Definition YdN r a:=Build_table_instance(Yq r)(Yav r)(table_lanes r)a.
Theorem YcTm {F}(s t:state 64 F)hp owns r rows key value ret:Yd1 s hp owns(r::rows) ->(forall q,List.In q rows ->Yq r<>Yq q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcJ key(Yav r)cell ->exists b n,YnK owns rows b n/\YA b n cell) ->w2n key+Yav r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yd1 t stop owns(YdN r new::rows) /\ forall b n a,YnK owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros(Items&Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as((Base&Width&Wide&Rep) &Sep).
assert(Full:Yau(YnK owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,YnK owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YhH _ _ _ _ _ _ R B Str b n Seg). }
destruct(YcTl s t hp(Yq r)(Yav r)(table_stride r)(table_lanes r)(table_arrays_at r)(YnK owns rows)key value ret Rep(proj1(YfH _ _)Full)Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop&a&P&Al&Span&New&S&Frame).
set(fresh:=YdN r a).
assert(Apart:Yau(YnK owns rows)fresh)by(apply(proj2(YfH _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[|exact Frame]]]].
split.
- intros q[<-|In].
+split;[exact(conj Base(conj Width(conj Wide New)))|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Yf3 s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YCG;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End Qau.
Module QXo.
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
Import QT QU QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qbc QaZ Qao Qbb Qgv Qem QeU QaK QdG Qab.
Import Parameters.
Import QhR QWc QB7 Qgg QWV Qv6 QWt Qa7.
Import alignment.
Theorem YcTn {F}(s t:state 64 F)hp tab a size stride root next slots:let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let cap:=Yc9 a in 1<=array_half a ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->YdT s tab keys nodes order(n2w 1)size stride cap ->Ydt s tab(YsG slots)next cap stride ->YvZ s tab nodes next(fun i=>i=root)slots ->Yuu(n2w 1)next slots ->0<w2n root<w2n next ->w2n next<=cap ->Yao s tab 56 root ->YrH s nodes(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) ->YfR s nodes root 16(n2w 0) ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YYM t hp tab size stride a/\ YcTd(memory t)tab nodes(n2w 0)next(fun _=>false)(root::slots)=true/\ ~Y0v t hp tab size stride a.
Proof.
intros keys nodes order cap Min Ak An Ao End(R&KL&KR&_&Width&Len&Str&Keys&Ns&Count&Ord)H Pool Bal Range Limit Root Tree Back Code T Run.
assert(Sep:Yv1 tab nodes cap)by(destruct R as(Lo&NR&OR);pose proof(w2n_lt order);unfold Yv1;split;[lia|split;[lia|auto]]).
destruct(YcTi s t tab nodes root(n2w size)cap next slots Pool Bal Range ltac:(lia)Sep Code T Len Ns Root Count Tree Back Run)as(Zero&Empty&New&Balanced).
destruct(YbX0 s t tab nodes root(n2w size)(YsG slots)cap Code T Sep ltac:(lia)Len Ns Root Count(proj1 Pool)Tree Back Run)as(_&_&Free&_&Frame).
assert(Keep:forall off w,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yao s tab off w ->Yao t tab off w).
{ intros off w Low D24 D56 D72[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Valid|unfold Yj;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply Ydy in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity].
exact(Yz2 tab nodes cap root(n2w 0)off Sep ltac:(lia)ltac:(reflexivity)Low). }
split.
- split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),next,(fun _:word 64=>False),(root::slots);split.
+change(YdT t tab keys nodes order(n2w 0)size stride cap).
unfold YdT;repeat first[assumption|solve[change(0<=cap);lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
+split.
*intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];first[exact Free|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply H;auto 8]].
*split;[exact New|split;[exact Balanced|split;[change(0<w2n next<=cap);lia|split;[intros i Bad;contradiction|left;split;[reflexivity|split;[exact(proj2 Empty)|tauto]]]]]].
- split.
+apply(proj2(YcTe t tab nodes(n2w 0)next(fun _=>false)(root::slots)(proj1 Free))).
split;[|exact Balanced];destruct New as(Head&Unique&All&Links);split;[exact Head|split;[exact Unique|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros i[Bounds _];split;[exact Bounds|discriminate].
+eapply YcTh;[|exact New];intro Eq;rewrite Eq in Range;change(w2n(n2w 0:word 64))with 0 in Range;lia.
Qed.
End QXo.
Module QaW.
Import Base.
Import panSem.
Import QJ Qgq.
Open Scope N_scope.
Lemma YaP {F} root(start:state 64 F)body entry:reached root start body entry ->clock(snd(evaluate(root,start)))<=clock(snd(evaluate(body,entry))).
Proof. induction 1;[reflexivity|eapply N.le_trans;[exact IHreached|apply YFb;assumption]]. Qed.
End QaW.
Module QgL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QaD QbX QaN Qdb QT QJ QN Qa3D.
Open Scope N_scope.
Local Opaque Yi.
Definition constructor_tail:=match find_binding(strlit "hdr")attempt_body with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QgL.
Module QeS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qgj QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qec.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition YWV f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_general_purpose_requests";"process_checked_system_transaction";"process_unchecked_system_transaction"]).
Example header_excludes_system:forallb(YaG YII YWV)(functions guestAst)=true/\excludes_site YII YWV Ygh=true.
Proof. vm_compute;split;reflexivity. Qed.
End QeS.
Module Qhe.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaEe Qec QJ QaHL QaN QQ Qbc Qrd QY Qam QaM.
Definition YQn:=Seq(Yb8u 104 88)(Seq(Yb8u 112 96)copy_tail).
Definition YcTo(p:prog 64):=forall F(s t:state 64 F)hdr ret,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre last,reached p s YQn pre/\evaluate(YQn,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hdr/\FLOOKUP(locals pre)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\forall a,w2n a<w2n hdr ->memory pre a=memory s a.
Lemma YcTp:YcTo YQn.
Proof. intros F s t h ret M H B E;exists s,t;split;[apply reached_root|];auto. Qed.
Lemma YcTq addr val off q:Yzh(strlit "h")addr=Some off ->off<248 ->YcTo q ->YcTo(Seq(Store addr val)q).
Proof.
intros Offset Small Tail F s t h r M H B E.
destruct(YcY _ _ _ _ _ _ E)as(u&S&R).
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ S));exact H).
destruct(Tail F u t h r(YI _ _ _ _ S M)Hu B R)as(pre&last&At&Run&Hp&Pl&Kept).
exists pre,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|].
split;[exact Run|];split;[exact Hp|];split;[rewrite Pl,(proj1(Ybl _ _ _ _ S));reflexivity|];intros a Lo;rewrite Kept by exact Lo.
exact(proj1(record_store _ 248 addr val off Offset Small F s u None h a M H B Lo S)).
Qed.
Lemma YcTr k sh args q:k<>strlit "h" ->k<>strlit "pl" ->YcTo q ->YcTo(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne Npl Tail F s t h r M H B E.
destruct(Yzo _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&v&z&end_&Args&L&_&Call&Cont&Run).
rewrite(proj1 M)in L;pose proof(Ybn5 _ _ _ _(dec_clock s)_ _ L(proj1 M)Call)as Mem.
lazymatch type of Run with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Hb:Ya bound(strlit "h")h)by(apply Yat;[exact Ne|exact H]).
destruct(Tail F bound end_ h r(YI _ _ _ _ Call M)Hb B Run)as(pre&last&At&Pay&Hp&Pl&Keep).
exists pre,last;split;[eapply reached_trans;eassumption|];split;[exact Pay|];split;[exact Hp|];split.
- rewrite Pl;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a Lo;rewrite Keep by exact Lo;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Definition YcTs:=match byte_tail with Seq _ q=>q|_=>panLang.Skip end.
Theorem YcTt:YcTo YcTs.
Proof.
unfold YcTs,byte_tail,marked_tail;cbn[prefix_target Yb8s Ygh Yh guestFn_payload_header body].
repeat first[exact YcTp|eapply YcTq;[reflexivity|vm_compute;reflexivity|]|apply YcTr;[discriminate|discriminate|]].
Qed.
End Qhe.
Module QaNt.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qec QJ QaHL QaN QQ Qrd QaM Qdc Qbb Qph.
Definition YcTu:=match Ygh with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Definition YcTv:=match YcTu with Seq _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Definition YcTw(p:prog 64):=forall F(s t:state 64 F)hdr a,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->w2n a+8<=w2n hdr ->evaluate(p,s)=(None,t) ->locals t=locals s/\globals t=globals s/\memory t a=memory s a.
Lemma YcTx:YcTw(YGo(loc "h")(panLang.Const(n2w 248))).
Proof.
intros F s t hdr a M H B Lo E.
destruct(YQd s t(loc "h")(panLang.Const(n2w 248))hdr 248(proj1 M)H eq_refl eq_refl B E)as(L&G&Mem).
exact(conj L(conj G(Mem a(or_introl Lo)))).
Qed.
Lemma YcTy addr val off:Yzh(strlit "h")addr=Some off ->off<248 ->YcTw(Store addr val).
Proof.
intros Offset Small F s t hdr a M H B Lo E;destruct(record_store _ 248 addr val off Offset Small F s t None hdr a M H B ltac:(lia)E)as(Mem&G).
exact(conj(proj1(Ybl _ _ _ _ E))(conj G Mem)).
Qed.
End QaNt.
Module QaNu.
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
Import QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qec QJ QaN Qdc Qhe Qbb QaY.
Definition YcTz:=discard "keccak256"[loc "tmp";panLang.Const(n2w 1);loc "oh"].
Example ommers_hash_site:byte_tail=Seq YcTz YcTs.
Proof. reflexivity. Qed.
End QaNu.
Module QaNv.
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
Import QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qae QJ QaN QQ Qad Qax.
Lemma YcU0 {F}(start s t:state 64 F)root key tail n hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail)s ->evaluate(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ globals b=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w n))) /\ w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy/\ evaluate(tail,b)=(Some(panSem.Return ret),fin).
Proof.
intros M Ptr Bound Small Path Run;destruct(Yzo _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&_&Call&Cont&Body).
injection Args as<-. unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
specialize(Room Bound);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end.
split;[exact Cont|];split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|].
split;[exact Gl|];auto.
Qed.
End QaNv.
Module QaNw.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcE QaD Qec QJ QaN QQ QY Qbb.
Import QaNt.
Definition YcU1(p:prog 64):=forall F(s t:state 64 F)ret hdr,mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached p s YcTv u/\mapped u/\locals u=locals s/\globals u=globals s/\ (forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\evaluate(YcTv,u)=(Some(panSem.Return ret),last).
Lemma YcU2:YcU1 YcTv.
Proof. intros F s t ret hdr M H Lo Fit E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YcU3 x q:falls_through x=true ->YcTw x ->YcU1 q ->YcU1(Seq x q).
Proof.
intros Fall Frame Tail F s t ret hdr M H Lo Fit E;destruct(YaE x q s t ret Fall E)as(v&X&R).
destruct(Frame F s v hdr(n2w 0)M H Fit ltac:(exact Lo)X)as(L&G&_).
assert(Hv:Ya v(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F v t ret hdr(YI _ _ _ _ X M)Hv Lo Fit R)as(u&last&At&Mu&Lu&Gu&Keep&End).
exists u,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,X]|exact At]|].
split;[exact Mu|split;[congruence|split;[congruence|split;[|exact End]]]].
intros a Below;rewrite Keep by exact Below;exact(proj2(proj2(Frame F s v hdr a M H Fit Below X))).
Qed.
Theorem YcU4:YcU1 YcTu.
Proof.
unfold YcTu;cbn[Ygh Yh guestFn_payload_header body].
repeat first[exact YcU2|apply YcU3;[reflexivity|first[exact YcTx|eapply YcTy;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End QaNw.
Module QaNx.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaD Qec QJ QaN QQ QY Qdc Qhe QYn Qbb QaY Qcm QaNu.
Theorem YcU5 {F}(s t:state 64 F)ret hdr tmp oh st pad frontier:mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->Yb5 s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->evaluate(Seq Yb8t byte_tail,s)=(Some(panSem.Return ret),t) ->exists pre last,reached(Seq Yb8t byte_tail)s YQn pre/\evaluate(YQn,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hdr/\forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H Tmp Out(St&Pad&As&Ap&Bst&Bp)Fit Bt Bo Of E.
destruct(Yb8x _ _ _ _ _ _ E)as(b&Byte&More).
destruct(YFR(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB&GlB&ByteMem).
rewrite ommers_hash_site in More;destruct(YaE YcTz YcTs b t ret eq_refl More)as(c&Hash&Tail).
pose proof(YI _ _ _ _ Byte M)as Mb;pose proof(YI _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(Yh8 _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
destruct(YcTt F c t hdr ret Mc Hc Fit Tail)as(pre&last&At&Run&Hp&Pl&Mem).
exists pre,last;split.
- eapply reached_trans;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite<-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Run|split;[exact Hp|]];intros a Low Below;rewrite Mem by lia.
rewrite(Ybmq b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End QaNx.
Module QaNy.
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
Import QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qec QJ QaN Qbb QUo QaNt.
Definition YcU6:=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]YcTu.
Definition YcU7:=Dec(strlit "raw")One(Ykf(strlit "pl")0)YcU6.
Definition YcU8:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 8)](Seq Yb8t byte_tail).
End QaNy.
Module Qij.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qec QJ QaN QQ QY Qhe Qbb Qcm QUo QaNt QaNv Qae Qad QaNw QaNx QaNy QcG Qan Qa8 Qdh Qag Qac.
Example header_keeps_block_key:keeps_key(strlit "bs")Ydu Ygh=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcU9 {F}(s t:state 64 F)ret hp st pad:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ycz s hp ->Yb5 s st pad YG ->evaluate(Ygh,s)=(Some(panSem.Return ret),t) ->exists pre last,reached Ygh s YQn pre/\evaluate(YQn,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hp/\Ycz pre hp.
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(Ykf(strlit "si")0)YcU7,s)=(Some(panSem.Return ret),t))in Run.
destruct(YC4 _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YC4 _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcU0 s entry t2 _(strlit "h")YcTu 248 hp ret M Hp Upper eq_refl R2 E2)as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yac hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcU4 F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yn c oh)by(unfold Yn;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcU8,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcU0 b c lastc _(strlit "oh")YcU8 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yac oh(n2w 32))in*.
assert(Hd:Yn d tmp)by(unfold Yn;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcU0 b d lastd _(strlit "tmp") (Seq Yb8t byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb5 e st pad YG)by(unfold Yb5;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcU5 e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached Ygh s YQn pre)by(eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
apply(Yqe s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yaj _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity.
Qed.
End Qij.
Module Qhp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav QbH Qke Qaq Qcg.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qcg Qaq QbH Qav Qfa.
Import alignment.
Import QaS QoF Qfm.
Import Qhe Qec Qrd.
Definition YcUA(p:prog 64):=match p with Seq(panLang.Store a _)_=>bool_decide(Yzh(strlit "h")a=Some 104)|_=>false end.
Example payload_floor_checks:forallb(YaG YcUA writer_family)(functions guestAst)=true/\ check_marks[]Ygh=true/\Yg2 Ygh=true/\ excludes_site YmN YmT Ygh=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcUB {F}(s pre:state 64 F)low:code s=Yi ->YaK low(globals s) ->reached Ygh s YQn pre ->YaK low(globals pre).
Proof.
intros C Floor At;destruct payload_floor_checks as(T&Marks&Pure&No);destruct permanent_sponge_checks as(Closed&_).
refine(YnV Ygh s low C _ YcUA T Marks Pure Floor _ pre At eq_refl).
intros q y args Visit Here;pose proof(YaS _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
Qed.
End Qhp.
Module Qic.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qan QlJ Qcm Qlq QG Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import QtB Qan QlJ Qcm Qec.
Definition YcUC(p:prog 64):=match p with|Dec x One _(Dec y One _(DecCall h One f _ _)) =>bool_decide(x=strlit "pl" /\y=strlit "raw" /\h=strlit "h" /\f=strlit "alloc") |_=>false end.
Example early_header_exclusion:forallb(YaG YcUC YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcUD {F} a b(s u:state 64 F):code s=Yi ->excludes_site YcUC YKB a=true ->reached(Seq a b)s Ygh u ->exists t,evaluate(a,s)=(None,t) /\reached b t Ygh u.
Proof.
intros C Clean Path;destruct(Ya4 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(YaS _ _ early_header_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem YcUE {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Ygh u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x Ygh u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcUD Ygu _ entry u C eq_refl Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcUD Yne _ a u Ca eq_refl T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcUD YnI _ b u Cb eq_refl T2)as(c&Sponge&T3).
exact(Y9K entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qic.
Module QaNz.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaD Qec QJ QaN QQ QY Qhe Qbb QaNv Qad QaS.
Import Qph QaM Qrd Qdc QaNt Qbc.
Fixpoint YcUF(p:prog 64):prog 64:=match p with|Seq _ q|Dec _ _ _ q=>YcUF q|DecCall _ _ f _ q=>if bool_decide(f=strlit "block_rlp_length")then p else YcUF q|_=>panLang.Skip end.
Definition YcUG:=Eval cbn[YcUF YQn]in YcUF YQn.
Definition YcUH p:=forall F(s t:state 64 F)ret hdr,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaK(w2n hdr)(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached p s YcUG u/\evaluate(YcUG,u)=(Some(panSem.Return ret),last) /\ Ya u(strlit "h")hdr/\YaK(w2n hdr)(globals u) /\ forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YcUI:YcUH YcUG.
Proof. intros F s t ret hdr M H Fit Floor E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma YcUJ a v q off:Yzh(strlit "h")a=Some off ->off<248 ->YcUH q ->YcUH(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t ret hdr M H Fit Floor E.
destruct(YaE(panLang.Store a v)q s t ret eq_refl E)as(z&W&Run).
destruct(Ybl _ _ _ _ W)as(L&G).
destruct(More F z t ret hdr(YI _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run)as(u&last&At&End&Hu&Credit&Keep).
exists u,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YcTy a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YcUK k sh e q:k<>strlit "h" ->YcUH q ->YcUH(Dec k sh e q).
Proof.
intros Ne More F s t ret hdr M H Fit Floor E.
destruct(YC4 _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&last&_&_&At&Run).
destruct(More F(set_var k v s)last ret hdr M(Yat s k v _ hdr Ne H)Fit Floor Run)as(z&fin&Site&End&Hz&Credit&Keep).
exists z,fin;split;[eapply reached_trans;[exact At|exact Site]|auto 8].
Qed.
Lemma YcUL k n q:k<>strlit "h" ->n<dimword 64 ->YcUH q ->YcUH(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp&Hp&Low&Hi)E.
destruct(YcU0 s s t _ k q n hp ret M Hp Hi Small(reached_root _ _)E)as(b&last&At&Mb&L&Mem&G&Space&Lim&Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaK(w2n hdr)(globals b))by(exists(Yac hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b last ret hdr Mb Hb Fit Credit Run)as(z&fin&Site&End&Hz&Cz&Keep).
exists z,fin;split;[eapply reached_trans;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.
Lemma YcUM name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->YcUH q ->YcUH(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YGo(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t ret hdr M H Fit(hp&Hp&Low&Hi)E.
destruct(YcU0 s s t _(strlit name)_ n hp ret M Hp Hi ltac:(lia) (reached_root _ _)E)as(b&last&At&Mb&L&Mem&G&Space&Lim&Run).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YaE(YGo(loc name)(panLang.Const(n2w n)))q b last ret eq_refl Run)as(z&Clear&Tail).
destruct(YQd b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yac hp(n2w n)));lia)Clear)as(Lz&Gz&Same).
assert(Credit:YaK(w2n hdr)(globals z))by(exists(Yac hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z last ret hdr(YI _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail)as(u&fin&Site&End&Hz&Cz&Keep).
exists u,fin;split;[eapply reached_trans;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YcUN:YcUH YQn.
Proof.
unfold YQn,Qec.copy_tail;cbn[marked_tail prefix_target Ygh Yh guestFn_payload_header body].
repeat first[exact YcUI|eapply YcUJ;[reflexivity|vm_compute;reflexivity|]|apply YcUK;[discriminate|]|apply YcUM;[discriminate|vm_compute;reflexivity|]|apply YcUL;[discriminate|vm_compute;reflexivity|]].
Qed.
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
Import QN QT QU Qdc QQ QYJ QYI Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa QaZ Qa7c QaD0 QaD1 QdP Qa2l Qgv QqB QbX QP1 Q2k.
Lemma YcUO {F}(s z:state 64 F)src size vs pc ls sh val p:mapped s ->Ya s(strlit "p")p ->w2n p+128<dimword 64 -> (forall v,eval s size=Some v ->exists w,v=ValWord w) ->OPT_MMAP(eval s)[loc "p";src;size]=Some vs ->lookup_code(code s)(strlit "rlp_encode_bytes")vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->exists k,1<=k/\w2n p+k<=YbHD p/\val=ValWord(n2w k) /\globals z=globals s/\ forall a,w2n a+8<=w2n p ->memory z a=memory s a.
Proof.
intros M P Room Word Args Look Run;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(Word v V)as(n& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbHG entry z _ n val M D N Room Run)as(k&Lo&Hi&Val&G&W).
exists k;split;[exact Lo|split;[exact Hi|split;[exact Val|split;[exact G|intros a Low;apply W;left;exact Low]]]].
Qed.
Definition YcUP src size:=YOT(strlit "rlp_encode_bytes")[loc "p";src;size].
Lemma YcUQ {F} src size cap: (forall(s:state 64 F)v,eval s size=Some v ->exists w,v=ValWord w) ->heapEnd+31<=cap ->cap+128<dimword 64 -> @YQ4 F(Seq(YcUP src size)cursor_advance)cap(cap+9).
Proof.
intros Word Limit Fit s t base top p M P Pos Hp Floor E.
destruct(Ya1 _ _ _ _ E)as(u&B&A).
destruct(YbEc _ _ _ _ B)as(vs&pc&ls&sh&val&z&Args&L&Run& ->).
destruct(YcUO s z src size vs pc ls sh val p M P ltac:(lia) (Word s)Args L Run)as(k&Lo&End& -> &G&W).
destruct(YbEd s z t p k P A)as(Q&Gt&Mt);unfold YbHD in End.
exists(p+n2w k)%w;split;[exact Q|rewrite Yo by lia;split;[lia|split;[congruence|intros a Low;rewrite Mt;apply W;lia]]].
Qed.
Lemma YcUR {F} e cap:cap+56<dimword 64 -> @YQ4 F(Seq(YOT(strlit "rlp_put_u256")[loc "p";e])cursor_advance)cap(cap+33).
Proof.
intros Fit s t base top p M P Pos Hp Range E.
apply(YbgX e cap Fit s t base top p M P Pos Hp Range).
destruct(Ya1 _ _ _ _ E)as(u&Call&Step);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
assert(Equal:evaluate(YbEP e,s)=evaluate(YOT(strlit "rlp_put_u256")[loc "p";e],s)).
{ unfold YbEP,YOT;rewrite(evaluate_eqn(panLang.Call _(strlit "tx_put_u256")_)),(evaluate_eqn(panLang.Call _(strlit "rlp_put_u256")_));cbn[evaluate_body].
rewrite(proj1 M);destruct(OPT_MMAP _ _)as[vs|];[|reflexivity];cbn[option.OPTION_BIND];unfold lookup_code.
assert(A:FLOOKUP Yi(strlit "rlp_put_u256")=FLOOKUP Yi(strlit "tx_put_u256"))by(vm_compute;reflexivity).
rewrite A;reflexivity. }
rewrite Equal,Call;exact Step.
Qed.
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
Import QN QT QU Qdc Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa QaCu QmY QdP Qa2l Qax QoK Qgv Qaz Qa1 QaD QqB QbX.
Definition YcUS:=match declaration_named(strlit "payload_len")(Yh guestFn_encode_header)with|Some p=>p|None=>Skip end.
Lemma YcUT {F} (s t:state 64 F) (base:word 64)ret:code s=Yi ->Ya s(strlit "buf")base ->w2n base+20<dimword 64 ->evaluate(YcUS,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&u&Sub&Run& ->).
destruct(Yx1 _ _ _ _ Sub)as(len& ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s)in*.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&h&z&last&Args&Look&Measure&Next& ->).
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
assert(B10:w2n(base+n2w 9)%w=w2n base+9)by(apply Yo;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st)in*end.
assert(S:Ya at_start(strlit "start")dst)by(unfold at_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"])_ _ _ _ eq_refl Tail)as(a&Call&After).
destruct(YbM _ _ _ _ _ Call Logic.I)as(args&hd&hs&sh&rv&done_&A&Look&Header&_& ->).
cbn[OPT_MMAP loc eval]in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len"))as[v|]in A;[injection A as<-|discriminate A].
assert(Ca:code at_start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
assert(Fh:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st)in*end.
assert(D:Ya he(strlit "dst")dst)by(unfold he,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfu he done_ dst rv Ca D ltac:(lia)Header)as(k&_&_&Gh&Mem).
rewrite evaluate_eqn in After;cbn[evaluate_body]in After.
destruct(eval(set_locals(locals at_start)done_)_)as[res|]in After;[|discriminate After];destruct(_<=? _)in After;[injection After as _<-|discriminate After].
split;[exact(eq_trans Gh(f_equal snd Data))|intros addr Low].
change(memory done_ addr=memory s addr);assert(Safe:w2n addr+8<=w2n dst)by lia.
exact(eq_trans(Mem addr(or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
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
Import QN QT QU QQ QYI Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ QcE QaD0 Qad QaO QaD1 QdP Qa2l QaD2 Qgv Qaz QqB QbX Qc8 QaD5 QaO0 QaO1.
Definition YcUU {F} cmd cap:=forall(s t:state 64 F) (base top p:word 64)ret,mapped s ->Ya s(strlit "buf")base ->Ya s(strlit "p")p ->w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma YcUV {F} head tail a b:@YaXR F head ->(forall(s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "buf")=FLOOKUP(locals s)(strlit "buf")) -> @YQ4 F head a b ->@YcUU F tail b ->@YcUU F(Seq head tail)a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(YdE _ _ _ _ _ No E)as(u&H&End).
destruct(Head s u base top p M P Pos Hp Range H)as(q&Q&B&G&Mem).
assert(Bu:Ya u(strlit "buf")base)by(unfold Ya;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret(YI _ _ _ _ H M)Bu Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(Gt&K).
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma YcUW {F} head tail a b:@YaXR F head ->framed(strlit "buf")head=true -> @YQ4 F head a b ->@YcUU F tail b ->@YcUU F(Seq head tail)a.
Proof. intros No Fr;apply YcUV;[exact No|intros s t E;exact(Ybf _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma YcUX {F} head tail a b:falls_through head=true ->framed(strlit "buf")head=true -> @YQ4 F head a b ->@YcUU F tail b ->@YcUU F(Seq head tail)a.
Proof. intros Fh;apply YcUW;intros s t v E;exact(YiI _ Fh _ _ _ E). Qed.
Lemma YcUY {F} call tail a b:falls_through call=true ->framed(strlit "buf")call=true -> @YQ4 F(Seq call cursor_advance)a b ->@YcUU F tail b ->@YcUU F(Seq call(Seq cursor_advance tail))a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite Ybh5 in E.
eapply(YcUX(Seq call cursor_advance)tail a b);[cbn[falls_through];rewrite Fall;reflexivity|cbn[framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Definition YcUZ:=match Yh guestFn_encode_header with|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ tail)))=>tail|_=>Skip end.
Local Ltac header_size:=intros st v Read;first[exact(Yhi _ _ _ Read)|injection Read as<-;eexists;reflexivity].
Local Ltac header_pair:=first[apply YcUQ;[header_size|vm_compute;discriminate||reflexivity|vm_compute;reflexivity]|apply Ybge;vm_compute;reflexivity|apply YcUR;vm_compute;reflexivity].
Theorem YcUa {F}:@YcUU F YcUZ(heapEnd+40).
Proof.
unfold YcUZ;cbv beta iota zeta delta[Yh guestFn_encode_header body].
repeat lazymatch goal with|-YcUU(Seq(Call _ ?f ?args)(Seq _ _))_=>eapply(YcUY(Call _ f args));[reflexivity|reflexivity|header_pair|]end.
eapply YcUX;[reflexivity|reflexivity| |].
- eapply YbgZ;[shelve|eapply YbgW;[header_pair|header_pair]].
- intros s t base top p ret M Buf P Pos Hp Range E;apply(YcUT s t base ret(proj1 M)Buf);[change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia|exact E].
Unshelve. vm_compute;discriminate||reflexivity.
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
Import QN QT QU QQ QYJ QYI Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qaa Qad QaO QdP Qa2l Qax Qgv Qa1 QaD QqB QbX Q2k QaO0 QaO2 Qae.
Theorem YcUb {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_header,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 1024))) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ptr Ok E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Alloc&Run& ->).
cbn[OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 1024)v(proj1 M)eq_refl Alloc)as(base&At&Room&Limit& -> &Mem&Glob)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;unfold Yn in Ptr;rewrite Ptr in At;injection At as<-.
set(top:=Yac hp(n2w 1024))in*;specialize(Room Ok);change(w2n hp+1024<=w2n top)in Room.
lazymatch type of Run with evaluate(_,?en)=_=>set(buf:=en)in*end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p&u&V&Bind& ->).
change(eval buf(increment(strlit "buf")(n2w 9))=Some p)in V.
rewrite(Ybh buf(strlit "buf")hp(n2w 9)Buf)in V;injection V as<-.
set(p:=(hp+n2w 9)%w)in*;set(first:=set_var(strlit "p")(ValWord p)buf)in*.
assert(P:Ya first(strlit "p")p)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mf:mapped first)by(exact(YI _ _ _ _ Alloc M)).
assert(Pos:w2n p=w2n hp+9)by(unfold p;apply Yo;pose proof(w2n_lt top);lia).
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(args&fn&params&sh&val&mid&done_&A&Look&Byte&Body& ->).
destruct(YcUO first mid _(panLang.Const(n2w 32))args fn params sh val p Mf P ltac:(change(w2n Yy)with 2952790016 in Ok;change(dimword 64)with 18446744073709551616;lia)ltac:(intros x[= <-];eexists;reflexivity)A Look Byte)as(k&Lo&End& -> &G&Older).
lazymatch type of Body with evaluate(_,?en)=_=>set(width:=en)in*end.
destruct(YaE cursor_advance YcUZ width done_ ret eq_refl Body)as(next&Advance&R).
destruct(YbEd first mid next p k P Advance)as(Q&Gn&Mn).
assert(Bn:Ya next(strlit "buf")hp).
{ unfold Ya;rewrite(Ybf(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I).
unfold width,first;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(H:globals next=globals s|+ (strlit "heap_ptr",ValWord top))by(exact(eq_trans Gn(eq_trans G Glob))).
assert(Mnxt:mapped next)by(exact(YI _ width _ _ Advance(YI _ _ _ _ Byte Mf))).
assert(Space:w2n Yy+512<heapEnd/\heapEnd+512<dimword 64)by(split;vm_compute;reflexivity).
assert(Cap:w2n p+k<=heapEnd+40)by(unfold YbHD in End;lia).
assert(Qn:w2n(p+n2w k)%w=w2n p+k)by(apply Yo;lia).
destruct(YcUa next done_ hp top _ ret Mnxt Bn Q ltac:(lia)ltac:(rewrite H,FLOOKUP_UPDATE;reflexivity)ltac:(lia)R)as(Gt&W).
split;[exact(eq_trans Gt H)|intros addr Low;change(memory done_ addr=memory s addr);rewrite W,Mn by exact Low;rewrite Older by lia;change(memory z addr=memory s addr);rewrite Mem;reflexivity].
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
Import QN QT QU Qdc QQ QfB Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qad QdP Qa2l Qax Qgv QaD QqB QbX QaO2 Qae.
Import alignment.
Import Qak QaO3 QaP Qd6 Qn3 QaY.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Import Qbf.
Definition YcUc:=match Yh guestFn_block_rlp_length with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ r))=>r|_=>Skip end.
Example length_reads_checked:arithmetic_read_only(arithmetic_reader 8)YcUc=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcUd {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_block_rlp_length,s)=(Some(panSem.Return ret),t) ->Yn t hp/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YOe L)as ->.
destruct(Ymd(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&enc&ps&sh&v&mid&end_&_&Find&Encode&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_header")=Some([(strlit "h",One)],(Yh guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(YcUb(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G&W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
change(evaluate(Seq(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YcUc,entry)=(Some(panSem.Return ret),end_))in Tail.
destruct(YaE(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])YcUc entry end_ ret eq_refl Tail)as(r&Release&End).
assert(C:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(Mark:Ya entry(strlit "mark")hp)by(unfold entry,marked,Ya;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVM entry r hp C Mark Release)as(_&Mem&Gr).
pose proof(YdA _(Yb2 8)YcUc length_reads_checked r end_ _(eq_trans(evaluate_code_invariant _ _ _ _ Release)C)End)as Data.
pose proof(f_equal fst Data)as E;change(memory end_=memory r)in E;pose proof(f_equal snd Data)as Gl;change(globals end_=globals r)in Gl.
split;[change(FLOOKUP(globals end_)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,Gr,FLOOKUP_UPDATE;reflexivity|].
intros a Low;change(memory end_ a=memory s a);rewrite E,Mem;exact(W a Low).
Qed.
End QaO4.
Module QhD.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN Qax Qab QU.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YLm {F} root(start s t:state 64 F)key sh f args q ret:reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ reached root start q(set_var key v(set_locals(locals s)mid)) /\ evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros At Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&mid&last&A&L&Get&End&Exit).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&Visit&Get1&Post&End1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;reflexivity]]]]]].
Qed.
Lemma Yj6 {F}(s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->Yl t=Yl s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_<=? 32);[intros[=_<-];reflexivity|discriminate].
Qed.
Open Scope N_scope.
Lemma YcUe {F} root(start s t:state 64 F)key sh f arg p val psh ret:reached root start(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)))s ->FLOOKUP(code s)f=Some([(strlit "addr",One)],(p,psh)) ->Ya s arg val ->evaluate(DecCall key sh f[Var Local arg](panLang.Return(Var Local key)),s)=(Some(panSem.Return ret),t) ->exists en fin v,reached root start p en/\Ya en(strlit "addr")val/\Yl en=Yl s/\ evaluate(p,en)=(Some(panSem.Return v),fin) /\Yl t=Yl fin.
Proof.
intros At Decl K Run;destruct(YLm _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&v&mid&last&A&L&Visit&Body&_&End&Exit).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in K;rewrite K in A;injection A as<-.
unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,mid,v end;split;[exact Visit|split;[reflexivity|split;[reflexivity|split;[exact Body|]]]].
rewrite Exit,(Yj6 _ _ _ _ End);reflexivity.
Qed.
End QhD.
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
Import QN QT QU Qdc QQ QfB Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ QaZ Qad QdP Qa2l Qax Qgv QaD QqB QbX QaO2 Qae.
Import alignment.
Import Qak QaO3 QYn Qcm Qf7 QaG9 QaP Qd6 Qn3 QGj QaY.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Theorem YcUf {F}(s t:state 64 F)hp st pad frontier out ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_header_hash,s)=(Some(panSem.Return ret),t) ->Yn t hp/\forall frame,owned_below frame hp ->YyR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M H Cap(St&Pad&As&Ap&Gap&Room)Out Fit Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&mark&z&last&_&L&Read&Body& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YOe L)as ->.
destruct(Ymd(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark H Read)as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&enc&ps&sh&v&mid&end_&_&Find&Encode&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_header")=Some([(strlit "h",One)],(Yh guestFn_encode_header,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak marked _ _ _ _ _ _ _ _(proj1 M)Fn Find)as ->.
destruct(YcUb(set_locals ps(dec_clock marked))mid hp v M H Cap Encode)as(G&W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YaE digest_header_call _ entry end_ ret eq_refl Tail)as(u&Hash&Done).
destruct(YaE(discard "heap_release"[loc "mark"])_ u end_ ret eq_refl Done)as(r&Release&Exit).
assert(C:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(S:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(P:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals entry)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(O:Ya entry(strlit "out")out)by(unfold Ya,entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(proj1(YyN _ _ _ _ Hash));unfold entry,marked;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVM u r hp(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)Mark Release)as(_&Mem&Gr).
apply YbVU in Exit;subst end_.
split;[change(FLOOKUP(globals r)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gr,FLOOKUP_UPDATE;reflexivity|].
intros frame Below Perm Own;destruct(Ybw7 entry u _ _ _ C Hash)as(n&Len).
change(holds frame(memory r));rewrite Mem.
eapply(Ybmp entry u(encoded_part 0)(encoded_part 1)(loc "out")st pad out n C S P O Len As Ap);[pose proof(w2n_lt pad);lia|pose proof(w2n_lt frontier);lia|exact Fit|exact Hash|exact Perm|].
apply(YbBn frame hp(memory s) (memory entry));[exact W|exact Below|exact Own].
Qed.
End QaO5.
Module QhY.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QJ QaN QQ QY Qhe Qbb Qad QaS QcG Qa8 Qdh Qag Qac.
Import Qdc.
Import asm.
Import QaNz QaO4 QhD QbJ Qak QcW.
Local Opaque guestAst Yi evaluate.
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
Theorem YcUg {F}(s t:state 64 F)hp ret:mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yy ->Ycz s hp ->YaK(w2n hp)(globals s) ->evaluate(YQn,s)=(Some(panSem.Return ret),t) ->exists u fin size,reached YQn s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\ Ya u(strlit "bl")size/\w2n size<=8388608/\YaK(w2n hp)(globals u) /\Ycz u hp.
Proof.
intros M H Hi R Credit E.
destruct(YcUN F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")Ydu YQn=true)by(vm_compute;reflexivity).
assert(Re:Ycz en hp).
{ apply(Yqe s en hp hp R(N.le_refl _));[exact(proj2(Yaj _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YLm _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(YfC v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcUd st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(reached_trans _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
apply(Yqe en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yaj _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End QhY.
Module QhB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhY QUo.
Definition YcUh:list(exp 64):=[Ykf(strlit "pl")32;Ykf(strlit "pl")40;Var Local(strlit "txr")].
Definition Yxx:=match indexed_transactions with Seq _ q=>q|_=>panLang.Skip end.
Example index_transactions_call:indexed_transactions=Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)Yxx.
Proof. reflexivity. Qed.
End QhB.
Module QaO6.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QaZ QQ QYI QaCt Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YcUi(validator address amount:exp 64) :=Seq(Y05 validator) (Seq(Seq(Ybfo address 20)cursor_advance) (Y05 amount)).
Theorem YcUj {F} (s t:state 64 F)p validator address amount:mapped s ->Ya s(strlit "p")p ->w2n p+160<dimword 64 ->evaluate(YcUi validator address amount,s)=(None,t) ->exists n,23<=n<=39/\ Ya t(strlit "p")(p+n2w n)%w/\ globals t=globals s/\ YdS s t(w2n p)n.
Proof.
intros M P Room E.
destruct(Ya1 _ _ _ _ E)as(u&First&Rest).
destruct(Ya1 _ _ _ _ Rest)as(v&Address&Amount).
destruct(Ya1 _ _ _ _ Address)as(z&Call&Advance).
destruct(YbEJ _ _ _ _(proj1 M)P ltac:(lia)First)as(a&A&Pu&Gu&Mu).
assert(U:w2n(p+n2w a)%w=w2n p+a)by(apply Yo;lia).
pose proof(YI _ _ _ _ First M)as M1.
destruct(Ybfp _ _ _ _ _ 20 M1 Pu ltac:(lia)ltac:(rewrite U;lia)Call Advance)as(Pv&_&Gv&Mv&_).
change(Ya v(strlit "p")((p+n2w a)+n2w 21)%w)in Pv.
change(YdS u v(w2n(p+n2w a)%w)21)in Mv.
assert(V:w2n((p+n2w a)+n2w 21)%w=w2n p+a+21)by(rewrite Yo by(rewrite U;lia);lia).
pose proof(YI _ _ _ _ Address M1)as M2.
destruct(YbEJ _ _ _ _(proj1 M2)Pv ltac:(rewrite V;lia)Amount)as(b&B&Pt&Gt&Mt).
exists(a+21+b);split;[lia|split].
- rewrite<- !word_add_n2w, !WORD_ADD_ASSOC;exact Pt.
- split;[congruence|intros x H;rewrite Mt by(rewrite V;lia);rewrite Mv by(rewrite U;lia);apply Mu;lia].
Qed.
End QaO6.
Module Q3g.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import QaO.
Import Ast.
Import QN QT QU QaD QQ Qbb QYI QaO6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcUk:=match Yh guestFn_encode_withdrawal_rlp with|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ rest))) =>rest|_=>Skip end.
Definition YcUl:=match YcUk with|Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ tail))))) =>tail|_=>Skip end.
Lemma YcUm {F} (s u t:state 64 F)a b:evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem YcUn {F} (s t:state 64 F)p ret:mapped s ->Ya s(strlit "p")p ->w2n p+160<dimword 64 ->evaluate(YcUk,s)=(Some(panSem.Return ret),t) ->exists u n,evaluate(YcUl,u)=(Some(panSem.Return ret),t) /\ mapped u/\ FLOOKUP(locals u)(strlit "buf")=FLOOKUP(locals s)(strlit "buf") /\ 23<=n<=39/\ Ya u(strlit "p")(p+n2w n)%w/\ globals u=globals s/\ YdS s u(w2n p)n.
Proof.
intros M P Room Run.
cbv[YcUk Yh guestFn_encode_withdrawal_rlp body]in Run.
do 6(lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>let a:=fresh "head" in let h:=fresh "Step" in destruct(YaE p q st t ret eq_refl Run)as(a&h&Rest);clear Run;rename Rest into Run end).
lazymatch type of Step with evaluate(Call _ _[_;?validator],_)=_=>lazymatch type of Step1 with evaluate(Call _ _[_;?addr;_],_)=_=>lazymatch type of Step3 with evaluate(Call _ _[_;?amount],_)=_=>assert(Fields:evaluate(YcUi validator addr amount,s)=(None,head4))by(unfold YcUi,Y05;repeat first[eassumption|eapply YcUm]);destruct(YcUj _ _ _ _ _ _ M P Room Fields)as(n&B);exists head4,n;split;[exact Run|split;[exact(YI _ _ _ _ Fields M)|split;[exact(Ybf(strlit "buf") (YcUi validator addr amount)eq_refl _ _ _ Fields Logic.I)|exact B]]]end end end.
Qed.
End Q3g.
Module QQM.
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
Import QN QQ Qax Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB.
Lemma YcUo {F}(s t:state 64 F)key e tail(size hp:word 64):mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s e=Some(ValWord size) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(None,t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yac hp size) /\w2n hp+w2n size<=w2n(Yac hp size) /\w2n(Yac hp size)<=w2n Yy/\ evaluate(tail,b)=(None,fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac hp size)) /\t=YcU s fin key.
Proof.
intros M H Fit V E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z size val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl(conj Gl eq_refl)))))).
Qed.
End QQM.
Module QaO7.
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
Import QN QT QU QQ Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QGk QaY QaDB Qd8 Qk1 Qaz QeT.
Definition YcUp:exp 64:=Panop Mul[loc "cnt";loc "sz"].
Definition YcUq:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YcUp].
Theorem YcUr {F}(s t:state 64 F)blob len:mapped s ->Ya s(strlit "blob")blob ->eval s YcUp=Some(ValWord len) ->w2n blob<=scratchStart ->evaluate(YcUq,s)=(None,t) ->w2n len<=heapEnd+31/\locals t=locals s/\globals t=globals s/\YdS s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yo;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YBQ YcUq eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(Yh8 _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";YcUp]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(loc "p"))as[v|]in Args;[injection Args as<-|discriminate].
rewrite(proj1 M)in Look;destruct(YbiZ _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(YbhM en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite<-Pos;apply(QeT.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (loc "p")YcUp(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaO7.
Module QaO8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition YcUs(f:N->N->N)(x y:option N):option N:=match x,y with Some a,Some b=>Some(f a b)|_,_=>None end.
  Fixpoint counter_ceiling(key:mlstring)(p:prog 64):option N:=match p with|Seq a b=>YcUs N.add(counter_ceiling key a)(counter_ceiling key b) |If _ a b=>YcUs N.max(counter_ceiling key a)(counter_ceiling key b) |Dec name _ _ q|DecCall name _ _ _ q=>if decide(name=key)then None else counter_ceiling key q|_=>counter_effect key p end.
End QaO8.
Module QaO9.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO8.
Definition YcUt:=match Yh guestFn_encode_execution_requests with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YcUu:=match YcUt with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition YcUv:=match YcUu with While _ p=>p|_=>Skip end.
Example request_counter_checks:counter_ceiling(strlit "n")YcUv=Some 1/\counter_effect(strlit "i")YcUv=Some 1.
Proof. vm_compute;auto. Qed.
End QaO9.
Module QaOA.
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
Import QN QT QU Qbb Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO9 QaO7 QaM QaH QaZ.
Definition YcUw:=match YcUv with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _(Seq(If _ yes _)_)))))))=>yes|_=>Skip end.
Definition YcUx:=match YcUw with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition YcUy:=match YcUx with Seq _(Seq _ b)=>b|_=>Skip end.
Definition YcUz:exp 64:=Op asm.Add[YcUp;Const(n2w 8)].
Example request_blob_shape:YcUw=DecCall(strlit "blob")One(strlit "alloc")[YcUz]YcUx/\ YcUx=Seq(StoreByte(loc "blob")(loc "i"))(Seq YcUq YcUy).
Proof. split;reflexivity. Qed.
Lemma YcV0 {F}(s t:state 64 F):locals t=locals s ->eval t YcUp=eval s YcUp.
Proof. intros L;unfold YcUp;cbn[loc eval OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma YcV1 {F}(s t:state 64 F)buf:locals t=locals s|+(strlit "blob",ValWord buf) ->eval t YcUp=eval s YcUp.
Proof. intros L;unfold YcUp;cbn[loc eval OPT_MMAP];rewrite L,!FLOOKUP_UPDATE;reflexivity. Qed.
Theorem YcV2 {F}(s t:state 64 F)base n blob bytes:Ya s(strlit "arr")base ->Ya s(strlit "n")n ->Ya s(strlit "blob")blob ->eval s YcUp=Some(ValWord bytes) ->evaluate(YcUy,s)=(None,t) ->let slot:=(base+n*n2w 16)%w in locals t=locals s|+(strlit "n",ValWord(n+n2w 1)%w) /\globals t=globals s/\ memory t slot=Word blob/\memory t(slot+n2w 8)%w=Word(bytes+n2w 1)%w/\ forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base Nn Blob Bytes Run;cbn zeta.
destruct(Ya1 _ _ _ _ Run)as(u&A&Rest);destruct(Ya1 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybl _ _ _ _ A)as(Lu&Gu);destruct(Ybl _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+n*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de _,s)=_=>assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity)end.
destruct(YbS _ _ _(loc "blob")_ _ D Blob A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de _,u)=_=>assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity)end.
assert(Bu:eval u YcUp=Some(ValWord bytes))by(rewrite(YcV0 s u Lu);exact Bytes).
assert(V:eval u(Op asm.Add[YcUp;Const(n2w 1)])=Some(ValWord(bytes+n2w 1)%w))by(cbn[eval OPT_MMAP];rewrite Bu;reflexivity).
destruct(YbS _ _ _ _ _ _ D' V B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w)by(intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate).
destruct(YcZ _ _ _ _ Adv)as(val&Inc& ->);cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,Nn in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaOA.
Module QaOB.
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
Import QN QT QU QQ Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QQM QaO7 QaOA Qad Qae QaB QaZ.
Theorem YcV3 {F}(s t:state 64 F)hp base n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->evaluate(YcUw,s)=(None,t) ->exists len next,let slot:=(base+n*n2w 16)%w in w2n hp+w2n len+8<=w2n next/\w2n next<=w2n Yy/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\ Ya t(strlit "n")(n+n2w 1)%w/\memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(len+n2w 1)%w/\ forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr Nn E;rewrite(proj1 request_blob_shape)in E.
assert(Valid:exists len,eval s YcUp=Some(ValWord len)).
{ destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&_).
change(OPT_MMAP(eval s)[Op asm.Add[YcUp;Const(n2w 8)]]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;destruct(eval s YcUp)as[[[len]| |]|]eqn:V in Args;try discriminate Args;eauto. }
destruct Valid as(len&Bytes).
assert(A:eval s YcUz=Some(ValWord(len+n2w 8)%w))by(unfold YcUz;cbn[eval OPT_MMAP];rewrite Bytes;reflexivity).
destruct(YcUo s t(strlit "blob")YcUz YcUx _ hp M H Cap A E)as(b&fin&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb&Exit).
rewrite(proj2 request_blob_shape)in Body;destruct(Ya1 _ _ _ _ Body)as(u&Tag&Rest).
destruct(Ya1 _ _ _ _ Rest)as(v&Copy&Pub).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YFR(loc "blob")(loc "i")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu&Gu&Bu).
assert(Bu':Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(U:eval u YcUp=Some(ValWord len))by(rewrite(YcV0 b u Lu),(YcV1 s b hp Lb);exact Bytes).
destruct(YcUr u v hp len(YI _ _ _ _ Tag Mb)Bu' U Cap Copy)as(Small&Lv&Gv&W).
assert(Now:w2n(len+n2w 8)%w=w2n len+8)by(apply Yo;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
assert(Bv:Ya v(strlit "blob")hp)by(unfold Ya;rewrite Lv;exact Bu').
assert(Av:Ya v(strlit "arr")base)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Arr).
assert(Nv:Ya v(strlit "n")n)by(unfold Ya;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Nn).
destruct(YcV2 v fin base n hp len Av Nv Bv ltac:(rewrite(YcV0 u v Lv);exact U)Pub)as(Lf&Gf&C0&C8&Keep).
exists len,(Yac hp(len+n2w 8)%w);cbn zeta;split;[lia|split;[exact Limit|split;[rewrite Gt,Gf,Gv,Gu,Gb;reflexivity|split]]].
- rewrite Exit;apply Ycw;[discriminate|unfold Ya;rewrite Lf,FLOOKUP_UPDATE;reflexivity].
- split;[rewrite Mt;exact C0|split;[rewrite Mt;exact C8|intros a Low X Y;rewrite Mt,Keep by assumption;rewrite W by(left;lia);rewrite Bu by(left;lia);exact(f_equal(fun m=>m a)Mem)]].
Qed.
End QaOB.
Module QaOC.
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
Import QN QT QU QQ Qbb Q3g Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO9 QaOA QaB QaZ Qaj QcY QaO Q3g Qbc.
Definition YcV4:=match YcUv with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a(Seq b(Seq c(Seq d _))))))=>Seq a(Seq b(Seq c d)) |_=>Skip end.
Definition YcV5:=If(Cmp asm.NotEqual(loc "cnt")(Const(n2w 0)))YcUw Skip.
Theorem YcV6 {F}(s t:state 64 F)base n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")n ->evaluate(YcUv,s)=(None,t) ->exists b v:state 64 F,mapped b/\memory b=memory s/\globals b=globals s/\Ya b(strlit "arr")base/\Ya b(strlit "n")n/\ evaluate(YcV5,b)=(None,v) /\memory t=memory v/\globals t=globals v/\ (forall x,Ya v(strlit "n")x ->Ya t(strlit "n")x).
Proof.
intros M Arr Nn Run.
do 3(let x:=fresh "value" in let u:=fresh "out" in destruct(YdV _ _ _ _ _ _ Run)as(x&u&_&Next& ->);clear Run;rename Next into Run).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
do 4(let u:=fresh "phase" in let a:=fresh "Guard" in destruct(Ya1 _ _ _ _ Run)as(u&a&Next);clear Run;rename Next into Run).
destruct(Ya1 _ _ _ _ Run)as(v&Choose&Inc).
assert(Width:evaluate(YcV4,entry)=(None,phase2))by(unfold YcV4;repeat first[eassumption|eapply YcUm]).
pose proof(Ygj no_reads YhD YcV4 eq_refl entry phase2 None(proj1 M)Width)as Data.
destruct(YcZ _ _ _ _ Inc)as(x&_& ->).
exists phase2,v;split;[exact(YI _ _ _ _ Width M)|split;[exact(f_equal fst Data)|split;[exact(f_equal snd Data)|split]]].
- unfold Ya;rewrite(Ybf(strlit "arr")YcV4 eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Arr.
- split;[unfold Ya;rewrite(Ybf(strlit "n")YcV4 eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn|].
split;[exact Choose|split;[reflexivity|split;[reflexivity|]]].
intros w W;do 3(apply Ycw;[discriminate|]);apply Yat;[discriminate|exact W].
Qed.
End QaOC.
Module QOd.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlJ Qav Qc4 QaS ProtectedGlobal QaN.
Import extra.
Import Parameters.
Import Qj3 Qlq Qbq Qas QxO Qbo QG QdV QaKq Qe2.
Example block_index_workspace_checks:List.forallb(YaG YIV YHG)(functions guestAst)=true/\ List.forallb(YaG YIV writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcV7 {F} a b(s u:state 64 F)p:code s=Yi ->YIV(Seq a b)=false ->excludes_site YIV YHG a=true ->YIV p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaS _ _(proj1 block_index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcV8 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YIV p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaK(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcV7 Ygu _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(YcV7 Yne _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcV7 YnI _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcV7 mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcV7 YDX _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YzW ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvQ _ YJD ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yne a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnI b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHY d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YIV(proj2 block_index_workspace_checks)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcG;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaj _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QOd.
Module QHy.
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
Import QN QT QQ QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG.
Import Qhi Qgq QY Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QaD QeE Qag Qfw QxC Qde QGe Qbk QGq QGr QGx Qfv QaN Qcm.
Import Qdh Qe2 Qac Qdp QOd QdV.
Theorem YcV9 {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists key bs,FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yg9 _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YcV8 start u YP2 M Base eq_refl Visit)as(key&Startup&_&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Yl8(strlit "bs")80)YCc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytl u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysm _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists key,bs;split;[exact Startup|];split;[|exact Low];rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCc,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End QHy.
Module QLK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa8 QbN QbG Qgu Qaz Qak QQ Qdk QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdh QHy QdV.
Theorem YcVA input ctxt s0 k st p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->reached YeB st p u ->exists key bs,FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcV9 start _ _ _ M(Yab _ _ _ D)E Run)as(key&bs&Key&Bs&Bound).
exists key,bs;split;[exact Key|split;[|exact Bound]].
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1(path_mapped _ _ _ _ M Site)) (proj2 block_pointer_after_init)To));exact Bs.
Qed.
End QLK.
Module QaOD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qbg QQ QaV QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QdV QLK Qw2 QaKr.
Definition YcVB(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "klen" /\ f=strlit "rlp_encode_word")|_=>false end.
Definition YcVC f:=YOC f&&negb(bool_decide(f=strlit "build_mpt_indexed" \/f=strlit "payload_header")).
Example index_row_after_init_checks:forallb(cut_entry Yd7 YcVB YcVC)(functions guestAst)=true/\ Yft Yd7 YcVB YcVC QG.entry_call=true/\ Yft Yd7 YcVB YcVC Yhf=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcVD input ctxt s0 k row:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhf row ->exists key bs,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals row)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Seen;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct index_row_after_init_checks as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Seen)as(q&st&Mark&Reach&Sub).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcVA input ctxt s0 k st Yhf row D Reach Sub)as(key&bs&K&B&Low).
destruct(YcHb start row Yhf M(Yab _ _ _ D)eq_refl Seen)as(actual&A&Here&_).
change(FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key))in K;rewrite A in K;injection K as<-.
exists actual,bs;auto.
Qed.
End QaOD.
Module QaOE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QHd Qa1 QeT QfB Qd8 QaD Qk1.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition empty_digest_copy:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)].
Definition nonempty_root_hash:=match Yh guestFn_mpt_root with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros C H Root Out Fit Eval;destruct(returned_decl _ _ _ _ _ _ _ Eval)as(v&last&Read&Tail& ->).
destruct(YcFV s v Read)as(m&old&Key&Cell& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-.
rewrite Root in Cell;injection Cell as<-.
set(entry:=set_var(strlit "root")(ValWord(n2w 0))s)in*.
assert(K:Ya entry(strlit "root")(n2w 0))by(unfold Ya,entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite K in Tail.
change(match evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry)with|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(nonempty_root_hash,z)end=(Some(panSem.Return ret),last))in Tail.
destruct(evaluate(Seq empty_digest_copy(panLang.Return(panLang.Const(n2w 0))),entry))as[[r|]z]eqn:Done in Tail.
- injection Tail as -> <-.
destruct(YaE empty_digest_copy(panLang.Return(panLang.Const(n2w 0)))entry z ret eq_refl Done)as(u&Copy&End).
destruct(Ymd u z(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
assert(D:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(QeT.copy_call_range entry u(Var Local(strlit "out")) (Var Global(strlit "empty_trie_root")) (panLang.Const(n2w 32))dst 32 C D eq_refl eq_refl Fit Copy)as Same.
split;[|intros a Away;apply Same;exact Away].
exact(Qk1.globals_check_sound _ YBQ empty_digest_copy eq_refl entry u None C Copy).
- rewrite(evaluate_eqn(Seq _ _))in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate in Done.
destruct(evaluate(empty_digest_copy,entry))as[[r|]mid];[discriminate|rewrite(evaluate_eqn(panLang.Return _))in Done;cbn[evaluate_body eval]in Done;discriminate].
Qed.
End QaOE.
Module QaOF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import QaOE.
Definition empty_digest_copy:=QaOE.empty_digest_copy.
Definition nonempty_root_hash:=QaOE.nonempty_root_hash.
Theorem empty_index_root_around {F}(s t:state 64 F)handle dst ret:code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof. exact(QaOE.empty_index_root_around s t handle dst ret). Qed.
Theorem YcVE {F}(s t:state 64 F)handle dst ret:code s=Yi ->Ya s(strlit "m")handle ->memory s handle=Word(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros C H R O Fit Run;destruct(empty_index_root_around s t handle dst ret C H R O Fit Run)as(G&Frame).
split;[exact G|intros a Low;apply Frame;left;exact Low].
Qed.
End QaOF.
Module QaOG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QcG Qan.
Open Scope N_scope.
Section Frame.
Context(track:bool).
Definition Yj2 {F}(s:state 64 F)(hp:word 64):=if track then Ycz s hp else True.
Lemma Y6A {F}(s t:state 64 F)(hp next:word 64):Yj2 s hp ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yj2 t next.
Proof.
unfold Yj2;destruct track;[apply Yqe|auto].
Qed.
End Frame.
End QaOG.
Module QaOH.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QwY Qaa.
Import Parameters.
Import QmQ QaH Qf1.
Import QaX QAd QaM QbJ QyZ QPO QaM8 QaH QwY.
Lemma YcVF(track:bool) {F}(s t:state 64 F)h hp live kinds node offsets p ret hdr:Ydo s h hp live kinds ->live node -> (forall off,List.In off offsets ->off+8<=YcX(kinds node)) ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(p,s)=(ret,t) ->globals t=globals s ->YvP(YcKT node offsets)(memory s)(memory t) ->(Yj2 track)t hdr.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&_)In Off Le Table E G W.
specialize(Above node In);pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Lim.
apply((Y6A track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply W;intros(i&Member&Eq);specialize(Off i Member).
apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
Theorem YcVG(track:bool) {F}(s t:state 64 F)h hp live kinds br i child a rhs hdr:Ydo s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->eval s a=Some(ValWord(QwY.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) -> (Yj2 track)t hdr.
Proof.
intros Pool In K I Le Table A R E.
destruct(Ybl _ _ _ _ E)as(_&G).
apply((YcVF track)s t h hp live kinds br[32+i*8] (panLang.Store a rhs)None hdr Pool In);[|exact Le|exact Table|exact E|exact G|].
- intros off[<-|[]];rewrite K;change(32+i*8+8<=176);lia.
- destruct(YbS s t a rhs _ _ A R E)as(_&_&Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End QaOH.
Module QaOI.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QaLV QaKO QaOH.
Theorem YcVH(track:bool) {F}(s t:state 64 F)h hp live kinds br v vl ptr size hdr:Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s v ptr ->Ya s vl size ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(YcDW(strlit "br")v vl,s)=(None,t) ->(Yj2 track)t hdr.
Proof.
intros Pool In Kind Br V L Low Table Run;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&Blocks&Graph&_).
destruct(Ya1 _ _ _ _ Run)as(u&A&B).
destruct(YcJB s u t(w2n hp)kinds live br(strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia)Blocks In Kind Graph Br V L A B)as(Post&G&Loc&Away).
assert(W:QaP.YvP(QaM8.YcKT br[160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
apply((YcVF track)s t h hp live kinds br[160;168] (YcDW(strlit "br")v vl)None hdr Pool In);try assumption.
intros off[<-|[<-|[]]];rewrite Kind;cbn;lia.
Qed.
Definition YcVI {F} := @YcVH true F.
End QaOI.
Module QaOJ.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QXt Qax QyZ QPO QaMB QaKN QaKM QaMD QEv QVo QaOH.
Theorem YcVJ(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl key len ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YcDV lf k l v vl)s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->Ya s k key ->Ya s l len ->Ya s v ptr ->Ya s vl size ->lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->Yeb s h hp live kinds key len ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(YcDV lf k l v vl,s)=(None,t) ->(Yj2 track)t hdr.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Low Table Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Enter&Alloc&_&Site&Write& ->).
cbn[YcDU extra.OPT_MMAP eval]in Args;rewrite K,L,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")(key+n2w 1)%w/\Ya en(strlit "nlen")(len-n2w 1)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni&Ln&Pt&Sz).
pose proof Pool as(out0&dst0&sec0&Hp0&_&_&Room0&_).
destruct(YMy start en(Yh guestFn_node_new_leaf)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite Hp0 in Ptr;injection Ptr as<-.
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])en)by(intros q[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3C en z hp ret(YJ _ _(proj1 M)_ _ Enter)Hp0 Cap Sc Alloc)as(_&_&_&Gl&Away).
assert(Tz:(Yj2 track)z hdr).
{ apply((Y6A track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(YcKY start en z h hp live kinds _ _ ptr size ret M B Enter Pool(YcKd s h hp live kinds key len Nz Buf)Ni Ln Pt Sz Alloc)as(-> &New&Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Keys:Ya after lf hp/\Ya after(strlit "br")br/\Ya after k key).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf&N&Key).
destruct(Keep key len Buf)as((Alt&_) &_);destruct Alt as[Bad|(Fit&Bytes)];[contradiction|].
assert(Pos:0<w2n len)by(destruct(N.eq_dec(w2n len)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0)in Bytes.
destruct(YboF after key Bytes)as(i&I&Byte).
pose proof(YcDS after _ _ br key i N Key Byte)as Addr.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (FitOld&_) &_).
assert(Old:forall n,live n ->Yf4 kinds hp leaf_block n=kinds n).
{ intros n H;unfold Yf4;destruct(decide _)as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
exact((YcVG track)after u h(Yac hp(n2w 64))(fun x=>live x \/x=hp)(Yf4 kinds hp leaf_block)br i hp _(Var Local lf)hdr New(or_introl In) (eq_trans(Old br In)Kind)I Low Tz Addr Leaf Write).
Qed.
End QaOJ.
Module QaOK.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn Qf1.
Import QaX QAd QbJ QXt QyZ QPO QdA QaMB QaKP QMc QaD QaKS QaOJ QaOI QaMF.
Lemma YcVK(track:bool) {F}(start s t:state 64 F)h hp live kinds br lf k l v vl hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(YXj lf k l v vl)s ->Ydo s h hp live kinds ->live br ->kinds br=branch_block ->Ya s(strlit "br")br ->lf<>strlit "br" ->lf<>k ->YcKg s h hp live kinds k l v vl ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(YXj lf k l v vl,s)=(None,t) ->(Yj2 track)t hdr.
Proof.
intros M B Site P In Kind Br FB FK(key&len&ptr&size&K&L&V&VL&Buf)Low Table Run.
pose proof(branch_guard s l len(n2w 0)L)as G;unfold YXj in Site,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(Yrb _ _ _ _ G)in Run;exact((YcVH track)s t h hp live kinds br v vl ptr size hdr P In Kind Br V VL Low Table Run).
- rewrite(Ym2 _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ _ _ G))as Side.
eapply((YcVJ track)start s t h hp live kinds br lf k l v vl key len ptr size hdr);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.
Theorem YcVL(track:bool) {F}(start s t:state 64 F)h hp live kinds ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->Ydo s h hp live kinds ->YcKg s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->YcKg s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(split_body,s)=(Some(panSem.Return ret),t) -> (Yj2 track)t hdr.
Proof.
intros M B At Pool First Second Low Table Run.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Alloc&_&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(out&dst&sec&H0&_&_&Room&_).
destruct(YMy start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGo en z hp val(YJ _ _(proj1 M)_ _ Enter)H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tz:(Yj2 track)z hdr).
{ apply((Y6A track)en z hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(YcKX start en z h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Loc:forall name w,name<>strlit "br" ->Ya s name w ->Ya entry name w).
{ intros name w Ne W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:Ya entry(strlit "br")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=YXj(strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=YXj(strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u))in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))))entry)in Site.
destruct(YaE one _ entry u ret eq_refl Tail)as(x&A&T1).
destruct(YaE two _ x u ret eq_refl T1)as(y&B2&End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _))as At2.
set(h0:=Yac hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=Yf4 kinds hp branch_block).
assert(R:live0 hp)by(right;reflexivity).
assert(T:ks0 hp=branch_block)by(unfold ks0,Yf4;destruct(decide _);congruence).
assert(F1:YcKg entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply YcKi;[exact First| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:YcKg entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcKi;[exact Second| |exact Keep];intros name w[<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
pose proof((YcVK track)start entry x h h0 live0 ks0 hp _ _ _ _ _ hdr M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 Low Tz A)as Tx.
destruct(YcKh start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate)ltac:(discriminate)F1 A)as(h1&live1&ks1&P1&R1&T1' &L1&Old1&Keep1).
assert(Bx:Ya x(strlit "br")hp)by(unfold Ya;rewrite L1;exact Br).
assert(X2:YcKg x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply YcKi;[exact F2| |exact Keep1];intros name w _ W;unfold Ya;rewrite L1;exact W. }
pose proof((YcVK track)start x y h h1 live1 ks1 hp _ _ _ _ _ hdr M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 Low Tx B2)as Ty.
destruct(YcKh start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate)ltac:(discriminate)X2 B2)as(h2&live2&ks2&P2&R2&T2&L2&Old2&Keep2).
assert(By:Ya y(strlit "br")hp)by(unfold Ya;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite By in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
exact Ty.
Qed.
End QaOK.
Module QaOL.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QXt Qax QyZ QPO QaLT QaLS Qa7S QfB.
Theorem YcVM(track:bool) {F}(start s t:state 64 F)h hp live kinds nib len child ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_ext)s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->YfG live child ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->(Yj2 track)t hdr.
Proof.
intros M B Site Pool(Data&Low)Ni Ln Ch Valid Le Table Run.
pose proof Pool as(out&dst&sec&Hp&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YMy start s(Yh guestFn_node_new_ext)M B eq_refl Site)as(base&Ptr&_&Cap&_);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
assert(Sc:Yzs(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaAR s t hp ret C Hp Cap Sc Run)as Fresh.
destruct Fresh as(_&_&_&Gl&Away).
apply((Y6A track)s t hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Away;left;lia].
Qed.
Definition YcVN {F} := @YcVM true F.
Theorem YcVO(track:bool) {F}(start s t:state 64 F)h hp live kinds x y z nib len child ret hdr:let args:=[x;y;z]in let call:=panLang.Call None(strlit "node_new_ext")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib len ->YfG live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(call,s)=(Some(panSem.Return ret),t) ->(Yj2 track)t hdr.
Proof.
intros args call M B At Pool Buf Valid X Y Z Le Table E.
destruct(YcJ7 s t _ args ret E)as(vs&pc&ls&rt&u&A&L&Run&MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:(Yj2 track)u hdr ->(Yj2 track)t hdr).
{ intro H;unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E.
destruct(clock s=?0)eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _)in E;[discriminate|];injection E as<-;exact H. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y,Z in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")len/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N&Len&Ch).
apply End;exact((YcVM track)start entry u h hp live kinds nib len child ret hdr M B Site Pool Buf N Len Ch Valid Le Table Run).
Qed.
Theorem YcVP(track:bool) {F}(start s t:state 64 F)h hp live kinds nib pl child ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YYp s ->Ydo s h hp live kinds ->Yeb s h hp live kinds nib pl ->YfG live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(YYp,s)=(Some(panSem.Return ret),t) ->(Yj2 track)t hdr.
Proof.
intros M B At Pool Buf Valid X Y Z Le Table E.
let p:=eval hnf in YYp in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->(Yj2 track)t hdr).
{ intro R;destruct(Ymd s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exact Table. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb8n s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
eapply((YcVO track)start s t h hp live kinds _ _ _ nib pl child ret hdr M B Side Pool Buf Valid X Y Z Le Table Tail).
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaOL.
Module QaOM.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ QPO QMc QaKS QaMF QaLU QaLT Qc8 QaMH QaOK QaOL.
Theorem YcVQ(track:bool) {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJ9 s ->Ydo s h hp live kinds ->Yeb s h hp live kinds ek el ->Yeb s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(YcJ9,s)=(Some(panSem.Return ret),t) ->(Yj2 track)t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 Low Table E.
let p:=eval hnf in YcJ9 in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es YYp,s)=(Some(panSem.Return ret),t))in E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(Yhi _ _ _ P)as(oldp& ->);destruct(Yhi _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcKg en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(Y8I s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcKg en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(Y8I s h hp live kinds rk rl pl Incoming B2)]]]]. }
pose proof((YcVL track)start en z h hp live kinds val hdr M B Enter Pool F1 F2 Low Table Run)as Tz.
destruct(YcKj start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&_&_&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
exact((YcVP track)start after u h next more ks ek pl hp ret hdr M B Site Post(Keep ek pl(YcKn s h hp live kinds ek el pl Old B1)) (or_intror Live)X Y Z Low Tz End).
Qed.
End QaOM.
Module QaON.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB QfY QNa.
Import lemmas.
Import Qsy Qrn QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB QfY Qf1.
Import QaX QAd QbJ QyZ QPO QaMJ QcG QEv QNa Qa6I QaM.
Definition YcVR {F}(u:state 64 F)(parent key level len:word 64):=Ya u Ybv parent/\Ya u(strlit "key")key/\Ya u(strlit "level")level/\Ya u(strlit "klen")len.
Theorem YcVS {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yi ->reached origin start YcDx s ->Ydo s h hp live kinds ->Ycz s hdr ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s Ybv parent ->evaluate(YcDx,s)=(None,t) -> (Ya t(strlit "res")node/\memory t=memory s/\globals t=globals s/\Ydo t h hp live kinds/\Ycz t hdr/\ forall k w,k<>strlit "res" ->k<>strlit "pl" ->Ya s k w ->Ya t k w) \/ (w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(YtO true)u/\ Ydo u h hp live kinds/\Ycz u hdr/\Ya u(strlit "node")node/\ YcVR u parent key level len/\evaluate(YtO true,u)=(None,z) /\t=YcU s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(YBo _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&mid&last&Args&Look&Enter&Run&_&Site&Arm& ->).
pose proof(YJ _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(YPi(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(YHV _ _ _ _ _ _ _ E)as Tick.
assert(Call:QJ.entry_call s(strlit "common_prefix_length")Yb0s pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(Yb0t s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl& -> &Bsl&Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YQU s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&_).
assert(T:Ycz u hdr).
{ apply(Yqe s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u YcDv=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,YcDv;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then(n2w 1:word 64)else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold YcDw in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(Yrb _ _ _ _ Guard)in Arm.
assert(Nu:Ya u(strlit "node")node)by exact N.
rewrite(YMc _ _ _ _ _ Nu Arm);left.
split;[apply Ycw;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply Ycw;[congruence|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(Ym2 _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|auto]]]].
Qed.
End QaON.
Module QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB QjU QfY QNa.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QaB QfY Qf1.
Import QP6 QaX QAd QbJ QyZ QPO QcG QaON.
Definition ext_delete_arm:=match Y7N with If _ _(If _ arm _) =>arm|_=>panLang.Skip end.
Theorem YcVT {F}{origin:prog 64}(start s t:state 64 F)h hp live kinds hdr node seg sl key level len parent:code start=Yi ->reached origin start ext_delete_arm s ->Ydo s h hp live kinds ->Ycz s hdr ->Ya s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s Ybv parent ->evaluate(ext_delete_arm,s)=(None,t) -> (Ya t(strlit "res")node/\Ydo t h hp live kinds/\Ycz t hdr/\ (forall k w,List.In k[strlit "go";strlit "top"] ->Ya s k w ->Ya t k w)) \/ (w2n sl<=w2n(len-level)%w/\exists u z,reached origin start(YtO true)u/\ Ydo u h hp live kinds/\Ycz u hdr/\Ya u(strlit "node")node/\YcVR u parent key level len/\evaluate(YtO true,u)=(None,z)).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(YvJ _ _ _ _ _ _ _ _ At E)as(v&z&Read&At1&R1& ->).
pose proof(Yw2 s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by exact Nd.
destruct(YvJ _ _ _ _ _ _ _ _ At1 R1)as(v&mid&Read2&Site&Run& ->).
pose proof(Yw2 a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
change(reached origin start YcDx en)in Site.
assert(S:Ya en(strlit "seg")seg/\Ya en(strlit "sl")sl/\Ya en(strlit "node")node/\Ya en(strlit "key")key/\Ya en(strlit "level")level/\Ya en(strlit "klen")len).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S&L&N&X&Y&Z).
destruct(YcVS start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R&_&_&P&T&Keep)|(Fit&u&last&A&P&T&N' &Cursor&Call&_)].
- left;split;[repeat(apply Ycw;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w[<-|[<-|[]]]W;repeat(apply Ycw;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last;auto 8].
Qed.
End QaOO.
Module QaOP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QcG QQ QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QcG QPO Qsy QBh.
Definition YcVU:=match Yh guestFn_node_hash with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YcVV {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->reached root start(Yh guestFn_node_hash)s ->Ydo s h hp live kinds ->live node ->Ya s(strlit "node")node ->Ycz s hdr -> (forall u,reached root start YcVU u ->memory u(node+n2w 24)%w=Word(n2w 0) ->Ya u(strlit "node")node ->Ydo u h hp live kinds ->Ycz u hdr ->forall fin,evaluate(YcVU,u)=(Some(panSem.Return ret),fin) ->Ycz fin hdr) ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M At P In Nd T Cold E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yw2 s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVU en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycz last hdr);apply(Cold en Next Cell);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact P|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;exact T.
Qed.
End QaOP.
Module QaOQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qam.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan Qcm QaP.
Import Parameters.
Import QmQ QaH Qf1.
Import QaX QAd QaM QcG Qan Qam QbJ QaY QfB QaT.
Import SourceSemantics.
Import QfB QaD.
Local Opaque guestAst Yi evaluate.
Import QaOP QyZ.
Import QYn QaN ProtectedGlobal Qa2 QaY QaH.
Definition publish_root_digest:=match YcVU with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YcVW {F}(s t:state 64 F)hdr node dst len ret:code s=Yi ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->ret=ValWord dst/\memory t(node+n2w 24)%w=Word dst/\Ycz t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit T E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) (Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(Yh8 _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbS u v _(Var Local(strlit "h"))_ dst(Ybh u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybl _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Ymd v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
apply(Yqe s v hdr hdr T(N.le_refl _)).
- rewrite Gv;exact(YbP(strlit "bs")_(@YbL F _ 6) (discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])eq_refl s u None C Hash).
- rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a S H;rewrite Away by(intro Eq;subst a;lia).
exact(Ybmq s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
End QaOQ.
Module QaOR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QeT.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QcG QQ QbJ QfB QaT.
Import SourceSemantics.
Import QeT Qd8 QfB QaD Qk1.
Local Opaque guestAst Yi evaluate.
Import QMc QaOF QaOP QPO QyZ.
Definition YcVX {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,reached root start YcVU s ->Ydo s h hp live kinds ->live node ->Ya s(strlit "node")node ->memory s(node+n2w 24)%w=Word(n2w 0) ->Ycz s hdr ->evaluate(YcVU,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Theorem YcVY {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->YcVX root start h hdr ->reached root start nonempty_root_hash s ->Ydo s h hp live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Cold At Pool In R Out Low Fit T E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycz z hdr).
{ apply(YcVV root start en z h hp live kinds hdr node val M Enter Pool In N T);[intros u Hit Cell Nu Pu Tu fin X;exact(Cold u fin hp live kinds node val Hit Pu In Nu Cell Tu X)|exact Run]. }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaE copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(Ymd u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
pose proof(QeT.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(Yqe after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qk1.globals_check_sound _ YBQ call eq_refl after u None C Copy);reflexivity end.
Qed.
End QaOR.
Module QaOS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan Qcm QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qax QcG Qan QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOP QyZ Qbw Qae Qax QaOQ.
Definition allocate_root_digest:=match YcVU with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YcVZ {F}(s t:state 64 F)hdr node hp ptr len ret:code s=Yi ->Yb5 s Yc2 Yc1 YG ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->Ycz s hdr ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base T E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdU(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yn s p)in Gp;unfold Yn in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb5 en Yc2 Yc1 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc2));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc1));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
assert(Tab:Ycz en hdr).
{ apply(Yqe s en hdr hdr T(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Glob,FLOOKUP_UPDATE;reflexivity|exact Dz|intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity]. }
destruct(YcVW en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yy);lia)Tab Tail)as(_&_&Fini);exact Fini.
Qed.
End QaOS.
Module QaOT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qsy QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QQ QbJ QaT.
Import SourceSemantics.
Import QaD.
Local Opaque guestAst Yi evaluate.
Import QBh QyZ Qak QnV Qc8 Qa82 Q0y Qdk Qaz.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret: (forall v,eval s x=Some v ->exists w,v=ValWord w) -> (forall v,eval s y=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a& ->);destruct(Y _ eq_refl)as(b& ->);intros[= <- <-];exists a,b;auto.
Qed.
Theorem YcVa {F} (root:prog 64)(start s t:state 64 F)node ret:mapped start ->reached root start(Yh guestFn_node_rlp)s ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\ ((memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s) \/exists en z rv,reached root start(Yh guestFn__node_rlp_fill)en/\Ya en(strlit "node")node/\ en=set_locals(locals en)(dec_clock s) /\memory en(node+n2w 8)%w=Word(n2w 0) /\ evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) /\ memory t=memory z/\globals t=globals z/\memaddrs t=memaddrs z).
Proof.
intros M At Nd E;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 8)%w)as[cached]eqn:Cell;pose proof(Yw2 s node 8 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in*;destruct(Y7A entry last g early later ret eq_refl Run)as(w&G&More)end.
assert(K:Ya entry(strlit "cached")cached)by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Eq;injection G as<-.
2:{ destruct(return_pair_words entry last(Var Local(strlit "cached"))(Yjt 16)ret ltac:(intros v B;cbn[eval]in B;rewrite K in B;injection B as<-;eauto) (Yhi entry _)More)as(a&b& -> & ->);exists a,b;split;[reflexivity|left;auto]. }
apply bool_decide_spec in Eq;subst cached.
lazymatch type of More with context[evaluate(Seq ?test(Seq ?call ?end_),_)]=>change(evaluate(Seq test(Seq call end_),entry)=(Some(panSem.Return ret),last))in More;destruct(YaE test _ entry last ret eq_refl More)as(u&Test&More2);assert(Same:u=entry)by(exact(YIu _ _ entry u C Test));subst u;destruct(YaE call end_ entry last ret eq_refl More2)as(mid&Fill&End)end.
destruct(YbM _ _ _ _ _ Fill Logic.I)as(args&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
cbn[extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yh guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Site with reached _ _(Seq ?test _)_=>assert(Skip:evaluate(test,entry)=(None,entry))by(rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity)end.
assert(Path:reached root start(Yh guestFn__node_rlp_fill)(set_locals ls(dec_clock entry))).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Skip]|apply seq_right_run;exact Test]|apply seq_left_run]|].
apply called_run with(rt:=sh);exists[ValWord node];split;[cbn[extra.OPT_MMAP eval];rewrite N;reflexivity|];split;[exact Look|exact(Ykw _ _ _ _ Fill)]. }
unfold lookup_code in Look;change(code entry)with(code s)in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct(return_pair_words _ last(Yjt 8)(Yjt 16)ret(Yhi _ _)(Yhi _ _)End)as(a&b& -> & ->).
exists a,b;split;[reflexivity|right];eexists _,z,rv;split;[exact Path|];repeat first[exact Body|exact Cell|split|reflexivity].
Qed.
End QaOT.
Module QaOU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan Qcm QaP Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QcG Qan QQ QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QPO QyZ Qae QaOR QaOS QMc.
Definition YcVb {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,reached root start(Yh guestFn_node_rlp)s ->Ydo s h hp live kinds ->live node ->Ya s(strlit "node")node ->Ycz s hdr ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yn t next/\ w2n hdr<=w2n next/\w2n next<=w2n Yy/\Yb5 t Yc2 Yc1 YG/\Ycz t hdr.
Theorem YcVc {F} (root:prog 64)(start:state 64 F)h hdr:mapped start ->w2n hdr<=w2n h ->YcVb root start h hdr ->YcVX root start h hdr.
Proof.
intros M Low Enc s t hp live kinds node ret At Pool In Nd Cell T E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Enc en z hp live kinds node val Enter Pool In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yo;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(YcVZ after last hdr node next ptr len ret(YJ _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End QaOU.
Module QaOV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QaKt.
Definition index_root_tail:=match YcHf with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
End QaOV.
Module QaOW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qan QlJ Qcm Qlq QG Qke Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav.
Import alignment.
Import QtB Qan QlJ QaS Qcm QoF Qfm Qke.
Definition YcVd(p:prog 64):=match p with Dec k One(panLang.Load One _)_=>bool_decide(k=strlit "cached")|_=>false end.
Lemma YcVe:forallb(YaG YcVd YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcVf:forallb(YaG YcVd Qke.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcVg {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YcVd YKB a=true ->YcVd p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaS _ _ YcVe _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YcVh {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YcVd p=true ->reached QG.entry_call s p u ->YaK(w2n YG)(globals u) /\Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcVg Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcVg Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcVg YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwq entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
split;[|exact(Y9K entry a b c M Base Mem Sha Sponge p u T3)].
refine(YnV YE8 c(w2n YG)Cc _ YcVd YcVf Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaS _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaOW.
Module QaOX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qan Qcm QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QcG Qan QQ QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QPO QyZ Qae QnV Q0y QaOT QaOU.
Definition YcVi {F}(s:state 64 F)hdr:=exists hp,Yn s hp/\w2n hdr<=w2n hp/\w2n hp<=w2n Yy/\ Yb5 s Yc2 Yc1 YG/\Ycz s hdr.
Lemma YcVj {F}(s t:state 64 F)hdr:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->YcVi s hdr ->YcVi t hdr.
Proof.
intros Mem Gl Dom(hp&Hp&Low&Fit&Scr&Tab);exists hp;split;[unfold Yn;rewrite Gl;exact Hp|split;[exact Low|split;[exact Fit|split]]].
- unfold Yb5 in*;rewrite Gl;exact Scr.
- apply(Yqe s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
Qed.
Theorem YcVk {F} (root:prog 64)(start:state 64 F)h hdr:mapped start ->w2n hdr<=w2n h -> (forall s hp live kinds,reached root start(Yh guestFn_node_rlp)s ->Ydo s h hp live kinds ->w2n hp<=w2n Yy/\Yb5 s Yc2 Yc1 YG) -> (forall en z hp live kinds node rv,reached root start(Yh guestFn__node_rlp_fill)en ->Ydo en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->YcVi en hdr ->evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->YcVi z hdr) ->YcVb root start h hdr.
Proof.
intros M Low Init Fill s t hp live kinds node ret At Pool In Nd T E.
destruct(YcVa root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
assert(Initial:YcVi s hdr).
{ destruct(Init s hp live kinds At Pool)as(Cap&Scratch);destruct Pool as(o&d&sec&Hp&_&_&Floor&_).
exists hp;repeat first[assumption|split|lia]. }
assert(Result:YcVi t hdr).
{ destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- exact(YcVj s t hdr Mem Gl Dom Initial).
- apply(YcVj z t hdr Mem Gl Dom);apply(Fill en z hp live kinds node rv Ent);[rewrite Same;exact Pool|exact In|exact N|exact Miss|rewrite Same;exact Initial|exact Run]. }
destruct Result as(next&Facts);exists ptr,len,next;auto.
Qed.
End QaOX.
Module QaOY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QHd.
Import Parameters.
Import QmQ Qgn Qf1.
Import QaX QAd QcG QQ QbJ QaT.
Import SourceSemantics.
Import QHd.
Local Opaque guestAst Yi evaluate.
Import QaOF QaOR QUa QPO QBh.
Theorem YcVl {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->YcVX origin start h hdr ->reached origin start(Yh guestFn_mpt_root)s ->Y7E s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Cold At(hp&out&scratch&root&sec&live&kinds&Hp&Hs&K&Room&Lo&Kl&High& (Cell&Secure) &Blocks&Graph&Valid&Paths&Height)H O Low Fit T E.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(YcVE s t h dst ret C H Cell O Fit E)as(G&Before).
apply(Yqe s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
assert(Pool:Ydo s h hp live kinds)by(exists out,scratch,sec;repeat first[assumption|split]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFV s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Ym2 _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YcVY origin start en last h hp live kinds hdr root dst ret M Cold Next Pool In R O Low Fit T Run).
Qed.
End QaOY.
Module QaOZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qax Qak Qad Qui Qae QQ QJ QbJ Qd6 QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import QaOV QaOF QaKv Qw2 Qa1 Qn3 Qaz QaD QaP.
Local Opaque evaluate Yi.
Theorem YcVm {F}(s t:state 64 F)mark dst ret:mapped s ->Yn s mark ->w2n mark<=w2n Yy ->Ya s(strlit "n")(n2w 0) ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yn t mark/\(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n mark ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M Hp Cap Zero Dest Fit Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(av&pc&ls&rt&v&z&last&_&Look&Get&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YOe Look)as ->.
destruct(Ymd(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark v Hp Get)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&b&ps&sh&h&fin&end_& [= <-] &L&New&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFR inside fin mark _ _ h(proj1 M)Hp Cap R S New)as((-> &Room&Limit&G&Keep) &Handle).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq Ytb index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
assert(I:Ya head(strlit "i")(n2w 0))by reflexivity.
assert(N:Ya head(strlit "n")(n2w 0))by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Zero).
assert(Skip:evaluate(Ytb,head)=(None,head)).
{ change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhf,head)=(None,head)).
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite I,N;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate,Skip in Phase.
destruct(YaE(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ head final ret eq_refl Phase)as(after&Root&Rest).
assert(Mh:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Dh:Ya head(strlit "out")dst)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Dest).
destruct(YbM _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(C:code head=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 M)).
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(root_entry:=st)in*end.
destruct(YcVE root_entry mid mark dst value C eq_refl(proj1 Handle)eq_refl Fit Call)as(Gl&Before).
destruct(YaE(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ final ret eq_refl Rest)as(released&Release&End).
assert(Mark:Ya(set_locals(locals head)mid)(strlit "mark")mark)by(unfold head,en,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbVM(set_locals(locals head)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Ymd released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(FLOOKUP(globals released)(strlit "heap_ptr")=Some(ValWord mark));rewrite Gr,FLOOKUP_UPDATE;reflexivity|split].
- intros k Ne;change(FLOOKUP(globals released)k=FLOOKUP(globals s)k);rewrite Gr,FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=k))eqn:SameKey;[congruence|].
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k);rewrite Gl;change(FLOOKUP(globals fin)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE,SameKey;reflexivity.
- intros a Old Low;change(memory released a=memory s a);rewrite Mem;change(memory mid a=memory s a);rewrite Before by exact Low;apply Keep;left;lia.
Qed.
End QaOZ.
Module QaOa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QcG QQ QbJ QfB QaT.
Import SourceSemantics.
Import QfB QaD.
Local Opaque guestAst Yi evaluate.
Import QaOR QUa QaOY Qdk Qn3 Qaz QaOV Qak.
Theorem YcVn {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->YcVX origin start h hdr ->reached origin start index_root_tail s ->Y7E s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros M Cold At Graph Mh Dh Mark Low Fit T E.
destruct(YaE(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YbM _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(Ykw _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YcVl origin start _ mid h hdr dst value M Cold Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(YaE(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVM(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Ymd released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(Yqe(set_locals(locals s)mid)released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End QaOa.
Module QaOb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QY QcG QQ QbJ QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QPO QyZ QnV Q0y QaOU QaOV QaOW QaOX QaOa QUa Qgq QY.
Definition YcVo {F}(start:state 64 F)h hdr(en:state 64 F):=forall z hp live kinds node rv,reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->Ydo en h hp live kinds ->live node ->Ya en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->YcVi en hdr ->evaluate(Yh guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->YcVi z hdr.
Theorem YcVp {F}(start s t:state 64 F)h hdr dst mark ret lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h -> (forall en,lower<=clock en ->YcVo start h hdr en) ->reached QG.entry_call start index_root_tail s ->Y7E s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycz s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycz t hdr.
Proof.
intros M Base Low Fill At Graph H O Mark D Fit T E Time.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(YcVn index_root_tail s s t h hdr dst mark ret Ms);try assumption;[|apply reached_root].
apply(YcVc index_root_tail s h hdr Ms Low).
apply(YcVk index_root_tail s h hdr Ms Low).
- intros u hp live kinds P(o&d&sec&Ptr&Rest).
destruct(YcVh start u(Yh guestFn_node_rlp)M Base eq_refl(reached_trans _ _ _ _ _ _ At P))as((next&Hp&_&Cap) &Scr).
rewrite Ptr in Hp;injection Hp as<-;auto.
- intros en z hp live kinds node rv Site Pool Member N Miss Layout Run.
pose proof(Yw5 _ _ _ _ Site)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Fill en ltac:(lia)z hp live kinds node rv(reached_trans _ _ _ _ _ _ At Site)Pool Member N Miss Layout Run).
Qed.
End QaOb.
Module QaOc.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qui Qaa QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qui QaS Qf1.
Import asm.
Import QAd QaX Q0y QaP QyZ QaL1 QD8 QUa QaS QfB.
Theorem YcVq {F}(s t:state 64 F)h dst w ret:code s=Yi ->Y7E s h ->YaK(w2n dst+16)(globals s) ->FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(YYY,s)=(Some(panSem.Return ret),t) ->Y7E t h.
Proof.
intros C(hp&out&d&root&sec&live&kinds&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Blocks&Graph&Valid&Paths&AboveKeys) (hp2&P2&_&Hi)Dst D W E;rewrite Ptr in P2;injection P2 as<-;rewrite Dst in Key;injection Key as<-.
pose proof(w2n_lt hp)as Limit;destruct(YbDm s t dst w ret C D W ltac:(lia)E)as(k&B&_&G&Outside).
destruct(YcJo s t(w2n h+16)(w2n hp)kinds live YYY(Some(panSem.Return ret))ltac:(lia)Blocks NodeLow Paths AboveKeys E ltac:(intros a La;apply Outside;right;lia))as(New&AboveNew).
exists hp,out,dst,root,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(YcFP h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yo by lia;lia]|split;[exact Blocks|split;[|exact(conj Valid(conj New AboveNew))]]].
eapply(holds_local(Yk8 kinds live));[|exact Graph].
intros a(n&In&Edge);pose proof(proj1 Blocks n In)as Fit;pose proof(NodeLow n In)as Above.
destruct(YcI3(kinds n)n a ltac:(lia)Edge)as(Lo&_);apply Outside;right;lia.
Qed.
End QaOc.
Module QaOd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qw2 QD8 QaKv QaKr QUa QaOc.
Lemma YcVr {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhf row ->Ya row(strlit "m")h ->Ya row(strlit "i")i ->Y7E row h ->follows_route[binding_tail;seq_first]Yhf row indexed_set_call st ->Ya st(strlit "m")h/\Y7E st h.
Proof.
intros M B Seen H Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
pose proof(YJ _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcHb start row Yhf M B eq_refl Seen)as(dst&_&Key&Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(YcVq entry z h dst i val C Own Floor Key D W Run)].
Qed.
End QaOd.
Module QaOe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qw2 QD8 QaKv QcG QaOD QQ QbJ QfB QZ QaT Qah.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):Ycz s hp ->w2n hp<=w2n next ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s -> (forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ycz t next.
Proof.
intros(bs&tab&B& (D&Slot) &Low&Gap&Fit&Empty)Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as<-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Mem;[exact Slot|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold Yj;rewrite Mem;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst Yi evaluate.
Theorem YcVs input ctxt s0 k row st hdr i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhf row ->Ya row(strlit "i")i ->Ycz row hdr ->follows_route[binding_tail;seq_first]Yhf row indexed_set_call st ->Ycz st hdr.
Proof.
intros D start Seen Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcVD input ctxt s0 k row D Seen)as(dst&bs&Key&Bs&Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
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
End QaOe.
Module QaOf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qtu QyZ.
Import alignment.
Import Qa6Q.
Lemma YcVt {F}(s:state 64 F)h k a b c d ls rt:code s=Yi ->Ya s k h ->QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->Ya(set_locals ls(dec_clock s))(strlit "m")h.
Proof.
intros C H(vs&Args&Look&_);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yb1a in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaOf.
Module QaOg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ Qm5.
Import Parameters.
Import QmQ Qtu Qm5 QaP.
Import Parameters.
Import Qm5 QmQ Qf1.
Import QaX QAd QbJ Qtu QWU Qf1 QdP QaLv QcG.
Lemma YcVu {F}(s t:state 64 F)hdr:mapped s ->Ya s(strlit "root")(n2w 0) ->Ycz s hdr ->evaluate(YyD,s)=(None,t) ->Ycz t hdr/\Ya t(strlit "root")(n2w 0).
Proof.
intros M Old Table E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)Y22=Some vs)in Args;unfold Y22 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(proj1 M),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[YN4 set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcJx entry z v(proj1 M)N Run)as(-> &Mem&G).
split;[|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
apply(Yqe s _ hdr hdr Table(N.le_refl _)).
- exact(G(strlit "bs")ltac:(discriminate)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma YcVv {F}(s t:state 64 F)hdr handle newroot ret:Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->w2n hdr<=w2n handle ->Ycz s hdr ->evaluate(YcHw,s)=(Some(panSem.Return ret),t) ->Ycz t hdr.
Proof.
intros H R Low Table E;destruct(YcHx s t handle newroot ret H R E)as(G&_&Mem).
apply(Yqe s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;rewrite Mem;destruct(decide(a=handle));[subst a;lia|reflexivity].
Qed.
End QaOg.
Module QaOh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qax Qf1 QcG QaS.
Theorem YcVw {F}(s t:state 64 F)hdr dst args:code s=Yi ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")args,s)=(None,t) ->exists r,Ya t dst r/\Ycz t hdr.
Proof.
intros C(hp&Ptr&Floor&Cap)Table E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with S:One=shape_of ?val|- _=>let w:=fresh "word" in destruct(YfC val(eq_sym S))as(w& ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
destruct(Y3C entry z hp v C Ptr Cap ltac:(intros k In;destruct(Sc k In)as[w H];exists(Word w);exact H)Leaf)as(-> &_&_&G&Mem).
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
apply(Yqe s _ hdr hdr Table(N.le_refl _)).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Leaf)).
- intros a _ Bound;apply Mem;left;lia.
Qed.
End QaOh.
Module QaOi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB QjU QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qgn QaB QaO Qf1.
Import QaX QAd QaM QbJ Qf1 QaFd Qa6G Qgn QmA Qmu QdP Qnt QbB Qaj QcY QcG QaS QaOh.
Definition YcVx {F}(t:state 64 F)h:=exists r,Ya t(strlit "result")r/\Ycz t h/\inactive(strlit "go")t.
Lemma YcVy {F}(s t:state 64 F)h r:code s=Yi ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "r")r ->Ycz s h ->inactive(strlit "go")s ->evaluate(YT2,s)=(None,t) ->YcVx t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(Ya1 _ _ _ _ E)as(u&Write&Rotate).
unfold Y4G in Write;pose proof(branch_guard s _(n2w 0)(n2w 0)Slot)as G.
rewrite(Yrb _ _ _ _ G)in Write;rewrite(YMc _ _ _ _ _ R Write)in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry)in*end.
pose proof(Ygj no_reads(@YhD F)Y6h eq_refl en t None C Rotate)as Obs.
exists r;split;[unfold Ya;rewrite(Ybf(strlit "result")Y6h eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[apply(Yqe en t h h Ready(N.le_refl _));[rewrite(f_equal snd Obs:globals t=globals en);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Rotate))|intros;rewrite(f_equal fst Obs:memory t=memory en);reflexivity]|].
unfold inactive,Ya;rewrite(Ybf(strlit "go")Y6h eq_refl _ _ _ Rotate I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition YcVz {F}(start:state 64 F)h p:=forall s t,reached QG.entry_call start p s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->YaK(w2n h)(globals s) ->Ycz s h ->evaluate(p,s)=(None,t) ->YcVx t h.
Lemma YcW0 {F}(start:state 64 F)h k sh e p:k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->YcVz start h p ->YcVz start h(Dec k sh e p).
Proof.
intros N S G R Next s t At Node Slot Credit Own E;destruct(YvJ _ _ _ _ _ _ _ _ At E)as(v&z&_&Site&Run& ->).
destruct(Next _ _ Site ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Credit Own Run)as(r&Res&Ready&Off).
exists r;split;[now apply Ycw|split;[exact Ready|apply Ycw;assumption]].
Qed.
Theorem YcW1 {F}(start:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->YcVz start h Ydw.
Proof.
intros M B;unfold Ydw,outer_step;cbn[first_loop Yh guestFn__mpt_insert_node body].
do 4(apply YcW0;[discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Credit Own E;destruct(Ya1 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya1 _ _ _ _ Rest)as(last&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as ChoSite.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrb _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test))as Leaf.
destruct(YcVw en last h(strlit "r")_(YJ _ _(proj1 M)_ _ Leaf)Credit Own Choice)as(r&R&Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice)as Code.
apply(YcVy last t h r);[rewrite Code;exact(YJ _ _(proj1 M)_ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "slot")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybf(strlit "go")p eq_refl _ _ _ Choice I)end;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaOi.
Module QaOj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QdM QmQ Qiz.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qf1 QmA QdP Qnt Qa6R QdM Qa1 QfB QaOi QcG QaS.
Lemma YcW2 {F}(start s t:state 64 F)h:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yev Ydw)s ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YaK(w2n h)(globals s) ->Ycz s h ->evaluate(While Yev Ydw,s)=(None,t) ->YcVx t h.
Proof.
intros M B At Nd Slot Go Credit Own E;assert(G:eval s Yev=Some(ValWord(n2w 1)))by(cbn[Yev Yv8 eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydw,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfQ Ydw eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydw(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(YcW1 start h M B(dec_clock s)u Site Nd Slot Credit Own Row)as(r&R&Ready&Off).
assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(unfold inactive,Ya in Off;cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
Qed.
Theorem YcW3 {F}(start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")(n2w 0) ->YaK(w2n h)(globals s) ->Ycz s h ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ycz t h.
Proof.
intros M B At Nd Credit Own Run;rewrite insertion_prologue_checked in Run,At;unfold Yb1e,Yb1d in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb1c in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yev Ydw,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfQ(While Yev Ydw)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
destruct(YcW2 start entry u h M B Site N ltac:(reflexivity)ltac:(reflexivity)Credit Own Loop)as(r&R&Ready&Off).
destruct(Ymd u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaOj.
Module QaOk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QRu Qf1 QdP QaL0 QaOj QcG QaS.
Lemma YcW4 {F}(start s t:state 64 F)hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yso s ->Ya s(strlit "root")(n2w 0) ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->evaluate(Yso,s)=(None,t) ->exists r,Ya t(strlit "root")r/\Ycz t hdr.
Proof.
intros M B Site Old Credit Table E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "root")))with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)eqn:?;try discriminate Args end;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcW3 start entry z hdr v M B Visit N Credit Table Run)as(r& -> &Kept).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Kept].
Qed.
End QaOk.
Module QaOl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE QLZ QKN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QI5 QaP QaS QHd.
Import Parameters.
Import Quf QmQ Qf1.
Import QaX QAd QbJ Qtu QaS Quf QyZ.
Import alignment.
Import QKN QaS.
Local Opaque guestAst Yi evaluate.
Theorem YcW5 {F}(start st before:state 64 F)handle(hdr:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->YaK(w2n hdr)(globals st) ->child_run setter_body st YPN before ->YaK(w2n hdr)(globals before).
Proof.
intros M B Site Hm(hp&Hp&Floor&Bound)Edge.
destruct(YcEf start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcDr entry z hp n val C Hp Lim En Fit Exec)as(hashed&Room&Ret&_).
destruct Ret as(_&Next&Cap&_).
eexists;split;[exact Next|split;[|exact Cap]].
change(w2n hdr<=w2n(Yac hp(n2w(2*key_words hashed n))));lia.
Qed.
End QaOl.
Module QaOm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QaP QaS.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qtu Qf1 QdP QZe QaL0.
Import QaOg QaOk QcG QaS Qac QaN.
Lemma YcW6 {F}(start s t:state 64 F)hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YwN s ->Ya s(strlit "root")(n2w 0) ->YaK(w2n hdr)(globals s) ->Ycz s hdr ->evaluate(YwN,s)=(None,t) ->exists r,Ya t(strlit "root")r/\Ycz t hdr.
Proof.
intros M B Site Root Credit Table E.
let g:=eval hnf in YwN in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyD Yso,s)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in*end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard YyD Yso)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard YyD Yso s w G))as At.
destruct(negb _)eqn:Side.
- destruct(YcVu s t hdr(path_mapped _ _ _ _ M At)Root Table E)as(Keep&Key);exists(n2w 0);auto.
- exact(YcW4 start s t hdr M B At Root Credit Table E).
Qed.
End QaOm.
Module QaOn.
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
Import QT QN Qae Qad Qcm QaD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKV Qa2 QaKW.
Theorem YcW7 {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists out dst,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n out+40<=w2n dst.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcEn YcEo _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcEo hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaE YcEq _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ytl u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yac out(n2w 40))in*.
assert(Hb:Yn b after_hash)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaE YcEr _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ytl b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEp=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbP k _(YbL k 6)_ Q z t _ Cz End). }
exists out,after_hash;split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|exact Room]].
Qed.
End QaOn.
Module QaOo.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlJ Qc4 Qak ProtectedGlobal QaN Qaz.
Import extra.
Import Parameters.
Import Qj3 Qlq Qbq Qas QxO Qbo QG QdV QaKq QaKr QaOn Qak.
Theorem YcW8 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcHZ p=true ->reached QG.entry_call start p u ->exists out key,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcHa Ygu _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(YcHa Yne _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcHa YnI _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcHa mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcHa YDX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YzW ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvQ _ YJD ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yne a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnI b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(YI _ _ _ _ Mpt Md)as Me.
destruct(YbM _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&rt&v&fin&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn L)as ->.
destruct(YcW7(set_locals ls(dec_clock d))fin hp v(proj1 Md)Ptr Hi Run)as(out&key&Hash&Key&Low).
destruct mpt_scratch_checks as(Ch&Sh&_);destruct mpt_index_checks as(Ck&Sk&_).
exists out,key;split;[rewrite(proj2(Yaj _ _ Ch _ _ _ _(proj1 Me)Sh T5));exact Hash|split;[rewrite(proj2(Yaj _ _ Ck _ _ _ _(proj1 Me)Sk T5));exact Key|exact Low]].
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
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qw2 QD8 QaKv QaOD QQ QbJ Qaw QfB QaT Qah.
Import SourceSemantics.
Import QaOD QaOo.
Definition YcW9 {F}(s:state 64 F):=exists out bs,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs.
Local Opaque guestAst Yi evaluate.
Theorem YcWA input ctxt s0 k row st i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yhf row ->Ya row(strlit "i")i ->follows_route[binding_tail;seq_first]Yhf row indexed_set_call st ->YcW9 st.
Proof.
intros D start Seen Ix(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcW8(set_clock k s0)row Yhf M(Yab _ _ _ D)eq_refl Seen)as(out&scratch&Hash&K0&Range).
pose proof(YJ _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcVD input ctxt s0 k row D Seen)as(dst&bs&Key&Bs&Low).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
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
End QaOp.
Module QaOq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QI5 QO0 QO5 Qan QaP Qf7 QaS QHd.
Import Parameters.
Import Quf QmQ Qf1.
Import QaX QAd QbJ Qtu QaS Quf QyZ.
Import alignment.
Import QcG QaS Qdh Qag Qa8.
Local Opaque guestAst Yi evaluate.
Import QaOe QaOp QO0 Qan QO5 Qf7.
Theorem YcWB {F}(start st before:state 64 F)handle hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")handle ->YcW9 st ->YaK(w2n hdr)(globals st) ->Ycz st hdr ->child_run setter_body st YPN before ->Ycz before hdr.
Proof.
intros M B Site Hm(out&bs&Hash&Bs&OutSpan) (hp&Hp&Floor&Bound)Table Edge.
destruct(YcEf start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
destruct(YlU _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:Ya entry(strlit "m")handle)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcF0 start st setter_body M B eq_refl Site)as(Layout&_).
assert(Base:w2n YG<=w2n bs).
{ destruct Table as(b&tab&G&_&Below&_);rewrite Bs in G;injection G as<-;exact Below. }
apply(block_table_storage_frame st _ hdr hdr bs Table(N.le_refl _)Bs).
- assert(Q:keeps_key(strlit "bs")Ydu(Yh guestFn_mpt_nibble_key)=true)by(vm_compute;reflexivity).
exact(Yap _ _(proj1 block_pointer_after_init) (_,entry)C Q _ _ Exec).
- exact(proj1(evaluate_invariants _ _ _ _ Exec)).
- intros a Above Low;set(frame:=Yi6 a(memory st a)).
refine(YcF3 entry z hp n val Yc2 Yc1 YG out frame C Hp Lim En Fit Layout Hash _ _ _ eq_refl Exec).
+pose proof(w2n_lt bs);lia.
+intros x ->;lia.
+destruct Layout as(_&_&_&_&StateEnd&PadEnd);unfold YyR;repeat split;intros x -> (Overlap&_);lia.
Qed.
End QaOq.
Module QaOr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 Qaa.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QD9.
Import QaN QWU QaL1 QyZ QUa QV0.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ YgG out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ memory s(h+n2w 8)%w=Word sec/\Yjl(w2n hp)live kinds/\holds(Yk8 kinds live)(memory s) /\YfG live root/\Yv9 s(w2n hp)live kinds/\Yw4 s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcHw,s)=(Some(panSem.Return ret),t) ->Y7E t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcHx s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcJo s t(w2n h+16)(w2n hp)kinds live YcHw(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Yk8 kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcI3(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.
End QaOr.
Module QaOs.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qw2.
Definition indexed_set_call:=match Yhf with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark Yhf indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaKv.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Local Opaque guestAst Yi evaluate.
End QaOs.
Module QaOt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QcG.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QUa.
Definition YcWC {F}(s:state 64 F)hdr h:=Y7E s h/\Ycz s hdr/\Ya s(strlit "m")h.
End QaOt.
Module QaOu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QaKt.
Definition index_root_tail:=match YcHf with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
End QaOu.
Module QaOv.
Import QaOG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB QjU.
Import lemmas.
Import Qko Qsy Qrn QmQ.
Import Parameters.
Import QmQ Qko QaP Qaa.
Import Parameters.
Import QmQ Qgn QaB QaO QFT QKL Qf1.
Import QaX QAd QbJ Qf1 Qgn QdP QbB Qaj QP6 Qsy QFT QaM5 Qko QaO QPO QaM1 QaM9 Q6A.
Lemma stored_delete_arm {F}(s t:state 64 F)h node:code s=Yi ->Ya s(strlit "node")node ->path_returned_root s h node ->evaluate(YcKL,s)=(None,t) ->exists r,Ya t(strlit "res")r/\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(Ygj YaEy(@YPi F)YcKL eq_refl s t None C E)as Obs.
pose proof(YcKB s t h node YcKL None Own E(f_equal fst Obs)(f_equal snd Obs))as Ready.
destruct(YcKN s t node C N E)as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply Y1U in Ready as(hp&live&ks&Pool&_);apply Y1U;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Import QcG Qaa QyZ.
Lemma YcWD(track:bool) {F}(s t:state 64 F)hdr h node:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->Ya s(strlit "node")node ->w2n hdr<=w2n h ->(Yj2 track)s hdr ->evaluate(YYj,s)=(None,t) ->(Yj2 track)t hdr.
Proof.
intros C(hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Lo&Idx&Above&Sec&Blocks&Graph& [Z|In] &_)Nz N Low Table E;[contradiction|].
destruct(Ybi6 s t node C N E)as(G&W).
destruct(Ybi4 s t node C N E)as(Loc&Away).
pose proof(proj1 Blocks node In)as Fit;assert(Span:32<=YcX(kinds node))by(destruct(kinds node);cbn;lia).
pose proof(w2n_lt hp)as Limit;specialize(Above node In).
apply((Y6A track)s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
Definition YcWE {F} := @YcWD true F.
Theorem YcWF {F}(s t:state 64 F)h node hdr:code s=Yi ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->Ya s(strlit "top")(n2w 0) ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(YjA,s)=(None,t) ->exists r,Ya t(strlit "res")r/\Ycz t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top Low Table E;destruct(Ya1 _ _ _ _ E)as(mid&Reset&Choice).
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Ne:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node(n2w 0)Ne)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(Ym2 _ _ _ _ G)in Choice.
destruct(YvJ _ _ _ _ _ _ _ _(reached_root _ _)Choice)as(val&z&Read&_&Run& ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1))by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite<-Tag;destruct(memory s node);reflexivity).
pose proof(Yw2 entry node 0(n2w 1)val Ne Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcGN en x(n2w 1)C K Reject)as(_& ->).
destruct(Ya1 _ _ _ _ Rest)as(u&W&Arm).
assert(Nn:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(YcKV en u h node C Own Nz Nn W)as(Post&Mem&Loc).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Nn).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrb _ _ _ _ Test)in Arm.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm)as(r&R&Ready).
pose proof(YcWE en u hdr h node C Own Nz Nn Low Table W)as Tu.
pose proof(Ygj YaEy(@YPi F)YcKL eq_refl u z None Cu Arm)as Obs.
assert(Tz:Ycz z hdr).
{ apply(Yqe u z hdr hdr Tu(N.le_refl _));[rewrite(f_equal snd Obs:globals z=globals u);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Arm))|intros;rewrite(f_equal fst Obs:memory z=memory u);reflexivity]. }
exists r;split;[apply Ycw;[discriminate|exact R]|split;[exact Tz|split]].
- apply Ycw;[discriminate|]. unfold Ya;rewrite(Ybf(strlit "go")YcKL eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply Ycw;[discriminate|]. unfold Ya;rewrite(Ybf(strlit "top")YcKL eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End QaOv.
Module QaOw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qko QdM QmQ Qm5 Qiz.
Import Parameters.
Import QKn Qtu Qt7 QaP Qgn Qf1 QaR Qmu QdP Qa1 QfB.
Import QRu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaz Qak QaLt Qax QaD Q6A QaLs QaLx QAd QaOv QcG.
Lemma YcWG {F}(s mid:state 64 F)h node hdr:code s=Yi ->w2n hdr<=w2n h ->Ycz s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(While Yev YjA,delete_start s)=(None,mid) ->exists r,Ya mid(strlit "res")r/\Ycz mid hdr/\eval mid Yi4=Some(ValWord(n2w 0)).
Proof.
intros C Low Table Own Nz Tag N Run;set(entry:=delete_start s)in*.
assert(Top:Ya entry Ybv(n2w 0))by reflexivity.
assert(Node:Ya(dec_clock entry)(strlit "node")node)by(unfold entry,delete_start,Ya;cbn[dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry Yev=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn[bool_decide]in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(YjA,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(YfQ YjA eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- destruct(YcWF(dec_clock entry)u h node hdr C Own Nz Tag Node Top Low Table Row)as(r&R&Ready&Off&Stack).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Stop:eval u Yev=Some(ValWord(n2w 0)))by(cbn[Yev Yv8 eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as<-;exists r;split;[exact R|split;[exact Ready|cbn[Yi4 Yv8 eval];rewrite Stack;reflexivity]].
Qed.
Theorem YcWH {F}(s t:state 64 F)h node hdr ret:code s=Yi ->w2n hdr<=w2n h ->Ycz s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Yh guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ycz t hdr.
Proof.
intros C Low Table Own Nz Tag Nd E;do 3(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Read&Next& ->);injection Read as<-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While Yev YjA)(Seq(While Yi4 YqU)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While Yev YjA,delete_start s))as[[o|]u]eqn:D.
- injection E as ->_;exact(False_rect _(YfQ(While Yev YjA)eq_refl _ _ _ D)).
- destruct(YcWG s u h node hdr C Low Table Own Nz Tag Nd D)as(r&Res&Ready&Off).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn[evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(Ymd u _(Var Local(strlit "res"))r ret Res E)as(-> & ->);exists r;auto.
Qed.
Theorem YcWI {F}(s t:state 64 F)h node hdr ret:code s=Yi ->w2n hdr<=w2n h ->Ycz s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->Ya s(strlit "node")node ->evaluate(Y7i,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\Ycz t hdr.
Proof.
intros C Low Table Own Nz Tag Node E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&mark&z&last& [= <-] &Look&Mark&Tail& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->.
apply return_state in Mark;subst z.
do 2(let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&fin&Read&Body& ->);injection Read as<-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry)in*;destruct(YdE a b caller end_ ret ltac:(intros x y v R;destruct(YcJt _ _ _ _ _ _ _ x y _ R I)as(_&_&_&_&_&_&_&_&_&Bad&_);discriminate Bad)Tail)as(mid&Try&End)end.
destruct(YcJt _ _ _ _ _ _ _ caller mid _ Try I)as(values&body&pars&sh&rv&finish&A&L&Inner&_& ->).
assert(Nd:Ya caller(strlit "node")node)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn[OPT_MMAP eval]in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YN4,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
change(code caller=Yi)in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YN4 set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcWH entry finish h node hdr rv C Low Table Own Nz Tag N Inner)as(r& -> &Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en)in*;destruct(YaE a b done_ last ret eq_refl End)as(u&Release&Return)end.
assert(Cf:code done_=Yi)by(change(code finish=Yi);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(YcJu done_ u _ Cf Release)as(Loc&Memory&Globals).
assert(Res:Ya u(strlit "res")r)by(unfold Ya;rewrite Loc;unfold done_;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ymd u _(Var Local(strlit "res"))r ret Res Return)as(-> & ->).
exists r;split;[reflexivity|change(Ycz u hdr)].
apply(Yqe done_ u hdr hdr Ready(N.le_refl _));[exact(Globals(strlit "bs")ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
Theorem YcWJ {F}(start s t:state 64 F)h node hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YyD s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YKC s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->w2n hdr<=w2n h ->Ycz s hdr ->evaluate(YyD,s)=(None,t) ->Ycz t hdr.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;assert(Own:path_returned_root s h node).
{ destruct(YcK1 s h Forest)as(k&len&_&hp&out&dst&root&sec&live&kinds& (Ptr&Hash&Idx&Room&GLo&KLow&Above& (R&Secure) &Blocks&Graph&Valid&Paths&High) &_);rewrite Cell in R;injection R as<-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
change(OPT_MMAP(eval s)Y22=Some vs)in Args;unfold Y22 in Args.
lazymatch type of Args with OPT_MMAP _[?r;?a;?b;?c]=_=>cbn[OPT_MMAP]in Args;change(eval s r)with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args;destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as<- end.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[YN4 set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcWI entry z h node hdr v(YJ _ _(proj1 M)_ _ Visit)Low Table Own Nz Tag N Run)as(r& -> &Ready).
exact Ready.
Qed.
End QaOw.
Module QaOx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9 Qaa.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QD9.
Import QaN QWU QaL1 QyZ QUa QV0.
Definition path_returned_root {F}(s:state 64 F)h root:=exists hp out dst sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ YgG out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ memory s(h+n2w 8)%w=Word sec/\Yjl(w2n hp)live kinds/\holds(Yk8 kinds live)(memory s) /\YfG live root/\Yv9 s(w2n hp)live kinds/\Yw4 s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F)h:=exists r,Ya s(strlit "m")h/\Ya s(strlit "root")r/\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F)h ret:path_replacement s h ->evaluate(YcHw,s)=(Some(panSem.Return ret),t) ->Y7E t h.
Proof.
intros(r&H&R&hp&out&dst&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Secure&Blocks&Graph&Valid&Paths&Keys)E.
destruct(YcHx s t h r ret H R E)as(G&_&Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _)as[->|Ne];[lia|reflexivity]. }
destruct(YcJo s t(w2n h+16)(w2n hp)kinds live YcHw(Some(panSem.Return ret))ltac:(pose proof(w2n_lt hp);lia)Blocks Above Paths Keys E Away)as(New&High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _)as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(Yk8 kinds live));[|exact Graph].
intros a(n&In&Edge);rewrite Cells;destruct(decide _)as[->|];[|reflexivity].
pose proof(proj1 Blocks n In)as Fit;pose proof(Above n In)as A.
destruct(YcI3(kinds n)n h ltac:(pose proof(w2n_lt hp);lia)Edge);exfalso;lia.
Qed.
Import QyZ Q6A QaOr.
End QaOx.
Module QaOy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX QFa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QyZ Q6N Q4t QaM7 QPO QcG QaL1.
Theorem YcWK {F}(s t:state 64 F)h hp live kinds hdr p res:Ydo s h hp live kinds ->Ycz s hdr ->w2n hdr<=w2n h ->evaluate(p,s)=(res,t) -> (forall k,List.In k(List.map strlit["heap_ptr";"mpt_hash_scratch";"mpt_key_scratch";"bs"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YvP(fun a=>w2n hp<=w2n a)(memory s)(memory t) ->Ydo t h hp live kinds/\Ycz t hdr/\ forall key len,Yeb s h hp live kinds key len ->Yeb t h hp live kinds key len.
Proof.
intros(out&dst&sec&Ptr&Hash&Idx&Room&Low&KLow&Above&Secure&Blocks&Graph&Paths&High)Table Order E G W.
pose proof(w2n_lt hp)as Lim.
assert(Keep:forall key len,YyW s key len(w2n hp) ->YyW t key len(w2n hp)).
{ intros key len S;apply(YcF5 s t p res key len(w2n hp)_ E S W).
intros a Byte Touch;pose proof(YcF6 key len(w2n hp)a(proj1 S)Lim Byte);lia. }
assert(Header:forall n,live n ->Yua(kinds n) ->~(w2n hp<=w2n(n+n2w 32)%w) /\~(w2n hp<=w2n(n+n2w 40)%w)).
{ intros n In Kind;pose proof(proj1 Blocks n In)as Fit;destruct Kind as[K|K];rewrite K in Fit;cbn[YcX]in Fit;split;rewrite Yo by lia;lia. }
split.
- exists out,dst,sec;rewrite(G(strlit "heap_ptr")ltac:(cbn;tauto)),(G(strlit "mpt_hash_scratch")ltac:(cbn;tauto)),(G(strlit "mpt_key_scratch")ltac:(cbn;tauto)).
split;[exact Ptr|split;[exact Hash|split;[exact Idx|split;[exact Room|split;[exact Low|split;[exact KLow|split;[exact Above|]]]]]]].
split;[rewrite W;[exact Secure|rewrite Yo by lia;lia]|split;[exact Blocks|split]].
+apply(Y5k(Yk8 kinds live)_ _ _ W);[|exact Graph].
intros a(n&In&Edge);pose proof(proj1 Blocks n In)as Fit.
destruct(YcI3(kinds n)n a ltac:(lia)Edge);lia.
+split;[|exact(YcKR s t(w2n h+16)live kinds _ W Header High)].
intros n In K;destruct(Paths n In K)as(key&len&P&L&S&Away).
destruct(Header n In K)as(A&B);exists key,len;rewrite(W _ A),(W _ B);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
- split.
+apply(Yqe s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Bound;apply W;lia].
+intros key len((S&Away) &Floor);split;[split;[|exact Away]|exact Floor];destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
Qed.
End QaOy.
Module QaOz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfY.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qgn QOm QfY Qf1.
Import QaX QAd QbJ QyZ QPO QcG Qa2 QaOy QOm.
Theorem YcWL {F} ext(s t:state 64 F)h hp live kinds hdr fp sp parent:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n hp<=w2n fp ->w2n fp<=w2n sp ->Ya s Ybv parent ->push_locals s ext ->Ydo s h hp live kinds ->Ycz s hdr ->w2n hdr<=w2n h ->evaluate(YtO ext,s)=(None,t) ->Ydo t h hp live kinds/\Ycz t hdr/\ forall key len,Yeb s h hp live kinds key len ->Yeb t h hp live kinds key len.
Proof.
intros C Sp Fp Low Order Top Fields Pool Table H E.
pose proof(YcF7 ext s t fp sp parent C Sp Fp Order Top Fields E)as W.
apply(YcWK s t h hp live kinds hdr _ None Pool Table H E).
- intros k Member;refine(YbP k _(YbL k 6)_ _ s t _ C E).
destruct Member as[<-|[<-|[<-|[<-|[]]]]];destruct ext;vm_compute;reflexivity.
- intros a Away;apply W;lia.
Qed.
End QaOz.
Module QaP0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QfY QNa.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qas QfY Qf1.
Import QP6 QaX QAd QbJ QyZ QPO QcG QaOO QaKi QaOz.
Example ext_arm_push_route:unique_route[declaration_tail;declaration_tail;binding_tail;conditional_no]YcDy ext_delete_arm(YtO true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcWM {F}(start u:state 64 F)node:code start=Yi ->reached QG.entry_call start(YtO true)u ->Ya u(strlit "node")node ->push_locals u true.
Proof.
intros C At N;split;[exists node;exact N|].
destruct(YeO _ _ _ _ _ _ ext_arm_push_route C At)as(s&Site&Path).
destruct Path as(p&a& [= <-] &First&q&b& [= <-] &Second&r&mid& [= <-] &Bind&v&last& [= <-] &Cond&_& <-).
assert(Cb:code b=Yi)by(exact(YfB _ _ _ _(YfB _ _ _ _(YJ _ _ C _ _ Site)First)Second)).
destruct(YlU _ _ _ _ _ _ _ _ _ _ delete_extension_route Cb Bind)as(pc&ls&rt&val&z&_&_& ->).
apply YcGQ in Cond;[|discriminate];destruct Cond as(-> &_).
inversion First;subst;inversion Second;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(YfC v(eq_sym Sh))as(w& ->);clear Sh end.
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem YcWN {F}(start u z:state 64 F)h hp live kinds hdr node:mapped start ->Y7 u ->reached QG.entry_call start(YtO true)u ->Ya u(strlit "node")node ->Ydo u h hp live kinds ->Ycz u hdr ->w2n hdr<=w2n h ->evaluate(YtO true,u)=(None,z) ->Ydo z h hp live kinds/\Ycz z hdr/\ forall key len,Yeb u h hp live kinds key len ->Yeb z h hp live kinds key len.
Proof.
intros M Arenas At N Pool Table Low Run.
destruct Arenas as(base&fp&sp& (Heap&Fp&Sp) &_&Bound&Floor&Order&_).
pose proof Pool as(out&dst&sec&Hp&_);rewrite Hp in Heap;injection Heap as<-.
destruct(YcH4 start u true M At)as(parent&Top).
exact(YcWL true u z h hp live kinds hdr fp sp parent(YJ _ _(proj1 M)_ _ At)Sp Fp ltac:(lia)Order Top(YcWM start u node(proj1 M)At N)Pool Table Low Run).
Qed.
End QaP0.
Module QaP1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qko QmQ.
Import Parameters.
Import QmQ Qko QaP.
Import Parameters.
Import QmQ Qf1.
Import QQu QaX QAd QbJ Qf1 QdP QP6 Qko Q6A QaOv QaMR QPO QcG.
Theorem YcWO {F}(s t:state 64 F)h hp live kinds hdr node:code s=Yi ->Ya s(strlit "node")node ->Ydo s h hp live kinds ->live node ->w2n hdr<=w2n h ->Ycz s hdr ->follows_route Yboc YjA s Y7N t ->let tag:=theWord(memory s node)in Ya t(strlit "k")tag/\Ya t(strlit "go")(n2w 0) /\ Ydo t h hp live kinds/\Ycz t hdr/\ (forall key len,Yeb s h hp live kinds key len ->Yeb t h hp live kinds key len) /\ (forall k w,k<>strlit "go" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros C N Pool In Low Table Path tag.
destruct(YcGS s t node C N Path)as(Nz&_&Run).
set(pre:=YcGR s tag)in*.
assert(Np:Ya pre(strlit "node")node)by exact N.
assert(Own:path_returned_root pre h node)by(apply Y1U;exists hp,live,kinds;exact(conj Pool(or_intror In))).
destruct(YcL8 pre t h hp live kinds node C Pool In Np Run)as(P&Loc&Key).
pose proof(YcWE pre t hdr h node C Own Nz Np Low Table Run)as T.
split;[unfold Ya;rewrite Loc;reflexivity|split;[unfold Ya;rewrite Loc;reflexivity|]].
split;[exact P|split;[exact T|split;[exact Key|]]].
intros k w Ng Nk W;unfold Ya;rewrite Loc;exact(YcGT s tag k w Nk Ng W).
Qed.
End QaP1.
Module QaP2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaB QjU.
Import lemmas.
Import Qko Qsy QmQ.
Import Parameters.
Import QmQ Qko QaP.
Import Parameters.
Import QmQ Qgn QaB Qf1.
Import QP6 QaX QAd Qko QbJ QyZ QbB.
Theorem YcWP {F}{origin:prog 64}(start s t:state 64 F)node:code start=Yi ->reached origin start YjA s ->Ya s(strlit "node")node ->node<>n2w 0 ->evaluate(YjA,s)=(None,t) ->exists u z,reached origin start Y7N u/\ follows_route Yboc YjA s Y7N u/\evaluate(Y7N,u)=(None,z) /\ t=YcU(set_var(strlit "go")(ValWord(n2w 0))s)z(strlit "k").
Proof.
intros C Site N Nz E;pose proof(YJ _ _ C _ _ Site)as Cs.
destruct(Ya1 _ _ _ _ E)as(mid&Reset&Choice).
lazymatch type of Choice with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reset)as Edge1 end.
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Nd:Ya entry(strlit "node")node)by exact N.
pose proof(branch_guard entry _ node(n2w 0)Nd)as G;destruct(bool_decide(node=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
lazymatch type of Edge1 with child_run _ _ ?q _=>let p:=eval hnf in q in lazymatch p with If ?g ?y ?n=>pose proof(branch_run g y n entry _ G)as Edge2 end end.
rewrite(Ym2 _ _ _ _ G)in Choice.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site Edge1)Edge2)as Next.
destruct(YvJ _ _ _ _ _ _ _ _ Next Choice)as(val&fin&Read&Inner&Body& ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory entry(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity).
pose proof(Yw2 entry node 0 tag val Nd Cell Read)as ->.
lazymatch type of Body with evaluate(?p,?x)=_=>set(pre:=x)in*;pose proof(dec_run(strlit "k")One _ p entry(ValWord tag)Read eq_refl)as Edge3 end.
destruct(Ya1 _ _ _ _ Body)as(x&Reject&Rest);lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reject)as Edge4 end.
destruct(YcGN pre x tag Cs ltac:(reflexivity)Reject)as(_& ->).
destruct(Ya1 _ _ _ _ Rest)as(u&W&Arm);lazymatch type of Arm with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ W)as Edge5 end.
exists u,fin;split;[eapply reached_child;[eapply reached_child;[exact Inner|exact Edge4]|exact Edge5]|].
split;[|split;reflexivity||exact Arm].
unfold Yboc;cbn[follows_route].
do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
End QaP2.
Module QaP3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfY.
Import lemmas.
Import Qko QmQ.
Import Parameters.
Import QmQ Qko QaP.
Import Parameters.
Import QmQ Qgn QfY Qf1.
Import QP6 QaX QAd Qko QbJ QyZ QPO QcG QaON QaP1 QaOO.
Theorem YcWQ {F}{origin:prog 64}(start row s t:state 64 F)h hp live kinds hdr node key level len top:code start=Yi ->reached origin start Y7N s ->follows_route Yboc YjA row Y7N s ->code row=Yi ->Ya row(strlit "node")node ->theWord(memory row node)=n2w 2 ->Ya row(strlit "key")key ->Ya row(strlit "level")level ->Ya row(strlit "klen")len ->Ya row(strlit "top")top ->Ydo row h hp live kinds ->live node ->w2n hdr<=w2n h ->Ycz row hdr ->evaluate(Y7N,s)=(None,t) -> (Ya t(strlit "res")node/\Ydo t h hp live kinds/\Ycz t hdr/\Ya t(strlit "go")(n2w 0) /\Ya t(strlit "top")top) \/ (exists u z,reached origin start(YtO true)u/\ Ydo u h hp live kinds/\Ycz u hdr/\Ya u(strlit "node")node/\ w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w/\YcVR u top key level len/\evaluate(YtO true,u)=(None,z)).
Proof.
intros C At Path Cr Nd Tag K Lv Len Top Pool In Low Table E.
destruct(YcWO row s h hp live kinds hdr node Cr Nd Pool In Low Table Path)as(Kind&Off&P&T&_&Keep).
rewrite Tag in Kind.
pose proof(branch_guard s _(n2w 2)(n2w 1)Kind)as G1.
pose proof(branch_guard s _(n2w 2)(n2w 2)Kind)as G2.
let q:=eval hnf in Y7N in lazymatch q with If ?g ?p ?n=>change(evaluate(If g p n,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g p n s _ G1))as Next end.
rewrite(Ym2 _ _ _ _ G1)in E.
lazymatch type of E with evaluate(If ?g ?yes ?no,_)=_=>pose proof(reached_child _ _ _ _ _ _ Next(branch_run g yes no s _ G2))as Arm end.
rewrite(Yrb _ _ _ _ G2)in E.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
change(reached origin start ext_delete_arm s)in Arm.
change(evaluate(ext_delete_arm,s)=(None,t))in E.
destruct(YcVT start s t h hp live kinds hdr node seg sl key level len top C Arm P T(Keep(strlit "node")_ ltac:(discriminate)ltac:(discriminate)Nd)Seg Sl(Keep(strlit "key")_ ltac:(discriminate)ltac:(discriminate)K)(Keep(strlit "level")_ ltac:(discriminate)ltac:(discriminate)Lv) (Keep(strlit "klen")_ ltac:(discriminate)ltac:(discriminate)Len) (Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)E)as[(R&Post&Tab&Loc)|(Fit&u&z&A&Post&Tab&N&Cursor&Run)].
- left;split;[exact R|split;[exact Post|split;[exact Tab|split;apply Loc;[left;reflexivity|exact Off|right;left;reflexivity|exact(Keep(strlit "top")_ ltac:(discriminate)ltac:(discriminate)Top)]]]].
- right;exists u,z;auto 10.
Qed.
End QaP3.
