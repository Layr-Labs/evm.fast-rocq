From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0002 ProofBatch0021 ProofBatch0006 ProofBatch0047 ProofBatch0054 ProofBatch0025 ProofBatch0012 ProofBatch0013 ProofBatch0046 ProofBatch0014 ProofBatch0022 ProofBatch0004 ProofBatch0036 ProofBatch0023 ProofBatch0045 ProofBatch0003 ProofBatch0057 ProofBatch0024 ProofBatch0035 ProofBatch0001 ProofBatch0019 ProofBatch0034 ProofBatch0018 ProofBatch0026 ProofBatch0039 ProofBatch0056 ProofBatch0037 ProofBatch0010 ProofBatch0055 ProofBatch0011 ProofBatch0043 ProofBatch0038 ProofBatch0040 ProofBatch0005 ProofBatch0029 ProofBatch0009 ProofBatch0008 ProofBatch0032 ProofBatch0028 ProofBatch0049 ProofBatch0042 ProofBatch0050 ProofBatch0052 ProofBatch0053 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0030.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.

Module QwR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Definition YdEC {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\stack_tables_state s ev rec bs pl rows n bo arr tx log builder msg fence first.
End QwR.

Module Qrb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak.


Definition YdED {F}(a:state 64 F):=
eval a YkW=Some(ValWord(n2w 1)) /\
(eval a(Yba(strlit "ev")160)=Some(ValWord(n2w 0)) \/exists w,eval a(Yba(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord w)).
End Qrb.

Module Qk3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI.
Definition YjM {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first root:=
exists account storage,Ydb s bs pl rows n bo arr tx log builder msg fence first root account storage.


Lemma YNR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first root:
Yl t=Yl s ->YjM s bs pl rows n bo arr tx log builder msg fence first root ->
YjM t bs pl rows n bo arr tx log builder msg fence first root.
Proof.
intros E(a&b&G);exists a,b;apply(YoB s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[change(Yy(Yl t)=Yy(Yl s));now rewrite E|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact G].
Qed.
End Qk3.

Module QbB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3.
Inductive driver_prefix {F}(s:state 64 F):state 64 F ->Prop:=
|prefix_entry:driver_prefix s(Yc4 s)
|prefix_next x y:driver_prefix s x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->driver_prefix s y.
End QbB.

Module Qr7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB.
Definition YdEE mark:=YeZ(YiZ mark)QG.entry_call.
Lemma YdEF {F} mark(start s t:state 64 F)p q:
forallb(YqF mark(@Ymj funname))(functions guestAst)=true ->
code start=Yi ->reached QG.entry_call start p s ->child_run p s q t ->mark q=true ->List.In p(YdEE mark).
Proof.
intros Closed C At Edge On;apply(Yc5 _ _ _ _ _ C At).
pose proof(YP _ _ C _ _ At)as Cs;destruct Edge;cbn[YiZ];try exact On;try solve[rewrite On;reflexivity|rewrite On;apply orb_true_r].
- destruct(negb _)in On;rewrite On;[reflexivity|apply orb_true_r].
- discriminate(Yb2W _ _ Closed _ _ _ _ _ _ Cs H On).
- discriminate(Yb2W _ _ Closed _ _ _ _ _ _ Cs H On).
Qed.
Definition YdEG(p:prog 64):=match p with While(Cmp asm.NotEqual(Var Local k)(Const _))(Dec d _ _ _)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")|_=>false end.
Definition driver_sequence:=match driver with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YdEH(p:prog 64):=match p with Seq a _=>YdEG a|_=>false end.
Example loop_parents:YdEE YdEG=[driver_sequence;Yca].
Proof. vm_compute;reflexivity. Qed.
Example sequence_parents:YdEE YdEH=[driver].
Proof. vm_compute;reflexivity. Qed.
Example internal_driver_sites:
forallb(YqF YdEG(@Ymj funname))(functions guestAst)=true/\forallb(YqF YdEH(@Ymj funname))(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Lemma YdEI {F} head(s t:state 64 F):driver_prefix head s ->child_run Yca s Yca t ->driver_prefix head t.
Proof.
intros Prefix Edge;inversion Edge;subst.
assert(On:Yao Yar s=true).
{ unfold Yao;rewrite H1;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:K;[apply N.eqb_eq in K;contradiction|reflexivity]. }
destruct H6 as[->| ->];[exact(prefix_next head s t Prefix On H4)|pose proof(Y9p _ _ _ H4)as Bad;contradiction].
Qed.
Theorem YWw {F}(start x:state 64 F):
code start=Yi ->reached QG.entry_call start Yca x ->
exists head,reached QG.entry_call start driver head/\driver_prefix head x.
Proof.
intros C At;assert(All:forall p s,reached QG.entry_call start p s ->
(p=driver_sequence ->exists head,reached QG.entry_call start driver head/\s=Yc4 head) /\
(p=Yca ->exists head,reached QG.entry_call start driver head/\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(YdEF YdEH start s t p driver_sequence(proj2 internal_driver_sites)C Here Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;change(Some(ValWord(n2w 1))=Some val)in H5;injection H5 as<-;reflexivity.
- pose proof(YdEF YdEG start s t p Yca(proj1 internal_driver_sites)C Here Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+destruct(seq_child_cases _ _ _ _ _ Edge)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head&H& ->);exists head;split;[exact H|constructor].
+destruct(proj2 IH eq_refl)as(head&H&Seen);exists head;split;[exact H|exact(YdEI head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.
End Qr7.

Module QQe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QlR QcS Qa7 Qac Qdn QhE Qun QAR.
Definition YdEJ:=strlit "rollback_child_access".
Definition YdEK:prog 64:=Call(Some(None,None))YdEJ[Var Local(strlit "child")].
Definition YdEL(p:prog 64):=match p with
|Seq(Call _ f _) (Seq(Call _ g _)(panLang.Return _))=>bool_decide(f=strlit "htab_truncate") &&bool_decide(g=strlit "htab_truncate")
|_=>false end.
Example rollback_origins:
YBf YdEL Ymj(YbRl YdEJ) /\
excludes_site(YhU YdEL Ymj)(fun _=>true)QG.entry_call=true/\
YTH YdEJ=[YdEK;YdEK].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rollback_decl:FLOOKUP Yi YdEJ=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YdEM {F}(start en:state 64 F)child:
code start=Yi ->reached QG.entry_call start(Yh guestFn_rollback_child_access)en ->Ya en(strlit "child")child ->
exists s,reached QG.entry_call start YdEK s/\Ya s(strlit "child")child/\Yl en=Yl s.
Proof.
intros C At Ch;destruct rollback_origins as((D&P) &Initial&Only).
destruct(Yf8 _ _ _ D P QG.entry_call start en _ C Initial eq_refl At eq_refl)as(p&s&Visit&Edge& [Bad|(fn&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRl in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name YdEJ p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc5 _ _ _ _ _ C Visit Marked)as Member;change(List.In p(YTH YdEJ))in Member;rewrite Only in Member;destruct Member as[<-|[<-|[]]]. all:try clear Edge.
all:destruct Here as(_& <-);destruct Enter as(vs&Args&Look&Tick);cbn[YdEK extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "child"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in Look;rewrite(YP _ _ C _ _ Visit),rollback_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];unfold Ya in Ch;change(Some v=Some(ValWord child))in Ch;injection Ch as ->;exists s;auto.
Qed.
Theorem YdEN {F}(start:state 64 F):
code start=Yi ->(forall s child,reached QG.entry_call start YdEK s ->Ya s(strlit "child")child ->
exists hp a b,w2n child+280<=dimword 64/\YeT s hp child a b) ->Yd7T start.
Proof.
intros C H;apply YdCK;intros en child At Ch;destruct(YdEM start en child C At Ch)as(s&Here&Word&E).
destruct(H s child Here Word)as(hp&a&b&Room&Rows);exists hp,a,b;split;[exact Room|exact(Yit s en hp child a b E Rows)].
Qed.
End QQe.

Module QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7.
Definition YdEO(p:prog 64):=match p with Dec k One(Const _)(Seq(If _(Assign Local d _)_)_)=>bool_decide(k=strlit "done") &&bool_decide(d=strlit "done")|_=>false end.
Example iteration_parent:
YdEE YdEO=[Yca] /\forallb(YqF YdEO(@Ymj funname))(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Theorem YAQ {F}(start x:state 64 F):
code start=Yi ->reached QG.entry_call start YV x ->
exists head pre,reached QG.entry_call start driver head/\driver_prefix head pre/\Yao Yar pre=true/\x=dec_clock pre.
Proof.
intros C At;inversion At as[|p s q u Here Edge];subst.
pose proof(YdEF YdEO start s x p YV(proj2 iteration_parent)C Here Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(YWw start s C Here)as(head&Begin&Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold Yao;match goal with G:eval s Yar=Some(ValWord ?w),NZ:?w<>_,Cl:clock s<>_|- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.
End QpG.

Module Qix.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC.
Definition Yl0:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err2",Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]))))(strlit "finish_child")[].
Definition Yv3:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_second;conditional_no;declaration_tail].
Example finish_invocation_route:unique_route Yv3(invokes_name(strlit "finish_child"))YV Yl0.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdEP(p:prog 64):=match p with Dec r One(Var Global c)(Dec ch One(Var Global e)_)=>bool_decide(r=strlit "rec") &&bool_decide(c=strlit "cur_cont") &&bool_decide(ch=strlit "child") &&bool_decide(e=strlit "ev")|_=>false end.
Example concrete_finish_calls:YBf YdEP Ymj(YbRl(strlit "finish_child")) /\
excludes_site(YhU YdEP Ymj)(fun _=>true)QG.entry_call=true/\YTH(strlit "finish_child")=[Yl0].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YdEQ {F}(start fin:state 64 F):
code start=Yi ->reached QG.entry_call start Qcx.finish_body fin ->
exists head pre site,reached QG.entry_call start driver head/\driver_prefix head pre/\Yao Yar pre=true/\
follows_route Yv3 YV(dec_clock pre)Yl0 site/\child_run Yl0 site Qcx.finish_body fin/\Yl fin=Yl site.
Proof.
intros C At;destruct concrete_finish_calls as((D&P) &Initial&Only).
destruct(Yf8 _ _ _ D P QG.entry_call start fin _ C Initial eq_refl At eq_refl)as(p&site&Visit&Edge& [Bad|(fn&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRl in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "finish_child")p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc5(invokes_name(strlit "finish_child"))QG.entry_call start site p C Visit Marked)as Member.
change(List.In p(YTH(strlit "finish_child")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(YeF _ _ _ _ start site finish_invocation_route C Visit)as(iter&Hit&Follow).
destruct(YAQ start iter C Hit)as(head&pre&Begin&Prefix&On& ->).
exists head,pre,site;auto 9.
Qed.
End Qix.

Module QQI.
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
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax.
Section enclosing.
Variable mark:prog 64->bool.
Variable owner:funname.
Variable body:prog 64.
Variable ps:list(varname*shape).
Variable sh:shape.
Definition YdER:=excludes_site mark(fun _=>true).
Definition YdES(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=owner)||YaG mark(fun _=>true)d.
Hypothesis checked:forallb YdES(functions guestAst)=true.
Hypothesis decl:FLOOKUP Yi owner=Some(ps,(body,sh)).
Lemma YdET fs f params b rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(params,(b,rt)) ->forallb YdES fs=true ->
f<>owner ->YdER b=true.
Proof.
intros L T N;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold YdES,YaG in T;cbn[fst snd]in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma YdEU {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->YdER b=true \/b=body.
Proof.
intros C(vs&_&L&_);destruct(decide(f=owner))as[->|N];[right;exact(Yai _ _ _ _ _ _ _ _ _ C decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[params[q ret]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdET _ _ _ _ _ D checked N).
Qed.
Lemma YdEV {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->YdER p=true ->YdER q=true \/q=body.
Proof.
intros C Step;destruct Step;unfold YdER;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(YdEU _ _ _ _ _ _ C H).
- apply(YdEU _ _ _ _ _ _ C H).
Qed.
Theorem YdEW {F} root(start s:state 64 F)p:
code start=Yi ->YdER root=true ->reached root start p s ->mark p=true ->
exists en,reached root start body en/\reached body en p s.
Proof.
intros C Init R Mark;assert(All:forall q u,reached root start q u ->YdER q=true \/exists en,reached root start body en/\reached body en q u).
{ intros q u Site;induction Site;[now left|].
destruct IHSite as[Safe|(en&At&Within)].
- destruct(YdEV _ _ _ _(YP _ _ C _ _ Site)H Safe)as[S| ->];[now left|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[|exact Ok]. unfold YdER in Bad;destruct p;cbn[excludes_site]in Bad;rewrite Mark in Bad;discriminate.
Qed.
End enclosing.
End QQI.

Module QadO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qpt.
Definition YdEX mark key(p:prog 64):=match p with
|Seq _ b=>negb(mark b)|If _ _ _=>true|Dec k _ _ _=>negb(bool_decide(k=key))|_=>false end.
Lemma YdEY {F} mark key p q(s t:state 64 F):
child_run p s q t ->mark q=true ->YdEX mark key p=true ->
Yl t=Yl s/\FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Edge;destruct Edge;cbn[YdEX];intros On Ok;try discriminate Ok;try solve[split;reflexivity].
- split;[reflexivity|];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=key))as[E|E];[assert(B:bool_decide(x=key)=true)by(now apply bool_decide_spec);rewrite B in Ok;discriminate|reflexivity].
- rewrite On in Ok;discriminate.
Qed.
Fixpoint closed_register_path(n:nat)mark key goal:Prop:=match n with
|O=>YeZ mark QG.entry_call=[goal]
|S rest=>mark QG.entry_call=false/\forallb(YqF mark(@Ymj funname))(functions guestAst)=true/\forallb(YdEX mark key)(YdEE mark)=true/\closed_register_path rest(YiZ mark)key goal end.
Theorem YdEZ {F} n mark key goal(start:state 64 F):closed_register_path n mark key goal ->code start=Yi ->
forall q t,reached QG.entry_call start q t ->mark q=true ->
exists en,reached QG.entry_call start goal en/\reached goal en q t/\Yl t=Yl en/\FLOOKUP(locals t)key=FLOOKUP(locals en)key.
Proof.
revert mark;induction n as[|n IH];intros mark Checks C q t At On.
- pose proof(Yc5 mark QG.entry_call start t q C At On)as Hit;change(YeZ mark QG.entry_call=[goal])in Checks;rewrite Checks in Hit;destruct Hit as[<-|[]];exists t;split;[exact At|split;[apply reached_root|auto]].
- destruct Checks as(Off&Decl&Safe&Next);inversion At as[|p s q0 t0 Here Edge];subst;[congruence|].
pose proof(YdEF mark start s t p q Decl C Here Edge On)as Member.
apply forallb_forall with(x:=p)in Safe;[|exact Member].
assert(Up:YiZ mark p=true).
{ clear - On Edge C Here Decl;pose proof(YP _ _ C _ _ Here)as Cs;destruct Edge;cbn[YiZ];try exact On;try solve[rewrite On;reflexivity|rewrite On;apply orb_true_r].
- destruct(negb _)in On;rewrite On;[reflexivity|apply orb_true_r].
- discriminate(Yb2W _ _ Decl _ _ _ _ _ _ Cs H On).
- discriminate(Yb2W _ _ Decl _ _ _ _ _ _ Cs H On). }
destruct(IH _ Next C _ _ Here Up)as(en&First&Path&Frame&Word);destruct(YdEY mark key p q s t Edge On Safe)as(E&W).
exists en;split;[exact First|split;[eapply reached_child;eassumption|split;congruence]].
Qed.
Example rollback_register_path:closed_register_path 5(invokes_name YdEJ)(strlit "child")Yd4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdEa {F}(start s:state 64 F)child:
code start=Yi ->reached QG.entry_call start YdEK s ->Ya s(strlit "child")child ->
exists d,reached QG.entry_call start Yd4 d/\reached Yd4 d YdEK s/\Yl s=Yl d/\Ya d(strlit "child")child.
Proof.
intros C At W;destruct(YdEZ 5 _ _ _ start rollback_register_path C _ _ At eq_refl)as(d&Hit&Path&Eq&R).
exists d;split;[exact Hit|split;[exact Path|split;[exact Eq|unfold Ya in*;now rewrite<-R]]].
Qed.
End QadO.

Module QadP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qpt QjB Qce QadO.
Definition YdEb(p:prog 64):=match p with Seq(If(Cmp asm.Equal(Var Local k)(Const w))(Dec h _ _ _)_)_=>bool_decide(k=strlit "kind") &&bool_decide(w=n2w 2) &&bool_decide(h=strlit "empty")|_=>false end.
Definition YdEc:=List.repeat declaration_tail 11++ [seq_second;seq_second;seq_second].
Example dispatch_finish_route:unique_route YdEc YdEb Qcx.finish_body Yd4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint protected_declarations(n:nat)key(p:prog 64):=match n with O=>true|S m=>match p with Dec k _ _ q=>negb(bool_decide(k=key)) &&protected_declarations m key q|_=>false end end.
Lemma YdEd {F} n key rest p(s:state 64 F)q last:
protected_declarations n key p=true ->follows_route(List.repeat declaration_tail n++rest)p s q last ->
exists en,reached p s(drop_declarations n p)en/\Yl en=Yl s/\FLOOKUP(locals en)key=FLOOKUP(locals s)key/\follows_route rest(drop_declarations n p)en q last.
Proof.
revert p s;induction n as[|n IH];intros p s Check Path;[exists s;destruct p;split;try apply reached_root;auto|].
destruct p;cbn[protected_declarations]in Check;try discriminate Check;apply andb_true_iff in Check as(Other&Tail).
destruct Path as(b&u& [= <-] &Edge&R);destruct(IH _ u Tail R)as(en&Visit&Frame&Word&Follow).
destruct(YdEY(fun _=>true)key _ _ s u Edge eq_refl Other)as(E&W).
exists en;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact Visit]|split;[congruence|split;[congruence|exact Follow]]].
Qed.
Lemma YdEe {F} k e(s t:state 64 F):evaluate(Assign Global k e,s)=(None,t) ->
memory t=memory s/\memaddrs t=memaddrs s/\be t=be s/\locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];intro E;injection E as<-;repeat split;reflexivity.
Qed.
Theorem YdEf {F}(start d:state 64 F):
code start=Yi ->reached QG.entry_call start Yd4 d ->
exists fin ready mid,reached QG.entry_call start Qcx.finish_body fin/\reached Qcx.finish_body fin Ycr ready/\Yl ready=Yl fin/\
FLOOKUP(locals ready)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(Ycr,ready)=(None,mid) /\
memory d=memory mid/\memaddrs d=memaddrs mid/\be d=be mid/\FLOOKUP(locals d)(strlit "child")=FLOOKUP(locals mid)(strlit "child").
Proof.
intros C At;destruct(YeF _ _ _ _ start d dispatch_finish_route C At)as(fin&Hit&q1&s1& [= <-] &E1&q2&s2& [= <-] &E2&Path).
destruct(YdEd 9(strlit "child") [seq_second;seq_second;seq_second] (drop_declarations 2 Qcx.finish_body)s2 _ d eq_refl Path)as(ready&Decls&Fm&L&
q3&mid& [= <-] &E3&q4&p& [= <-] &E4&q5&end_& [= <-] &E5&_& ->).
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad&_)|(_&Run)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Set1)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad&_)|(_&Set2)];[discriminate Bad|].
exists fin,ready,mid;split;[exact Hit|split].
{ eapply reached_child;[|apply seq_left_run];eapply Yn;[|exact Decls];eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]. }
inversion E1;subst;inversion E2;subst;split;[exact Fm|split].
- rewrite L;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "child"=strlit "child"));[|congruence].
match goal with H:eval _(Var Global(strlit "ev"))=Some ?v|- _=>change(FLOOKUP(globals fin)(strlit "ev")=Some v)in H;exact(eq_sym H)end.
- split;[exact Run|].
destruct(YdEe _ _ _ _ Set1)as(M1&D1&B1&L1);destruct(YdEe _ _ _ _ Set2)as(M2&D2&B2&L2);rewrite M2,M1,D2,D1,B2,B1,L2,L1;auto.
Qed.
End QadP.

Module QDO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR QadP QadO QjB Qpe Qcp Qpt.
Lemma YdEg {F}(s t:state 64 F)hp child a b:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
YeT s hp child a b ->YeT t hp child a b.
Proof.
intros Mem Dom Byte(P&Q&W&V&Ra&Rb&Sep);unfold YeT;rewrite Mem;exact(conj P(conj Q(conj W(conj V(conj(YhG s t hp a Mem Dom Byte Ra)(conj(YhG s t hp b Mem Dom Byte Rb)Sep)))))).
Qed.
Theorem YdEh {F}(start s:state 64 F)child:
code start=Yi ->reached QG.entry_call start YdEK s ->Ya s(strlit "child")child ->
exists head pre site fin ready mid,reached QG.entry_call start driver head/\driver_prefix head pre/\Yao Yar pre=true/\
follows_route Yv3 YV(dec_clock pre)Yl0 site/\Yl fin=Yl site/\
reached QG.entry_call start Qcx.finish_body fin/\YF fin child/\
reached Qcx.finish_body fin Ycr ready/\Yl ready=Yl fin/\Ya ready(strlit "child")child/\
evaluate(Ycr,ready)=(None,mid) /\memory s=memory mid/\memaddrs s=memaddrs mid/\be s=be mid.
Proof.
intros C Hit W;destruct(YdEa start s child C Hit W)as(d&D&Path&Eq&Ch).
destruct(YdEf start d C D)as(fin&ready&mid&Within&Stage&Frame&Local&Run&Mem&Dom&Byte&Bound).
destruct(YdEQ start fin C Within)as(head&pre&site&Start&Prefix&On&Route&Edge&Fs).
assert(Keep:=Ylt(strlit "child")Ycr eq_refl _ _ _ Run Logic.I).
unfold Ya in Ch;rewrite Bound,Keep in Ch;exists head,pre,site,fin,ready,mid.
split;[exact Start|split;[exact Prefix|split;[exact On|split;[exact Route|split;[exact Fs|split;[exact Within|]]]]]].
split;[unfold YF;now rewrite<-Local|split;[exact Stage|split;[exact Frame|split;[exact Ch|split;[exact Run|]]]]].
change(memory(Yl s)=memory mid/\memaddrs(Yl s)=memaddrs mid/\be(Yl s)=be mid);rewrite Eq;auto.
Qed.
End QDO.

Module Qnm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4.
Theorem YdEi {F}(iter site:state 64 F):
code iter=Yi ->follows_route Yv3 YV iter Yl0 site ->
exists mid ep,evaluate(YfU,Ya5 iter)=(None,mid) /\Yl mid=Yl iter/\evaluate(Qd1.epilogue_call,mid)=(None,ep) /\Yl site=Yl ep.
Proof.
intros Code(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
assert(S1:s1=Ya5 iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad&_)|(_&Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad&_)|(_&Epi)];[discriminate Bad|].
assert(S6:s6=ep)by(inversion E6;reflexivity);subst s6.
assert(NotZero:~Ya mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w),Eq:(if _ then _ else _)=_|- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as<-;discriminate Eq end. }
destruct(YaN YI YfU(Ya5 iter))as(j&W).
destruct(YahL _ _ j Step W)as[(_&Same&_)|(pc&u&n&_&Call&N&Last&_)].
- exists mid,ep;split;[exact Step|split;[exact Same|split;[exact Epi|inversion E7;reflexivity]]].
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 iter)pc)u n Code Call N);unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcQ,Ya;cbn[set_var set_locals locals res_var];repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End Qnm.

Module QlQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 Qnm Qak.
Definition YYu {F}(s:state 64 F):=
eval s(Yba(strlit "ev")160)=Some(ValWord(n2w 0)) \/exists w,eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem YdEj {F}(iter site fin:state 64 F):
code iter=Yi ->follows_route Yv3 YV iter Yl0 site ->Yl fin=Yl site ->
YYu iter ->Yl fin=Yl iter.
Proof.
intros C Path E Healthy;destruct(YdEi iter site C Path)as(mid&ep&_&Same&Run&End).
assert(M:code mid=Yi)by(change(code(Yl mid)=Yi);now rewrite Same).
assert(H:YYu mid)by(change(YYu(Yl mid));now rewrite Same).
rewrite E,End,<-Same;destruct H as[Clean|(w&Snap&Size)];[exact(YdDw mid ep M Clean Run)|exact(YdEB mid ep w M Snap Size Run)].
Qed.
End QlQ.

Module QkB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR QadP QadO QjB Qpe Qcp Qpt QDO QlQ Qak.
Definition YCG {F}(s:state 64 F)child:=exists hp a b,w2n child+280<=dimword 64/\YeT s hp child a b.
Lemma YdEk {F}(s t:state 64 F):
~Ya s(strlit "kind")(n2w 2) ->evaluate(Ycr,s)=(None,t) ->t=s.
Proof.
intros Other Run;unfold Ycr in Run;cbn[drop_declarations Yh guestFn_finish_child body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals s)(strlit "kind"))as[[[k]| |]|]eqn:K;try discriminate Run.
cbn[ValWord asm.word_cmp]in Run;destruct(bool_decide(k=n2w 2))eqn:Is.
- apply bool_decide_spec in Is;subst k;contradiction.
- change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.
Lemma YTm {F}(s t:state 64 F)child:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YCG s child ->YCG t child.
Proof. intros M D B(hp&a&b&Room&R);exists hp,a,b;split;[exact Room|exact(YdEg s t hp child a b M D B R)]. Qed.
End QkB.

Module QCD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR QadP QadO QjB Qpe Qcp Qpt QDO QlQ Qak QkB QwC Qb8 QdH QdX QaI.
Theorem YdEl {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first old child a b:
Ydb s bs pl rows n bo arr tx log builder msg fence first old a b ->YH child ->Ybg s child msg ->
Ydb s bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G& (floor&R) & (A&B))Fr Links;destruct(YEl s bs pl rows n bo arr tx log builder msg fence first old floor a b G R A B)as(hp&H&Al&Cap&Pa&Pb&Wa&Wb&Ra&Rb&Apart&_).
pose proof Links as(Ac&St);split;[exact G|split;[|exact Links]];exists hp.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Cap;destruct Fr as(Low&_);lia).
split;[congruence|split;[congruence|]].
exact(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(Y7G s hp a child(proj1 Ra)Floor)(Y7G s hp b child(proj1 Rb)Floor))))))).
Qed.
End QCD.

Module QDB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR QadP QadO QjB Qpe Qcp Qpt QDO QlQ Qak QkB QwC Qb8 QdH QdX QaI Qad Qbj QeP Qfi Qa5 Qbz.
Theorem YdEm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent child a b:
Ydb s bs pl rows n bo arr tx log builder msg fence first parent a b ->YH child ->
(forall hp,Yo s hp ->Yo t hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) ->
Yaa(memory t)child 168=Yaa(memory s)parent 168 ->Yaa(memory t)child 176=Yaa(memory s)parent 176 ->
Ydb t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G& (floor&R) & (A&B))Fr Heap Bs Ts Dom Byte Keep Ca Cb.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first parent floor a b G R A B)as(hp&H&Al&Cap&Pa&Pb&Wa&Wb&Ra&Rb&Apart&_).
assert(Hi:w2n hp<=scratchStart)by(exact Cap).
split;[apply(YVb s t bs pl rows n bo arr tx log builder msg fence first hp hp G H(Heap hp H)Al(conj(N.le_refl _)Cap)Bs Ts Dom Byte);intros;apply Keep;lia|].
assert(P:forall r,YaP s hp r ->YaP t hp r).
{ intros r Row;apply(Yep s t hp r Row Dom Byte).
destruct Row as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&End).
pose proof(YcA s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound);apply Keep;lia. }
assert(Low:w2n hp<=w2n child)by(destruct Fr as(Low&_);lia).
split.
- exists hp;split;[congruence|split;[congruence|]];pose proof(P a Ra)as At;pose proof(P b Rb)as Bt.
exact(conj Wa(conj Wb(conj At(conj Bt(conj Apart(conj(Y7G t hp a child(proj1 At)Low)(Y7G t hp b child(proj1 Bt)Low))))))).
- destruct G as(h0&old&fresh&warm&H0&_&Bound&_&_&_&Stop&Top&_).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;injection H0 as E;now symmetry);subst h0.
unfold Ybg;rewrite Ca,Cb,A,B;split;unfold Yaa;f_equal;symmetry;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QDB.

Module Q6k.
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
Import Qap Qgp Qe3 Qbz Qks Qaal QiU QcA Qmb QgM.
Theorem YdEn input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->Ya x(strlit "msg")msg ->Yj x msg 152=Word tab ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory x)msg i)+32<=scratchStart) ->
Ydc t child msg/\Yaa(memory t)child 176=Yaa(memory t)msg 160/\YPI t child 168 264/\YPI t child 176 272.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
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
destruct(Ye9 v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Yaa(memory en)msg 120);pose proof(Ybp en msg 120)as L.
pose proof(YGi en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(Yd5A input ctxt s0 k en t msg(n2w 0) (ValWord child)hp fp sp D Visit Kind Msg(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_)))))))Sized Room Fit Tabs Run)as(ch& [= <-] &Global& (Addr&Storage) &Sa&Sb).
destruct(YUN en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
split;[|split;[|exact(conj Sa Sb)]].
2: { rewrite Storage;unfold Yaa;rewrite Keep;[reflexivity|rewrite Yq by lia;lia]. }
exists tab;split;[exact Global|split].
- pose proof(Ybp t child 168)as Word;rewrite Addr in Word;unfold Yaa in Word;change(Yj en msg 152=panSem.Word tab)in Slot;unfold Yj in Slot;rewrite Slot in Word;exact Word.
- unfold Yj;rewrite Keep;[exact Slot|rewrite Yq by lia;lia].
Qed.
End Q6k.

Module QDw.
Import Qbp Qad QNE.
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
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qmb Qr6 QuJ QlR QaY Qdi QY Qb1 QgK QKQ Qa3 Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ych&&
call_global_check k(preserves_key k 10)Yfs.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbz Qac1 Qks Qac2 QaA QcA Q6k QgM.
Lemma YdEo input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->YgX s msg te ->
YaZ s bs pl rows n bo arr tx log builder ->
evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YlX after frame/\
Yj after frame 112=panSem.Word msg/\YgX after msg te/\YaZ after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\forall fence first,YcV s bs pl rows n bo arr tx log builder msg fence first ->Ydc after frame msg/\Yaa(memory after)frame 176=Yaa(memory after)msg 160/\YPI after frame 168 264/\YPI after frame 176 272.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgF _ _ _ _ process_open_site _ _ _ _ _(reached_root Ych s)Run)as(b&z&Path&At&_&E).
destruct(Yrs _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YP _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y9X L)as ->.
destruct(Ye9 v(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQF 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(YZU _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YA5 _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1p input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd3V s b msg Path Msg)as(Bm&Mem).
assert(Fb:YgX b msg te)by(unfold YgX,Yj in*;now rewrite Mem).
destruct(Yd3T input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ych s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbG key _(Ybx key 10)Yfs Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YHs _ _ _ _ _ _ _(YP _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
pose proof G as(hp&old&fresh&H&Al&Hi&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y49 s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd8R s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Yaa(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Yaa;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(YdEn input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End QDw.

Module QQN.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import QZ QY Qj3.
Open Scope N_scope.

Lemma YdEp {F} (s t:state 64 F)msg floor:
w2n msg+176<=dimword 64 ->floor<=w2n msg ->
memaddrs t=memaddrs s ->
(forall a,floor<=w2n a ->memory t a=memory s a) ->
Yiw s msg ->Yiw t msg.
Proof.
intros Room Above Domain Keep(flag&Read&Choice).
assert(Fields:forall i,i<176 ->
memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i B. apply Keep. rewrite Yq by lia. lia. }
exists flag. split.
- unfold Yj in*. rewrite Fields by lia. exact Read.
- destruct Choice as[Zero|Value]; [left;exact Zero|right].
cbn[mem_load mem_load_f]in Value|- *.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs t)One))%w
with(n2w 8:word 64).
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w
with(n2w 8:word 64)in Value.
repeat rewrite<- WORD_ADD_ASSOC in Value|- *.
repeat rewrite word_add_n2w in Value|- *.
rewrite Domain. repeat rewrite Fields by(cbn;lia). exact Value.
Qed.
End QQN.

Module QoU.
Import Base.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panSem.
Import QU QNd QN QeY Qacf QGw.
Open Scope N_scope.
Definition Yl7 {F}(s:state 64 F):=exists tr addr a b c d,
Ya s(strlit "transfer")tr/\Ya s(strlit "code_address")addr/\
FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) /\(tr=n2w 0 \/quad a b c d=YI1).
End QoU.

Module Q2R.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 QaN Qs3 Qa7 Qag Qaa Qch Qbr Qkl QnE QkQ Qgu Qap QkY QeY QjP Qac.
Lemma YdEq {F}(s t:state 64 F)ev empty keys:
(forall key,List.In key keys ->framed key YEG=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u last,reached Ybn s(snd YxF)u/\
evaluate(snd YxF,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
YAS keys s u/\ Yl t=Yl last/\ globals u=globals s/\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydq _ _ _ _ _(Ymh YEG eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YUt(snd YxF),u)=(Some(panSem.Return(ValWord(n2w 1))),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YUt,u))as[[r|]mid]eqn:Guard.
{ injection Tail as -> ->;discriminate(Yap0 _ _ _ Guard). }
destruct(Yaoz _ _ Guard)as(-> &_).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member)as(Fk&Kmsg&Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(Ybk key YEG Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G Foot)].
Qed.

Theorem YdEr {F}(s t:state 64 F)ev empty keys:
prefix_target child_msg_mark keys(snd YxF)=Some child_msg_site ->
(forall key,List.In key keys ->framed key YEG=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybn s child_msg_site v/\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last/\YAS keys s v/\globals v=globals s/\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(YdEq s t ev empty keys Keys C E Empty Run)as(u&z&At&Tail&Slots&Outer&G&Foot).
destruct(YgF _ _ _ _ Cut _ _ _ _ _ At Tail)as(v&last&Path&Here&Args&Bind).
destruct(YfH _ _ _ _ _ Path)as(w&Prefix&Data).
assert(Cu:code u=Yi)by(rewrite(Yll _ _ _ _ At);exact C).
pose proof(Yf5 _(@Yd53 F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z' &Back&Exit).
rewrite Tail in Back;injection Back as<-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
Qed.
End Q2R.

Module QMT.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 QaN Qs3 Qa7 Qag Qaa Qch Qbr Qkl QnE QkQ Qgu Qap QkY QeY QjP Qac Q2R.
Definition YdEs:=List.map strlit["transfer";"code_address";"value";"out_size"].



Theorem YdEt {F}(s t:state 64 F)ev empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybn s child_msg_site v/\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last/\YAS YdEs s v/\globals v=globals s/\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YdEr;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[]]]]];repeat split;discriminate||reflexivity.
Qed.
End QMT.

Module QadQ.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qzt QeY.
Import MessageFields Qa6 Qvk.
Definition YdEu:=firstn 2 Yaog.
Definition YdEv:=skipn 3 Yaog.
Definition after_address:=write_fields YdEv Yadk.
Definition YdEw:=Seq(Store(message_slot 104)(local_arg "code_address"))after_address.
Lemma YdEx {F}(s t:state 64 F)m a b c d:
Ya s(strlit "m")m ->FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->
evaluate(Store(message_slot 56)(local_arg "value"),s)=(None,t) ->
forall off,List.In off[56;64;72;80] ->memaddrs s(m+n2w off)%w.
Proof.
intros M V Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
assert(A:eval s(message_slot 56)=Some(ValWord(m+n2w 56)%w))by exact(Ybd s _ _(n2w 56)M).
rewrite A in Put;change(eval s(local_arg "value"))with(FLOOKUP(locals s)(strlit "value"))in Put;rewrite V in Put.
change(flatten(quad a b c d))with[panSem.Word a;panSem.Word b;panSem.Word c;panSem.Word d]in Put.
cbn[ValWord mem_stores]in Put;unfold mem_store in Put;change(byte.bytes_in_word:word 64)with(n2w 8:word 64)in Put.
repeat rewrite<-WORD_ADD_ASSOC in Put;repeat rewrite word_add_n2w in Put.
repeat match type of Put with context[classical_dec ?P]=>destruct(classical_dec P)in Put;[|discriminate Put]end.
intros off[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem YdEy {F}(s t:state 64 F)m parent gas bank tr st dis addr a b c d ret:
Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->scalar_inputs s ->
Ya s(strlit "gas")gas ->Ya s(strlit "reservoir")bank ->
FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->Ya s(strlit "transfer")tr ->
Ya s(strlit "is_static")st ->Ya s(strlit "disable_pre")dis ->Ya s(strlit "code_address")addr ->
evaluate(Yadj,s)=(Some(panSem.Return ret),t) ->
(forall off,List.In off[56;64;72;80] ->memaddrs t(m+n2w off)%w) /\ret=ValWord m/\ Yj t m 136=panSem.Word tr/\Yj t m 104=panSem.Word addr/\
Yj t m 56=panSem.Word a/\Yj t m 64=panSem.Word b/\Yj t m 72=panSem.Word c/\Yj t m 80=panSem.Word d.
Proof.
intros M P Sc G B Quad Tr St Dis Addr.
rewrite checked_message_program;intro E.
destruct(Yaoj Yaof _ _ _ _ _ M Sc Yaom E)as(v&Lv&Fv&T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(YcO _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(YcO _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(YcO _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(YaSu x y(message_slot 56)(local_arg "value")m 56 a b c d(Ybd x _ _ _ Mx)Qx Put2)as Wide.
destruct(Ybj _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
change(evaluate(write_fields YdEu YdEw,y)=(Some(panSem.Return ret),t))in T3.
assert(First:List.Forall(fun f=>Yaoh(snd f))YdEu)by(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12).
destruct(Yaoj YdEu _ _ _ _ _ My Sy First T3)as(u&Lu&Fu&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(h&PutAddr&End).
assert(Mu:Ya u(strlit "m")m)by(unfold Ya;rewrite Lu;exact My).
assert(Au:Ya u(strlit "code_address")addr)by(unfold Ya;rewrite Lu,LS;exact Addr).
destruct(local_store_frame _ _ _ _ _ 104 Mu Au PutAddr)as(Lh&NewAddr&Fh).
assert(Lhs:locals h=locals s)by congruence.
assert(Mh:Ya h(strlit "m")m)by(unfold Ya;rewrite Lhs;exact M).
assert(Sh:scalar_inputs h)by(unfold scalar_inputs,Ya;rewrite Lhs;exact Sc).
assert(Rest:List.Forall(fun f=>Yaoh(snd f))YdEv)by(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12).
destruct(Yaoj YdEv _ _ _ _ _ Mh Sh Rest End)as(z&Lz&Fz&Finish).
assert(L:locals z=locals s)by congruence.
destruct(Yado z t m parent tr st dis ret)as(actual&Read& -> &Depth&Flag&Ft);
try solve[unfold Ya;rewrite L;assumption];try exact Finish.
split;[rewrite(proj1(evaluate_invariants _ _ _ _ T2));exact(YdEx x y m a b c d Mx Qx Put2)|].
split;[reflexivity|split;[exact Flag|]].
Ltac other_fields:=intros i I;cbn in I;repeat destruct I as[<-|I];try contradiction;frame_offsets.
split;[unfold Yj;rewrite Ft,Fz;[exact NewAddr|other_fields|other_fields]|].
repeat split;unfold Yj;rewrite Ft,Fz,Fh,Fu,Wide,YTz;
try other_fields;try frame_offsets;try reflexivity;cbn[limb_writes];repeat constructor;cbn[fst];change(dimword 64)with 18446744073709551616;lia.
Qed.
End QadQ.

Module QadR.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk QadQ Qj3 QGw.
Theorem YdEz {F}(s t:state 64 F)fp sp gas bank tr addr a b c d ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->Yaoo s gas bank ->
Ya s(strlit "transfer")tr ->Ya s(strlit "code_address")addr ->
FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\Yj t m 136=panSem.Word tr/\
Yj t m 104=panSem.Word addr/\mem_load(Comb[One;One;One;One])(m+n2w 56)%w(memaddrs t)(memory t)(structs t)=Some(quad a b c d).
Proof.
intros C Sp Fp Ordered Args Tr Addr Value E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(QiG.YQU _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yaop alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
destruct(Yaoq s u parent m gas bank Args)as(Sc&Gas&Bank&_&tf&st&dis&_&St&Dis).
assert(Keys:Ya entry(strlit "transfer")tr/\Ya entry(strlit "code_address")addr/\FLOOKUP(locals entry)(strlit "value")=Some(quad a b c d)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Tf&Address&Quad).
destruct(YdEy entry z m parent gas bank tr st dis addr a b c d ret M P Sc Gas Bank Quad Tf St Dis Address Fields)
as(Domain& -> &Flag&Ca&A&B&C0&D).
exists m;split;[reflexivity|split;[exact Low|split;[exact Room|split;[exact Flag|split;[exact Ca|]]]]].
change(mem_load(Comb[One;One;One;One])(m+n2w 56)%w(memaddrs z)(memory z)(structs z)=Some(quad a b c d)).
cbn[mem_load mem_load_f].
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs z)One))%w with(n2w 8:word 64).
repeat rewrite<-WORD_ADD_ASSOC;repeat rewrite word_add_n2w.
change(56+8)with 64;change(56+(8+8))with 72;change(56+(8+(8+8)))with 80.
repeat match goal with|-context[classical_dec ?R]=>destruct(classical_dec R)as[In|Missing];[clear In|exfalso;apply Missing;apply Domain;cbn;auto]end.
unfold Yj in A,B,C0,D;rewrite A,B,C0,D;reflexivity.
Qed.
End QadR.

Module QO1.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QMT Qac.
Import MessageFields QadR QoU Qj3 QeY QGw Qq7.
Lemma YdF0 {F}(s t:state 64 F):
Yl7 s ->YAS YdEs s t ->Yl7 t.
Proof.
intros(tr&addr&a&b&c&d&Tr&Addr&Value&Q)Slots.
exists tr,addr,a,b,c,d;unfold Ya in*;rewrite !Slots by(cbn;tauto);auto.
Qed.

Theorem YdF1 {F}(s t:state 64 F)vs ls rt fp sp gas bank m:
code s=Yi ->Yl7 s ->
extra.OPT_MMAP(eval s)Yaow=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->Yaoo(set_locals ls(dec_clock s))gas bank ->
evaluate(Yh guestFn_child_message,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord m)),t) ->
Yiw t m.
Proof.
intros C(tr&addr&a&b&c&d&Tr&Addr&Value&Choice)Args Look Sp Fp Ord Inputs Body.
assert(Scalars:Ya(set_locals ls(dec_clock s))(strlit "transfer")tr/\
Ya(set_locals ls(dec_clock s))(strlit "code_address")addr/\
FLOOKUP ls(strlit "value")=Some(quad a b c d)).
{ cbn[Yaow List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Tr,Addr,Value in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
repeat split;reflexivity. }
destruct Scalars as(T&A&Q).
destruct(YdEz(set_locals ls(dec_clock s))t fp sp gas bank tr addr a b c d(ValWord m)C Sp Fp Ord Inputs T A Q Body)
as(msg& [= <-] &_&_&Flag&_&Wide).
exists tr;split;[exact Flag|destruct Choice as[Z|Z];[auto|right;now rewrite<-Z]].
Qed.
End QO1.

Module QadS.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QMT Qac QoU QO1 Qj3.
Theorem YdF2 {F}(s t:state 64 F)ev rec tail empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yjf ev rec tail ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybn s launch_tail site/\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168/\Yj site m 160=Yj s ev 176/\
Yl t=Yl last/\(forall a,(w2n a<w2n fp \/ (w2n ev<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Yl7 s ->Yiw site m).
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YdEt s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qs3.child_msg_site,Ybn in Bind,Here;rewrite Yaox in Bind,Here.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Here);exact C).

destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YJa(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd58(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YP7(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yj v ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Frame;intros i In Eq;apply Qa6.Ydn in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YVK(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)
Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbD _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ intro Q;change(Yiw endc m);eapply YdF1;[exact Cv|exact(YdF0 s v Q Slots)|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End QadS.

Module QAe.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap QwW QBz Qmd QiG QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 Qs3 Qgp QbF QZ QcZ QVi QaK Qa69 Qnu Qba QaN Qch Qbr QkY QdU.
Definition open_mark(p:prog 64):=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition YdF3:=[strlit "cm";strlit "kind"].
Definition YdF4:=Yh guestFn_start_child.
Definition YfE:=match prefix_target open_mark YdF3 YdF4 with Some target=>target|None=>panLang.Skip end.


Definition Y3j:=[Var Local(strlit "cm");Var Local(strlit "kind")]:list(exp 64).










Import Qdt QbD QmG.
End QAe.

Module QadT.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 QwW QBz Qmd QiG QaG Qa6 Qa0 QaP Qog QqM QaZ Qay QJ Qe5 Qx7 Qkl QnE Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 Qs3 Qgp QbF QZ QcZ QVi QaK Qa69 Qnu Qba QaN Qch Qbr QkY QdU QAe Qq7 Ql5 Qdt Qap QxI Qgu Qbz QuA Qac.
Lemma YdF5 {F} root(start s t:state 64 F)m ret:
code s=Yi ->Ya s(strlit "cm")m ->reached root start launch_tail s ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists entry pushed value,reached root start(Yh guestFn_start_child)entry/\
evaluate(Yh guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
Yl t=Yl pushed/\Yl entry=Yl s/\Ya entry(strlit "cm")m/\Ya entry(strlit "kind")(n2w 1) /\
YiP entry YfD/\ (forall n,Ya s(strlit "out_size")n ->Ya entry(strlit "out_size")n).
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(Yql _ _ _ _ _ _ E)as(vs&p&ls&rt&rv&z&A&L&Body&Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
assert(Tick:clock s<>0).
{ destruct(Ydq _ _ _ _ _(Ymh(discard "start_child" launch_args)eq_refl)E)as(mid&Call&_).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(Yb6H s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdF4,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros n Out;unfold Ya in Out.
match goal with Q:FLOOKUP(locals s)(strlit "out_size")=Some ?v|- _=>
change(Some v=Some(ValWord n));congruence end.
Qed.
End QadT.

Module QadU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qak QkY Qgu QJ QAe Qag QaZ Qay QcK Qwg.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YdF6 {F} root(start s t:state 64 F)msg ret:
reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->
Ya s(strlit "kind")(n2w 1) ->YiP s YfD ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start YfE u/\evaluate(YfE,u)=(Some(panSem.Return ret),last) /\
Yy u=Yy s/\Yy t=Yy last/\
Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\YiP u(strlit "csnap"::YfD).
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Body& ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(Mu:Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1))
by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(Yge,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[Yge Yh guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(Ydq Yge _ u last ret(fun a b x Bad=>Yio Yge eq_refl a b _ Bad)Body)
as(z&First&Guard);rewrite P in First;injection First as<-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YcQp g q _ _ _ eq_refl Guard)as Pass end.
destruct(YLZ _ _ _ _ _ _ _ Guard)as(_&Tail).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
intros key[<-|In].
+exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Scalars key In)as(w&Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfD List.map List.In]in In;intuition discriminate|exact Val].
Qed.
End QadU.

Module QBc.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import Qyl QkY Qdt QadT QadU Qac QAe Qgu Qc5 Ql5 QS5 MessageFields.
Theorem YdF7 {F} root(start s t:state 64 F)m ret:
code start=Yi ->Ya s(strlit "cm")m ->reached root start Qq7.launch_tail s ->
evaluate(Qq7.launch_tail,s)=(Some(panSem.Return ret),t) ->
exists en opened frame ready endcall rv,reached root start(Yh guestFn_frame_open)en/\Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 1) /\Yy en=Yy s/\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start YmC ready/\Yl ready=Yl opened/\YiP ready(strlit "csnap"::YfD) /\
evaluate(YmC,ready)=(Some(panSem.Return rv),endcall) /\Yy t=Yy endcall.
Proof.
intros C0 Cm0 Site Exec;pose proof(YP _ _ C0 _ _ Site)as C;destruct(YdF5 root start s t m ret C Cm0 Site Exec)as(st&pushed&rv&Reach&Child&End&EntryFrame&Mc&Kind&Keys&_).
destruct(YdF6 root start st pushed m rv Reach Mc Kind Keys Child)as(caller&endcall&At&Run&Data&Exit&Cm&K&Scalars).
assert(Cc:code caller=Yi)by(exact(YP _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y3j)YmC,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y3j)YmC)caller)in At.
destruct(Yql _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y3j p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y3j extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,Yadf in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yy caller=Yy s);exact(eq_trans Data(f_equal(@Yy _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|exact(eq_trans(f_equal(@Yy _)End)Exit)]]]].
Qed.
End QBc.

Module QFS.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Lemma linked_header_below_scratch {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall off,off=168 \/off=176 ->w2n(Yaa(memory s)ev off)+32<=scratchStart.
Proof.
intros(G& (h&Rows) &A&B).
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first ev h a b G Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&_).
assert(Bound:forall r,YaP s hp r ->w2n(Yx r)+88<=w2n hp).
{ intros r((Base&Width&Wide&Rep) &_);exact(proj2(proj2(YcA s hp _ _ _ _ Rep Base Wide _ _(or_introl(conj eq_refl eq_refl))))). }
change(w2n hp<=scratchStart)in Limit;intros off[->| ->];[rewrite<-Pa;pose proof(Bound _ Ra)|rewrite<-Pb;pose proof(Bound _ Rb)];lia.
Qed.
Import QQN Qj3 QoU Qac Qag QadS QBc QdX.
Theorem YdF8 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjf ev rec tail ->
Ydb s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en opened child,reached Ybn s(Yh guestFn_frame_open)en/\reached QG.entry_call start(Yh guestFn_frame_open)en/\evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YH child/\w2n child+280<=w2n ev/\
YPI opened child 168 264/\YPI opened child 176 272/\(exists childrec,scratchStart<=w2n childrec/\w2n childrec+104<=w2n child/\Ya3 opened child childrec) /\Ydb opened bs pl rows n bo arr tx log builder rootmsg fence first child a b/\
exists ready endcall rv,reached Ybn s Qgu.YmC ready/\Yl ready=Yl opened/\Qgu.YiP ready(strlit "csnap"::Qgu.YfD) /\evaluate(Qgu.YmC,ready)=(Some(panSem.Return rv),endcall) /\Yy t=Yy endcall/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yj ready child 112=panSem.Word cm/\w2n child+280<=w2n cm/\w2n cm+176<=dimword 64/\(Yl7 s ->Yiw ready cm).
Proof.
intros D start Site Ev(hp&fp&sp& (Hp&Fp&Sp) &Order)Ar Geo Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeE input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YdF2 s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Keep&Qmsg).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
pose proof(Yn _ _ _ _ _ _ Site R)as At.
destruct(YdF7 Ybn s site last msg _(proj1 Ms)Cm R Launch)
as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(Yn _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbI hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YLF;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbI;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:Yaa(memory en)msg 152=Yaa(memory s)ev 168).
{ unfold Yaa;rewrite Mem;unfold Yj in Addr;rewrite Addr;reflexivity. }
assert(B:Yaa(memory en)msg 160=Yaa(memory s)ev 176).
{ unfold Yaa;rewrite Mem;unfold Yj in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_&Limit&Floor&_).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbD _ _ _ _ Reach),(YbD _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YGi en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(exact(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yqb en)by(exact(YeE input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YUN en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend&Old&_).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
destruct(Y5c en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&SeparatedRanges).
destruct(Yd1O input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M
ltac:(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom
ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)
as(child2& [= <-] &Active& (H1&H2) &S1&S2).
destruct(YS1 en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40) (Ybp en msg 48)Open)as(other&Far& [= <-] &_&_&Ptr&_).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YGM en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YTp en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Stack&_).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(Ytf _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yy _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yj(Yl ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(Yiw(Yl ready)msg);rewrite AF;change(Yiw opened msg).
apply(YdEp site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbD _ _ _ _ LocalOpen),(YbD _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yy _)AF)as Frozen;change(Yy ready=Yy opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_&Bound);rewrite(YbG key _(Ybx key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do&_&By&_).
apply(YdEm s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yo in H;rewrite Hp in H;injection H as<-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End QFS.

Module QGS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR QadP QadO QjB Qpe Qcp Qpt QDO QlQ Qak QkB QwC Qb8 QdH QdX QaI Qbz QCD.
Definition YdF9 {F}(s t:state 64 F)child:=
Yaa(memory t)child 168=Yaa(memory s)child 168/\Yaa(memory t)child 176=Yaa(memory s)child 176.
End QGS.

Module Qmw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ QBl QGi Qhz Qgl Qad4 QpU QdH Qd4 Qap Qa6 Qbn QQC Qad5 QGS Qd3 QbZ QnO.
Definition Ypg {F}(s t:state 64 F)(ev:word 64):=forall addr,w2n ev+280<=w2n addr ->memory t addr=memory s addr.
Lemma YdFA(ev addr:word 64)off:w2n ev+280<=w2n addr ->off<280 ->addr<>(ev+n2w off)%w.
Proof. intros Low Small E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(pose proof(w2n_lt addr);lia);lia. Qed.
Lemma YdFB {F}(s t:state 64 F)ev root:
Ypg s t ev ->YH root ->w2n ev+280<=w2n root ->YdF9 s t root.
Proof.
intros High(_&Room&_)Order;change(w2n root+280<=2965299200)in Room;split;unfold Qbz.Yaa;f_equal;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdFC {F}(s t:state 64 F)f args p ls rt ev r:
Ydr Y7C f=true ->mapped s ->YF s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Ypg s t ev.
Proof.
intros Name M Ev Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&Look&_);rewrite(proj1 M)in Look.
pose proof(Ywf _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Y5y ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YBA p en ev _ _ addr(proj1 M)Ev(YyU _ _ Globals) (Ywf _ _ Calls)Check Away)as Safe.
exact(YgR p en addr(proj1 M)Safe(p,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
intros addr High;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply YdFA;lia.
Qed.
Lemma YdFD {F}(s t:state 64 F)ev r:
mapped s ->YF s ev ->YH ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->Ypg s t ev.
Proof.
intros M Ev Fr Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YCi s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
exact(proj2(proj2(YEq s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YOG s t tag exn(proj1 M)Run):memory t=memory s). }
intros addr High;apply Keep;apply YdFA;lia.
Qed.
Lemma YdFE {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Ygq s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->Ypg s t ev.
Proof.
intros M Fr Ev Stack Width Run Flow addr High.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hptr&Bottom&Floor&Ordered&Top).
assert(Free:YdD6 ev addr)by(intros i[<-|[<-|[<-|[]]]];apply YdFA;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDB s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)addr ltac:(lia)Free).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qmw.

Module QGB.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QaF Qmi Qacm Qgu MessageFields Qd4 Qb8 QdX.
Import Qmw.
Theorem YdFF {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:
reached root start YmC s ->mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya3 s child rec ->Ydb s bs pl rows n bo arr tx log builder msg fence first child a b ->
YiP s(strlit "csnap"::YfD) ->evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
exists en last out,reached root start(Yh guestFn_frame_start)en/\mapped en/\
Ya3 en child rec/\Ydb en bs pl rows n bo arr tx log builder msg fence first child a b/\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yy t=Yy last/\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap(Ev&Cur&Empty&Stack)G Keys Run.
destruct(YdBZ root start s t rec ret Site M Cur Keys Run)as(en&last&out&R&Me&Gl&_&_&Keep&Body&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off&Size& ->);rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:Ya3 en child rec).
{ split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&fp&top&Base&Height&Cap&Rest);exists base,sp,cap,fp,top.
unfold Yj in*;rewrite !Header by lia;rewrite Gl;auto. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]].
apply(YdEm s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold Yo in*;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(YbD _ _ _ _ R),(YbD _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold Yaa;rewrite Header by lia;reflexivity.
- unfold Yaa;rewrite Header by lia;reflexivity.
Qed.
End QGB.

Module QG2.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QQN QoU Qj3.
Theorem YdFG input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjf ev rec tail ->
Ydb s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists head last out child cr,reached Ybn s(Yh guestFn_frame_start)head/\
YH child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
YgT head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\
evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yy t=Yy last/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(Yl7 s ->Yiw head(Yaa(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo G Run.
destruct(YdF8 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo G Run)as(en&opened&child&_&_&Open&Active&Fr&SeparatedRanges&_&_& (cr&Low&Gap&Stack) &Rows&ready&endcall&rv&After&AF&Scalars&Resumed&Last&HighReady&cm&Ptr&Csep&Room&Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yil opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St&Gr).
destruct(YdFF Ybn s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site After))Fr Low Gap St Gr Scalars Resumed)as(head&last&out&R&Map&S&Gout&Body&End&HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj SeparatedRanges(conj Low(conj Gap(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_)))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:Yaa(memory head)child 112=cm).
{ unfold Yaa;rewrite HighHead.
- unfold Yj in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YdEp ready head cm(w2n child)Room ltac:(lia));[rewrite(YbD _ _ _ _ R),(YbD _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End QG2.

Module QadV.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ QaAJ QaRJ QqM Qhu.
Definition dispatch_guard:=match Ykh with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Lemma YdFH {F}(s t:state 64 F):code s=Yi ->
evaluate(Ycac,s)=(None,t) ->Yy t=Yy s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[Ycac Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,YbSZ in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[[res|]z]eqn:Run in E;[destruct res|];try discriminate E.
destruct(_&&_)%bool in E;[|discriminate E].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval _ _)as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E.
- rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(If _ _ _,_))as[[o|]u]in E;try discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as<-;exact(YbSY entry z _ C Run).
Qed.
Lemma YdFI {F}(s t:state 64 F):code s=Yi ->
evaluate(dispatch_guard,s)=(None,t) ->Yy t=Yy s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[dispatch_guard Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E.
- exact(YdFH _ _ C E).
- rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;reflexivity.
Qed.
Theorem YdFJ {F}(s t:state 64 F):code s=Yi ->
evaluate(Ykh,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Yy t=Yy s.
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&_&Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>change(evaluate(Seq dispatch_guard Ycaf,st)=(Some(panSem.Return(ValWord(n2w 0))),last))in Run end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_guard,_))as[[res|]u]eqn:Guard in Run.
- injection Run as -> ->;assert(Return:forall st t':state 64 F,forall x,evaluate(dispatch_guard,st)=(Some(panSem.Return x),t') ->x=ValWord(n2w 1)).
{ apply(YL3 YaoZ(fun v=>v=ValWord(n2w 1))).
- intros e Q st x Eval;destruct e;try discriminate Q;apply bool_decide_spec in Q;subst;injection Eval;auto.
- reflexivity. }
discriminate(Return _ _ _ Guard).
- exact(eq_trans(Ycag u last _(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C)Run)(YdFI(set_var(strlit "ca")v s)u C Guard)).
Qed.
End QadV.

Module QkG.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba Qxi QeZ.
Definition YnR {F}(s:state 64 F):=exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 32=panSem.Word(n2w 1).
Lemma YdFK {F}(s t:state 64 F):Yy t=Yy s ->YnR s ->YnR t.
Proof. intros Data(rec&R&V);assert(G:globals t=globals s)by exact(f_equal snd Data);assert(M:memory t=memory s)by exact(f_equal fst Data).
exists rec;unfold Yj;rewrite G,M;auto. Qed.
Lemma YdFL {F}(s:state 64 F):YRL s ->YnR s.
Proof.
unfold YRL,Yba,Yfn;cbn[eval extra.OPT_MMAP];destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate.
change(eval s(Yba(strlit "cur_cont")32)=Some(ValWord(n2w 1)) ->YnR s) ||idtac.
intro LoadedValue;exists rec;split;[exact R|].
assert(A:eval s(Yfn(strlit "cur_cont")32)=Some(ValWord(rec+n2w 32)%w))by(apply Ydx;exact R).
assert(V:eval s(Yba(strlit "cur_cont")32)=Some(ValWord(n2w 1))).
{ unfold Yba;cbn[eval];rewrite A;cbn[eval extra.OPT_MMAP]in LoadedValue;exact LoadedValue. }
exact(Ymk s _ _ _ A V).
Qed.
Lemma YdFM {F}(s t:state 64 F)ret:
evaluate(Y39,s)=(Some(panSem.Return ret),t) ->
YnR t \/(Ya s(strlit "done")(n2w 0) /\Yy t=Yy s).
Proof.
intro E;cbv[Y39 Yh guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;destruct(FLOOKUP(locals s)(strlit "done"))as[[[w]| | ]|]eqn:D;try discriminate E.
destruct(classical_dec(w=n2w 0))as[->|Nz].
- right;split;[exact D|];cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as _<-;reflexivity.
- left;cbn[word_cmp ValWord]in E;assert(N:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite N in E;change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(Store ?a ?v,s)]=>destruct(evaluate(Store a v,s))as[[o|]u]eqn:Write in E end.
+injection E as ->_;exfalso;lazymatch type of Write with evaluate(?p,_)=_=>exact(Yio p eq_refl _ _ _ Write)end.
+rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _<-|discriminate E].
assert(Cur:exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Write as Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval extra.OPT_MMAP]in Check.
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate Check;eexists;reflexivity. }
destruct Cur as(rec&R);destruct(YbH s u(Yfn(strlit "cur_cont")32)(Const(n2w 1))_(n2w 1)(Ydx _ _ _ _ R)eq_refl Write)as(_&Cell&_).
destruct(Ybj _ _ _ _ Write)as(_&G);exists rec;split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G;exact R|exact Cell].
Qed.
End QkG.

Module Qxk.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ QaAJ Qach QaRJ Qacg Qj3 Qaci QadV QkG QzB.
Theorem YdFN {F}(s t:state 64 F)child msg ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yj s child 112=panSem.Word msg ->Yiw s msg ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YnR t \/Yy t=Yy s.
Proof.
intros M Ev Ptr Quiet Run.
destruct(Yd9z s t ret(proj1 M)Run)as(en&z&before&last&Frame&Ce&Path&Tail&End).
destruct(YdFM before last ret Tail)as[Marked|(Done&Fall)].
{ left;exact(YdFK last t End Marked). }
destruct Path as[(v&Body&Same&Result)|(err&handler&Body&Err&State&Ch&Catch)].
- right;unfold Ya in Done;rewrite Result in Done;injection Done as ->.
assert(Data:Yy en=Yy s)by exact(f_equal(@Yy F)Frame).
assert(Ev':FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:Yj en child 112=panSem.Word msg)by(change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:Yiw en msg)by(change(Yiw(Yl en)msg);rewrite Frame;exact Quiet).
destruct(Yd9w en z child msg(Some(panSem.Return(ValWord(n2w 0))))Ce Ev' P Q ltac:(discriminate)Body)
as[(Bad&_)|(mid&out&Prefix&Key&Mid&Dispatch&Post)];[discriminate Bad|].
pose proof(YdFJ mid out(eq_trans(evaluate_code_invariant _ _ _ _ Prefix)Ce)Dispatch)as Pure.
exact(eq_trans End(eq_trans Fall(eq_trans Same(eq_trans Post(eq_trans Pure(eq_trans Mid Data)))))).
- left;apply(YdFK before t(eq_trans End Fall)).
apply(YdFL before);exact(YahG handler before Ch Catch).
Qed.
Definition YdFO {F}(head s:state 64 F)msg:=
YdA6 s msg \/ (Yiw s msg/\ ~YnR head).
Theorem YdFP {F}(head s t:state 64 F)child msg ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=panSem.Word msg ->
YdFO head s msg ->Yy head=Yy t ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros M Ev Ptr[(Q&addr&Addr&Miss)|(Q&Active)]Same Run.
- exact(YdA7 s t child msg addr ret M Ev Ptr Q Addr Miss Run).
- destruct(YdFN s t child msg ret M Ev Ptr Q Run)as[Marked|Pure];[exfalso;exact(Active(YdFK t head Same Marked))|exact Pure].
Qed.
End Qxk.

Module QOr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQH Qk5 Qaf QaN Qbr QbU Qah Qce QfI Qag QN QT QJ Qf5 Qbu Qgs QZ Qap QaZ QY QuA Qbz.
Open Scope N_scope.
Import QjE QeY QNd QGw QhL QMT QnE.
Definition YdFQ:list(varname*shape):=
[(strlit "gas",One);(strlit "reservoir",One);(strlit "value",Yg9);(strlit "caller",One);
(strlit "to",One);(strlit "code_address",One);(strlit "transfer",One);(strlit "is_static",One);
(strlit "in_start",One);(strlit "in_size",One);(strlit "out_start",One);(strlit "out_size",One);
(strlit "code",One);(strlit "code_n",One);(strlit "disable_pre",One);(strlit "new_account_charged",One)].
Example generic_formals_lookup:FLOOKUP Yi(strlit "generic_call")=Some(YdFQ,(Yh guestFn_generic_call,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YdFR {F}(s:state 64 F)es vs n e v:
extra.OPT_MMAP(eval s)es=Some vs ->List.nth_error es n=Some e ->eval s e=Some v ->
List.nth_error vs n=Some v.
Proof.
revert vs n;induction es as[|h es IH];intros vs[|n]Run At V;try discriminate At;
cbn[extra.OPT_MMAP]in Run;destruct(eval s h)as[x|]eqn:H;[|discriminate Run| |discriminate Run];
destruct(extra.OPT_MMAP(eval s)es)as[xs|]eqn:T;try discriminate Run;injection Run as<-.
- injection At as ->;rewrite H in V;exact V.
- exact(IH xs n eq_refl At V).
Qed.

Lemma YdFS {F} op(s:state 64 F)vs p ls rt:
op=244 \/op=250 ->
extra.OPT_MMAP(eval s)(fst(Ykw(Yot op)))=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists tr addr a b c d size,
FLOOKUP ls(strlit "transfer")=Some(ValWord tr) /\ FLOOKUP ls(strlit "code_address")=Some(ValWord addr) /\
FLOOKUP ls(strlit "value")=Some(quad a b c d) /\ FLOOKUP ls(strlit "out_size")=Some(ValWord size) /\
(tr=n2w 0 \/quad a b c d=YI1).
Proof.
intros Op Eval L.
assert(Quiet:List.nth_error vs 6=Some(ValWord(n2w 0)) \/List.nth_error vs 2=Some YI1).
{ destruct Op as[->| ->];[left|right];eapply YdFR;[exact Eval|reflexivity|reflexivity|exact Eval|reflexivity|reflexivity]. }
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFQ in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v5 as[[addr]| |];try discriminate ty5.
destruct v6 as[[tr]| |];try discriminate ty6.
destruct v11 as[[size]| |];try discriminate ty11.
destruct(YIP v2(eq_sym ty2))as(a&b&c&d& ->).
exists tr,addr,a,b,c,d,size;repeat split;try reflexivity.
destruct Quiet as[A|B].
- left;change(Some(ValWord tr)=Some(ValWord(n2w 0)))in A;injection A as H;exact H.
- right;change(Some(quad a b c d)=Some YI1)in B;exact(f_equal(fun opt=>match opt with Some x=>x|None=>YI1 end)B).
Qed.
End QOr.

Module QBp.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi.
Open Scope N_scope.
Import finite_map.
Import QN Qk5 QJ Qa7 Qbi.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QC2 QjP Qaw Qac QcI QU.
Definition after_started:prog 64:=Seq
(If(Cmp Equal(Var Local(strlit "started")) (panLang.Const(n2w 0)))
(panLang.Call(Some(None,None)) (strlit "pc_add") [panLang.Const(n2w 1)])panLang.Skip)
(panLang.Return(panLang.Const(n2w 0))).
Lemma started_skip {F}(s t:state 64 F)ret:
Ya s(strlit "started")(n2w 1) ->
evaluate(after_started,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[after_started evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E.
change(word_cmp Equal(n2w 1)(n2w 0:word 64))with false in E.
cbn[ValWord]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=? _)%N in E;congruence.
Qed.

Import QOr QeY Qacf QGw QoU Qch QjE Qag.
End QBp.

Module QSW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QSo Qcg Qmw QdX Qf5 QjE Qch Qbr QaN QjP QhY QnE QeV QQC QbZ QQ QQZ QQH Qqn Qak QaG.
Theorem YXy {F}(s t:state 64 F)key f args ev rec cost bs pl rows n bo arr tx log builder msg fence first a b:
YrE f=Some cost ->mapped s ->YH ev ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
YxA s t key f args ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Ypg s t ev/\globals t=globals s.
Proof.
intros Price M Fr((Ev&Cur&Empty&St) &G)(vs&p&ls&sh&val&z&Args&Look&Run& ->).
set(en:=set_locals ls(dec_clock s))in*.
change(YgT(set_var key val(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Ypg s z ev/\globals z=globals s).
assert(Out:Yl(set_var key val(set_locals(locals s)z))=Yl z)by reflexivity.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YrE in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YCi en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
pose proof(proj1(YEq en z ev sp val Ev Read Run))as Gl.
split;[apply(Yil z _ ev rec bs pl rows n bo arr tx log builder msg fence first a b Out);split|split;[exact(YdFD en z ev _ M Ev Fr Run Logic.I)|exact Gl]].
+split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh;rewrite Gl;exact Empty|exact(YdAb en z ev _ M Fr Ev St Run Logic.I)]]].
+exact(YdD5 en z ev _ bs pl rows n bo arr tx log builder msg fence first a b M Ev Fr(YoB s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl G)Run Logic.I).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwW en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
split;[apply(Yil z _ ev rec bs pl rows n bo arr tx log builder msg fence first a b Out);split|split;[intros addr H;apply Mem;right;lia|exact Gl]].
+split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
+pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyL s z bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
*intros;rewrite Gl;reflexivity.
*intros addr H;apply Mem;left;pose proof(proj1 Fr);lia.
*intros off[->| ->];apply Header;lia.
Qed.
End QSW.

Module QGT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QSo Qcg Qmw QdX Qf5 QjE Qch Qbr QaN QjP QhY QnE QeV QQC QbZ QQ QQZ QQH Qqn Qak QaG QSW Qaw QeJ.
Theorem YdFT {F} fuel p root(start s t:state 64 F)ev rec ret tail n bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->
YgT s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
YgT u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Ypg s u ev/\globals u=globals s.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fr Live Site Run.
Ltac YWD Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[intros addr _;reflexivity|reflexivity]]]]].
- YWD Scan s t.
- destruct p;try solve[YWD Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(YrE f)as[cost|]eqn:Price;[|YWD Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YxA s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(YXy s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Call M).
destruct(IH rest mid last q consumed Next Mid Fr New At Body)as(u&fin&Reach&Eval&Data&Group&High&Gend).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Group|]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|exact(eq_trans Gend Gl)].
Qed.
End QGT.

Module QEN.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaU Qbq QDT.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qao Qaw.
Fixpoint fallthrough_check(leaf:prog 64->bool)(allow:funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>fallthrough_check leaf allow a&&fallthrough_check leaf allow b
|Dec _ _ _ q=>fallthrough_check leaf allow q
|DecCall _ _ f _ q=>allow f&&fallthrough_check leaf allow q
|Call(Some(None,None))f _=>allow f
|_=>false end.
Section preservation.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Definition YdFU p:=forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Definition YdFV site f args:=forall x b ls rt rv t,reached root start site x ->P x ->
QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->P t.
Variable transfer:forall x y,Yl y=Yl x ->P x ->P y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis leaves:forall q,leaf q=true ->YdFU q.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdFV site f args.
Theorem YdFW p:fallthrough_check leaf allow p=true ->YdFU p.
Proof.
induction p;cbn[fallthrough_check];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _;apply leaves;exact H|]end;try discriminate.
- intros Check x t R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(transfer z);[reflexivity|];apply(IHp Check en z);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;[discriminate|].
apply(IHp2 B z t);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(IHp1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x w V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(negb _)in E;[discriminate|injection E as<-].
eapply(transfer z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Check(conj eq_refl eq_refl)x b ls rt _ z R Px)end;[exists vs;auto|exact B].
- intros Check x t R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(transfer u);[reflexivity|];apply(IHp Check en u At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End preservation.
End QEN.

Module Qpa.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG.
Definition YfR {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=
Y8 s/\child_arena s rec/\Ya3 s ev rec/\Ybg s ev msg/\
YjM s bs pl rows n bo arr tx log builder msg fence first root.
Lemma YnL {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B((h&f&top&Ptr&Ord) &Ar&St&Link&a&b&G).
pose proof(f_equal snd E:globals t=globals s)as Gl;split;[exists h,f,top;split;[unfold YaL in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact(YhZ s t ev rec E St)|split;[exact(Ynu s t ev msg(f_equal fst E)Link)|]]].
exists a,b;exact(YoB s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B G).
Qed.
End Qpa.

Module QadW.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QaF Qhz Qpa QbU QaG QZ QbZ Qcg.
Theorem YdFX {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Fr Order Gl Dom End Mem((hp&fp&top&Ptr&Ord) &Ar& (Ev&Cur&Empty&Stack) & (La&Lb) &a&b&G).
assert(Fields:forall off,List.In off[8;16;168;176;232] ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off H;apply Mem;intros i I E;apply Qa6.Ydn in E;cbn in H,I;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr).
{ intros addr H;apply Mem;intros i I;apply Yp5;try exact Fe;cbn in I;intuition lia. }
assert(Root:forall off,off=168 \/off=176 ->Yj t root off=Yj s root off).
{ intros off I;destruct Order as[->|Above];[apply Fields;cbn;intuition congruence|].
unfold Yj;apply Mem;intros i J;apply YdFA;[pose proof(proj1(proj2 Fr))as Roof;change(w2n root+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|cbn in J;intuition lia]. }
assert(New:Ydb t bs pl rows n bo arr tx log builder msg fence first root a b).
{ apply(YyL s t bs pl rows n bo arr tx log builder msg fence first root a b G);try assumption;intros;now rewrite Gl. }
split;[exists hp,fp,top;split;[unfold YaL in*;now rewrite Gl|exact Ord]|split;[unfold child_arena in*;now rewrite Gl|split]].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&f&upper&B&S&C&More);exists base,sp,cap,f,upper;unfold Yj in*;rewrite !Fields by(cbn;intuition congruence);rewrite Gl;repeat split;tauto||lia.
- split;[|exists a,b;exact New].
destruct G as(_& (h&A&B&_) & (L&R));destruct New as(_& (h' &A' &B' &_) & (L' &R')).
assert(W:forall off,off=168 \/off=176 ->Yaa(memory t)ev off=Yaa(memory s)ev off)by(intros off I;unfold Yaa;rewrite Fields by(cbn;intuition congruence);reflexivity).
unfold Ybg;rewrite !W by auto;split;congruence.
Qed.
End QadW.

Module QEa.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QaF Qhz Qpa QbU QaG QZ QbZ Qcg QadW QXx QOQ Qe2 Qbg QdP Qbq QeF.
Definition YdFY(p:prog 64):=(match p with panLang.Store a e=>Yvn[32;64;72;184]a e|_=>false end) ||arithmetic_read_only(arithmetic_reader 5)p.
Definition YdFZ:=List.map strlit["charge_gas";"extend_memory_cost2";"warm_address";"calculate_delegation_cost";"ext_code_of";"extend_memory"].
Definition YdFa f:=Ydr YdFZ f||arithmetic_reader 12 f.


Import Qao Qbw Qak QJ.
Lemma setup_store_step {F}(s t:state 64 F)a e r ev rec root bs pl rows n bo arr tx log builder msg fence first:
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
Yvn[32;64;72;184]a e=true ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
evaluate(panLang.Store a e,s)=(r,t) ->YaW r ->YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Sep Slot P Run Flow;pose proof Run as E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[addr]| |]|]eqn:A, (eval s e)as[v|]eqn:V;try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _)eqn:S in E;injection E as<- <-;[|contradiction].
destruct(YAb _ _ _ s ev addr v Slot(proj1(proj1(proj2(proj2 P))))A V)as(i&scalar&J& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YdFX s _ ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(proj2(Ybj _ _ _ _ Run))D B);[|exact P].
intros x H;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));exact(H i J).
Qed.
End QEa.

Module QWE.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 Qa1 QhY Q2O QfB QaMu QmG.
Lemma YdFb {F} (s t:state 64 F)f args tail ret:
evaluate(Seq(Call(Some(None,None))f args)tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros E;destruct(Ydq(Call(Some(None,None))f args)tail s t ret
(Ymh(Call(Some(None,None))f args)eq_refl)E)as(u&R&T).
exists u;split;[exact(YhE _ _ _ _ R)|exact T].
Qed.

Theorem YdFc {F}(s t:state 64 F)child ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(Yh guestFn_to_address_masked,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(child+n2w 240)%w.
Proof.
intros Ev Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Base&Body& ->).
change(eval s(Yfn(strlit "ev")240)=Some v)in Base;rewrite(Ydx s _ child 240 Ev)in Base;injection Base as<-.
destruct(YdFb _ _ _ _ _ _ Body)as(u&U&R1).
destruct(YdFb _ _ _ _ _ _ R1)as(v&V&R2).
destruct(YdFb _ _ _ _ _ _ R2)as(w&W&End).
assert(A:Ya w(strlit "a")(child+n2w 240)%w).
{ unfold Ya;rewrite W,V,U;apply YaS. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite A in End;
destruct(_<=?_)in End;[injection End as<- _;reflexivity|discriminate End].
Qed.
End QWE.

Module QAh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QSo Qcg Qmw QdX Qf5 QjE Qch Qbr QaN QjP QhY QnE QeV QQC QQ QQZ QQH Qqn Qak QaG QSW Qaw QeJ QbZ QWE Qbf.
Section OperandTracking.
Variable operand_name:mlstring.
Definition YdFd(bound:bool)k f:=
if decide(k=operand_name)then bool_decide(f=strlit "to_address_masked")else bound.
Fixpoint scanned_to fuel(p:prog 64) (bound:bool):bool:=
match fuel,p with
|S k,DecCall name _ f _ rest=>
match YrE f with Some _=>scanned_to k rest(YdFd bound name f)|None=>bound end
|_,_=>bound end.
Lemma YdFe {F}(s mid:state 64 F)ev bound k f args:
mapped s ->YF s ev ->YxA s mid k f args ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->
YdFd bound k f=true ->Ya mid operand_name(ev+n2w 240)%w.
Proof.
intros M Ev(vs&p&ls&rt&val&z&_&L&Call& ->)Prev.
unfold YdFd;destruct(decide _)as[->|Other].
- unfold bool_decide;destruct(decide _)as[->|D];[intros _|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
pose proof(YdFc(set_locals ls(dec_clock s))z ev val Ev Call)as ->;apply YaS.
- intro B;apply Yat;[exact Other|exact(Prev B)].
Qed.
Theorem YdFf {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->
YgT s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
YgT u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Ypg s u ev/\globals u=globals s/\(scanned_to fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Live Site Prev Run.
Ltac YWD Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]].
- YWD Scan s t.
- destruct p;try solve[YWD Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YrE f)as[cost|]eqn:Price;[|YWD Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YxA s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(YXy s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Call M).
pose proof(YdFe s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
destruct(IH rest mid last q consumed _ Next Mid Fr New At NextTo Body)as(u&fin&Reach&Eval&Data&Group&High&Gend&To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Group|]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End OperandTracking.
Definition YgJ(op:N):=if((op=?242)||(op=?244))%bool then strlit "code_address0" else strlit "to".
Example call_operands_track_to:forall op,op=241 \/op=242 \/op=244 \/op=250 ->scanned_to(YgJ op)8(Yh(Yaz op))false=true.
Proof. intros op[->|[->|[->| ->]]];vm_compute;reflexivity. Qed.
End QAh.

Module QadX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQH Qk5 Qaf QaN Qbr QbU Qah Qce QfI Qag QN QT QJ Qf5 Qbu Qgs QZ Qap QaZ QY QuA Qbz.
Open Scope N_scope.
Import Qam QC2 Qat QaE QU Qkl QaMg QwW Qy3 Qba QjD QeJ Q0D QAN Qax Qbl Qao QbX Qa0 ProtectedGlobal Qa3 Qbu Qnu QkY Qii Qaw Qch.
Import asm.
Import panLang.
Import QUx Qao Qak Q0D QaMh Qbg QZ.
Theorem YdFg {F}(s:state 64 F)ev addr:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->addr<>(ev+n2w 32)%w ->YeW Y65 s addr.
Proof.
intros C Ev Away;destruct expansion_cost_shape as(Body&Scalar&Globals).
apply(YbRF YcNR(fun _ _=>false)YcNQ _ _ _ Body).
- intros p u f args b ls rt At _ Pure En;pose proof(YP _ _ C _ _ At)as Cu.
pose proof(Yeq Y0x YcNQ cost_readers_closed u f args b ls rt Cu En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaT Y0x YcNQ cost_readers_closed _(set_locals ls(dec_clock u))_ st Cu Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V;apply YcNS in Ok;subst a.
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _ C Globals At))as G.
rewrite(Ydx u _ ev 32(eq_trans G Ev))in D;injection D as<-.
destruct(YKg Y0x YcNQ cost_readers_closed Y65 FEMPTY Scalar s u _ e C
ltac:(intros k sh Bad;discriminate Bad)At eq_refl v V)as(w& ->).
split;[exact Away|exact Logic.I].
- intros a e st dst At Bad;discriminate Bad.
Qed.

Lemma YdFh {F}(s t:state 64 F)p r:
(p=Y65 \/p=Yh guestFn_charge_gas) ->code s=Yi ->evaluate(p,s)=(r,t) ->globals t=globals s.
Proof.
intros Kind C Run;apply fmap_eq_flookup;intro k.
assert(Env:@global_env k F(arithmetic_reader 12)).
{ intros f H vs body ls rt L x y q Code Exec;pose proof(YbQ 12 f H vs body ls rt L x y q Code Exec)as E;now rewrite(f_equal snd E:globals y=globals x). }
assert(Static:call_global_check k(arithmetic_reader 12)p=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YbG k _ Env p Static s t r C Run).
Qed.
End QadX.

Module QadY.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak.
Theorem YdFi {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
YcE(Yob op)s(fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y65 \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y65,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YdFX u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(YdFh en t body r B(proj1 Mu)Run)Dom End);[|exact Live].
intros addr Away;assert(Safe:YeW body en addr).
{ destruct B as[->| ->].
- apply(YdFg en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 Mu)Ev(YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YgR body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
Qed.
End QadY.

Module QS6.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Definition delete_family:=Ydr(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QUT QDq QRZ QcN QoX Qcp.
Theorem YdFj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
Yd6 s tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T Empty V Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yx r))by(congruence).
assert(ER:Yd6 s(Yx r))by(congruence).
destruct(Yd65 s t hp r value ret Ready ER M Arg V Run)as(Glob& (B&Wi&Wide&Contents) &Linked).
pose proof(Yd6v s t hp r value ret Ready ER M Arg V Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Yd6w s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept&W).
assert(High:forall a,w2n Yz<=w2n a ->memory t a=memory s a).
{ intros a Big;apply(Writes a 8 a);[|unfold YB;lia].
apply(proj1(Yfg(fun b len=>b=a/\len=8)r));[|exact(conj eq_refl eq_refl)].
intros b len c width[-> ->]Seg;right.
destruct Ready as(Base&Width&Step&Rep);destruct(YcA s hp _ _ _ _ Rep Base Step c width Seg)as(_&_&End);lia. }
split;[|exact(conj W High)];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Glob;exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite Glob;exact Bs|split;[rewrite Glob;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*exact(conj Kept(conj Unique Bounds)).
Qed.
End QS6.

Module QadZ.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF.
Theorem YdFk {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:
YH ev ->YH root ->mapped s ->
let tab:=Yaa(memory s)ev 168 in
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yd6 s tab ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top&Ptr&Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Zero Tab Val Run.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply Ybp).
pose proof(YdFj s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)tab value ret Tables(or_introl eq_refl)Field M Tab Zero Val Run)as(New&Regions&High).
rewrite<-Addr in Zero,Tab;destruct(Yd65 s t hp a value ret(proj1 Ra)Zero M Tab Val Run)as(Gl&RaT).
pose proof(Yd6v s t hp a value ret(proj1 Ra)Zero M Tab Val Run)as SeparatedRanges.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(Yep s t hp b Rb D Byte(fun base len addr Seg=>SeparatedRanges base len addr(proj1(Yfg _ _)Apart base len Seg)))as RbT.
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&End&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
split;[exists hp0,fp,top;split;[unfold YaL in*;now rewrite Gl|exact Ord]|split;[unfold child_arena in*;now rewrite Gl|split]].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&f&upper&S1&S2&S3&Rest);exists base,sp,cap,f,upper;unfold Yj in*;rewrite !(Word ev EvFr)by lia;rewrite Gl;auto 8.
- split;[unfold Ybg,Yaa in*;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;split;[exact New|split].
+exists hp;unfold YeT,Yaa;rewrite !(Word root Fr)by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj Apart(conj Ca Cb)))))))).
+unfold Ybg,Yaa in*;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End QadZ.

Module Qada.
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
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj.
Definition YdFl {F}(s:state 64 F)(tab:word 64):=
Yj s tab 72<>Word(n2w 0) \/Yj s tab 64<>Yj s tab 80.
Theorem YdFm {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaP s hp r ->YdFl s tab ->YzG tab(array_order a)(YcZ a)key size ->
w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r.
Proof.
intros a tab size(Ready&Shape)Space Sep Fit M T K V Run.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)];[exact(proj2(Yd65 s t hp r value ret Ready Empty M T V Run))|].
set(cap:=YcZ a).
assert(Spare:~(slots=[] /\w2n frontier=cap)).
{ intros(-> &Full);pose proof(proj1(proj2 Row))as Head.
pose proof(proj2(Head 72(n2w 0) (or_introl eq_refl)))as Free.
pose proof(proj2(Head 64 frontier(or_intror(or_introl eq_refl))))as Next.
pose proof(proj2(Head 80(n2w cap) (or_intror(or_intror(or_introl eq_refl)))))as Cap.
destruct Space as[No|No];apply No;[exact Free|unfold tab;rewrite Next,Cap,<-Full;now rewrite n2w_w2n]. }
pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6b frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Ytz in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcZ in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd6i s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep Fit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qada.

Module Qnw.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw Qae QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qib Qdo QaS.
Definition YwR:=List.map strlit["bs";"ts";"frame_mem_ptr";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Example setter_layout_check:forallb(fun k=>call_global_check k(preserves_key k 8)(Yh guestFn_htab_set))YwR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YoS {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k YwR ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz.
Proof.
intros M Hp Al Cap Run;split.
- intros k In;exact(YbG k _(Ybx k 8)_((proj1(forallb_forall _ _))setter_layout_check k In)s t _(proj1 M)Run).
- destruct(YGk(w2n hp)s t _ M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Cap)))Run Logic.I)as(stop&H&Bounds).
destruct(YYn s t _ M(ex_intro _ hp(conj Hp Al))Run Logic.I)as(h&A&B).
rewrite H in A;injection A as<-;exists stop;auto.
Qed.
End Qnw.

Module Qadb.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qkk QaI QlS Qfi QaO Qbj.
Theorem YdFn {F}(s t:state 64 F)hp stop owns prefix r suffix:
let members:=prefix++r::suffix in
YcY s hp owns members ->List.NoDup(map Yx members) ->
w2n hp<=w2n stop ->(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,88<=w2n b/\24<=n/\w2n b+n<=w2n hp ->YnB b n(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r) ->YB b n a ->memory t a=memory s a) ->
YYd t stop(Yx r)(Yau r)(table_stride r)(table_arrays_at r) ->
YcY t stop owns members/\
forall b n a,owns b n ->YB b n a ->memory t a=memory s a.
Proof.
intros members(Items&Pairs)Unique Le Bounds Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yx r<>Yx q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx prefix)(map Yx suffix)(Yx r)Unique);rewrite<-map_app,Eq;apply in_map;exact InRest. }
apply(Yly s t hp stop _ _ _(table_lanes q)_ Rep Le Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(YcA s hp _ _ _ _ Rep Base Wide b n Seg)|exact(proj1(Yfg _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(Bounds b n O)|exact(proj1(Yfg _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Qadb.

Module QzW.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw Qae QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbd QcF Qbt QaI Qadb Qb9 QUT Qfi QaW Qbb Qa5.
Theorem YdFo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp stop:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
Ybe s hp r ->Ybe t stop r ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->
YnB base bytes(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r) ->YB base bytes addr ->memory t addr=memory s addr) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Ya7;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdFn s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes(proj2(proj2(proj2 New))))as(Kept&W).
split;[|exact W];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End QzW.

Module Qadc.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qkk QaI QlS Qfi QaO Qbj QZe QpK.
Theorem YdFp {F}(s t:state 64 F)hp stop owns prefix r suffix ns ord:
let members:=prefix++r::suffix in let moved:=relocated_row r hp ns ord in
YcY s hp owns members ->List.NoDup(map Yx members) ->
w2n hp<=w2n stop ->(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,88<=w2n b/\24<=n/\w2n b+n<=w2n hp ->YnB b n(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r) ->YB b n a ->memory t a=memory s a) ->
Ybe t stop moved ->
YcY t stop owns(prefix++moved::suffix) /\
forall b n a,owns b n ->YB b n a ->memory t a=memory s a.
Proof.
intros members moved(Items&Pairs)Unique Le Bounds Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
assert(Old:forall q,List.In q(prefix++suffix) ->List.In q members/\Yx r<>Yx q).
{ intros q Q;split.
- unfold members;apply in_app_or in Q as[L|S];apply in_or_app;auto;right;right;exact S.
- intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx prefix)(map Yx suffix)(Yx r)Unique);rewrite<-map_app,Eq;apply in_map;exact Q. }
assert(Class:forall q,List.In q(prefix++moved::suffix) ->q=moved \/List.In q(prefix++suffix)).
{ intros q Q;apply in_app_or in Q as[L|[E|S]];[right;apply in_or_app;auto|auto|right;apply in_or_app;auto]. }
assert(Transport:forall(P:word 64->N->Prop),Yav P r ->
(forall b n,P b n ->w2n b+n<=w2n hp) ->Yav P moved).
{ intros P Apart Upper b n c k B Seg;apply(Yd7C t r hp ns ord stop b n New(Upper b n B));[apply(Apart b n _ _ B);left;auto|exact(conj eq_refl eq_refl)|exact Seg]. }
assert(Peer:forall q,List.In q(prefix++suffix) ->Yav(YZ q)moved).
{ intros q Q;destruct(Old q Q)as[I D];apply Transport;[exact(Pairs r q R I D)|].
destruct(Items q I)as((Base&Width&Wide&Rep) &_);intros b n S;exact(proj2(proj2(YcA s hp _ _ _ _ Rep Base Wide b n S))). }
split.
- split.
+intros q Q;destruct(Class q Q)as[->|Rest].
*split;[exact New|apply Transport;[exact(proj2(Items r R))|intros b n O;exact(proj2(proj2(Bounds b n O)))] ].
*destruct(Old q Rest)as[I D];destruct(Items q I)as((Base&Width&Wide&Rep) &Apart).
split;[|exact Apart];split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly s t hp stop _ _ _(table_lanes q)_ Rep Le Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(YcA s hp _ _ _ _ Rep Base Wide b n Seg)|exact(proj1(Yfg _ _)(Pairs r q R I D)b n Seg)|exact Cell].
+intros a b A B D;destruct(Class a A)as[->|I],(Class b B)as[->|J];[congruence|apply Peer;assumption|apply YDt,Peer;assumption|exact(Pairs a b(proj1(Old a I))(proj1(Old b J))D)].
- intros b n a O Cell;apply(Writes b n a);[exact(Bounds b n O)|exact(proj1(Yfg _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Qadc.

Module QHk.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw Qae QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbd QcF Qbt QaI Qadb Qb9 QUT Qfi QaW Qbb Qa5 QpK Qadc.
Definition YdFq r hp ns ord q:=
if classical_dec(Yx q=Yx r)then relocated_row q hp ns ord else q.
Lemma YdFr r hp ns ord q:
Yx(YdFq r hp ns ord q)=Yx q.
Proof. unfold YdFq;destruct(classical_dec _);reflexivity. Qed.
Lemma YdFs {F}(s:state 64 F)b rows members r hp ns ord:
List.Forall2(YaR s b)rows members ->
List.Forall2(YaR s b)rows(map(YdFq r hp ns ord)members).
Proof. intro H;induction H;cbn[map];constructor;auto.
unfold YdFq;destruct(classical_dec _);exact H.
Qed.
Theorem YdFt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
Ybe s hp r ->Ybe t stop(relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->
YnB base bytes(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r) ->YB base bytes addr ->memory t addr=memory s addr) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Ya7;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdFp s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept&W).
split;[|exact W].
set(move:=YdFq r hp ns ord).
assert(Fixed:forall l,~List.In(Yx r)(map Yx l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,YdFq;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(Yx r)(map Yx pre++map Yx post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite(Fixed pre),(Fixed post)by(intro I;apply No;apply in_or_app;auto).
unfold move,YdFq;destruct(classical_dec _)as[_|D];congruence. }
rewrite<-Changed,!map_app in Kept;rewrite<-ListEq in Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply YdFs;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply YdFs;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply YdFs;exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[rewrite<-!map_app,map_map;change(List.NoDup(map(fun q=>Yx(move q))((old++fresh)++warm)));replace(map(fun q=>Yx(move q))((old++fresh)++warm))with(map Yx((old++fresh)++warm))by(apply map_ext;intro q;symmetry;apply YdFr);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End QHk.

Module Qadd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv.
Import Parameters SourceSemantics.
Import QB7 QaBe QaBf QyD Qad Qjx QQ QZ QaBi QaBj Qlw Qec QaH QiG QdM Ql6 QaBJ Qm4 Qdj QaE7 QaE8 Q5N QZc QY7 QaE9 QaEA QaEB QaDt QaCM QmX Qlj Qlp QaBC Q4J.

Import QaDs QaMy Qb2 QaO.
Definition YdFu tab heap key size:=
Ybkw tab heap key size \/ (w2n Yz<=w2n key/\w2n key+size<=dimword 64).
Lemma YdFv {F}(s t:state 64 F)tab heap cap stride next ret key size d:
code s=Yi ->Ya s(strlit "t")tab ->Ydf s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->cap<dimword 64 ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
YdFu tab heap key size ->w2n d/8<size ->YcT t key d=YcT s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run[Foot|(High&Bound)]J.
- exact(Ybky s t tab heap cap stride next ret key size d C T Head Hp Room Limit Small Fit Large Run Foot J).
- unfold YcT;f_equal;apply(YbY3 _ _ _ _ _ Run).
assert(Above:w2n Yz<=w2n(byte_align(byte_offset key(w2n d/8)))).
{ rewrite(Yns key size _)by assumption;change(2952790016<=w2n key)in High;change(2952790016<=(w2n key+w2n d/8)/8*8);lia. }
apply(YcPH s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run _(or_intror Above)).
intros off O E;apply(f_equal w2n)in E;unfold YF1 in O;rewrite Yq in E by(pose proof(w2n_lt heap);lia);lia.
Qed.
Theorem YdFw {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdE s tab keys old order count size stride cap ->
YIR s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yk7 s old)root d p n ->
Ya s(strlit "t")tab ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
Yjs cap stride ->YjC cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->
sourceBase<=w2n keys ->YdFu tab heap key size ->live n ->w2n d<w2n bits ->
YSs s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists ns ord,YdE t tab heap ns ord count size stride(2*cap) /\
YIR t tab ns ord root(n2w size)pos nl(2*cap)live tag/\
insertion_parent live tag(Yk7 t ns)root d p n/\
YSs t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(Ybkr s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_&ns&ord&Lay2&Stage2&Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R&KeyLow&KeyEnd&_&Width&_&_&Ks&Ns&_&Os).
pose proof R as(HLow&NR&OR);pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Stage2 as(_& (Tree2&_) &_).
destruct(Ybkp s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved&ord2&Ptr&_&_&_&_&_&_&Copy&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_& (_&Ptr2) &_);rewrite Ptr2 in Ptr;injection Ptr as<-.
assert(Keys:=Ybkv s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Ybks s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold Ykd;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(YdFv s t tab heap cap stride idx ret key size d(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End Qadd.

Module Qade.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import QZ Q5j Qjc Qay Q4S Qgv QcZ QwI Qnv QeX QbS Qmk Qad QgT Qae Qn8 Qa6 Qa0 QdI QiZ Qbc Qlw QyD QaBI QAH QaBb QaBc QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Parameters SourceSemantics.
Import QB7 QaBe QaBf Qjx QaBi QaBj Qec QaH QiG QdM Ql6 QaBJ Qm4 Qdj QaE7 QaE8 Q5N QZc QY7 QNA QaCQ QaE9 Q23 QaEF QaEG QaCM Qlj.

Open Scope N_scope.
Local Opaque Yi evaluate.

Import QuW QKe QaEE Q6N QLe Q1F QJn QaEH QaCb QmX Qb2 QfL QaEP QaEC QBI Qadd.
Definition YdFx tab heap key size:=
(Ybkw tab heap key size/\w2n key+size<=w2n heap) \/
(w2n Yz<=w2n key/\w2n key+size<=dimword 64).
Lemma YdFy tab heap key size:
YdFx tab heap key size ->YdFu tab heap key size/\w2n key+size<=dimword 64.
Proof. intros[[Q End]|[High Fit]];unfold YdFu;pose proof(w2n_lt heap);tauto||intuition lia. Qed.
Lemma YdFz tab heap nodes ord cap stride key size:
YdFx tab heap key size ->YlW tab nodes ord cap ->
w2n heap+(cap+1)*stride<=w2n nodes ->YPa tab heap nodes ord cap stride key size.
Proof.
intros[[Q End]|[High Fit]](Header&NEnd&OEnd)Keys.
- split;[left;exact End|intros a J];destruct(Q a J)as(B&H).
split;[exact H|split;[left;exact B|split;left;lia]].
- split;[right;lia|]. intros a(j&J& ->).
unfold YvA;rewrite(Yns key size _)by assumption.
change(2952790016<=w2n key)in High;change(w2n ord+(cap+1)*8<=2952790016)in OEnd;repeat split;right;lia.
Qed.
Theorem YdG0 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdE s tab keys old order count size stride cap ->
YIR s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yk7 s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
Yjs cap stride ->YjC cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->YdFx tab heap key size ->live n ->
w2n d<w2n(n2w size*n2w 8:word 64)%w ->YSs s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\exists nodes ord,YbbU t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\w2n heap+(2*cap+1)*stride<=w2n nodes/\YSs t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y22,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdFw entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB(proj1(YdFy _ _ _ _ Foot))Sub Small Facts Call)as(nodes&ord&Layout2&Stage2&Parent&Moved).
destruct(Yac2 entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0&G1&G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YXG pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_&_&Room&_&Width&_).
destruct(Ybl2 pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(YdFz _ _ _ _ _ _ _ _ Foot(proj1 Layout2)Room) (proj2(YdFy _ _ _ _ Foot)) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done&Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.

Theorem YdG1 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdE s tab keys old order count size stride cap ->
YIR s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yk7 s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
Yjs cap stride ->YjC cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->YdFx tab heap key size ->
Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->
YSs s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,YuM t tab nodes ord(YpI p idx root)size count(2*cap)(Yj5 live idx nl)(Ylb tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Key Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdG0 entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call)as(-> &ns&ord&Ready&AllKeys& (Located&Leaf&Part&Prefix&Opp) &Query&NewBit&Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Ready as((Range&BoundI&CPos&Low&KeyRoom&Size&_) &_).
exists ns,ord;change(YuM fin tab ns ord(YpI p idx root)size count(2*cap)(Yj5 live idx nl)(Ylb tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(Ybl3 pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_&_&_&_&Width&_);exact Width.
- exact(YdFz _ _ _ _ _ _ _ _ Foot Range AllKeys).
- exact(proj2(YdFy _ _ _ _ Foot)).
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact Key].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qade.

Module Qadf.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay QaD Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs QdM Qlw QiG Qm4 QuW Qw4 Qej Qec QaH QoT QyD Qeg.

Import Q0E QxG Qjx Q2V QIX Q2F QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaEI.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaEJ QaEK QfK QBa.

Open Scope N_scope.
Local Opaque evaluate Yi.



Import QaBo Q5C Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaBs QaCh QaEN QlV QaEO.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaC8 QaCF QIH QLY QaCK QaCL QQM Qoe Quy Q4J QaCf.


Import Qmj Qdz Qb2 QfL QaEC QaEQ Qade.
Definition YdG2 tab heap keys nodes ord cap stride key size:=
YdFx tab heap key size/\YPa tab keys nodes ord cap stride key size.
Theorem YdG3 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
YCz s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdG2 tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
exists ns ord,YuM t tab ns ord(YpI p ni root)size count(2*cap)(Yj5 live ni next)(Ylb tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWd entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZE entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YIR pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZF entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybl4 entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(proj2 Sep) (proj2(YdFy _ _ _ _(proj1 Sep)))M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
assert(Fits:Yjs cap stride/\YjC cap stride).
{ unfold Yjs,YjC;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yz)with 2952790016 in OR2;nia. }
exact(YdG1 pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret
(YQ _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB(proj1 Sep)
ltac:(apply Yat;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
Qed.
End Qadf.

Module Qadg.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaEI QdM Qlw QaEJ QaEK QfK QBa QaEO QaaB Qaa2 QWa Qjc Ql2 QaaC QaaG QaZr QaCK Qdz Qadf.
Theorem YdG4 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdG2 tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
exists ns ord,Y28 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal)as Index.
destruct(YdG3 s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(YblR s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Fits:Yjs cap stride/\YjC cap stride).
{ unfold Yjs,YjC;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yz)with 2952790016 in OR2;nia. }
destruct(Yd2Z s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_&NR&_);lia)Hp Lim An Ao End(proj1 Fits)(proj2 Fits)Pos LZ NZ Free Sub Par Strict M T Bit V N P Run)as(ns1&od1&J).
pose proof(proj1 J)as(_&_&_&_& [_ NP] & [_ OP] &_).
rewrite NPtr in NP;injection NP as<-;rewrite OPtr in OP;injection OP as<-.
exists nodes2,order2;split;[exact Layout|exists(YpI p ni root),(Yj5 live ni next),(Ylb tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O QBa QaCh QaEN QlV QaEO QfK QaaC QWa.

Theorem YdG5 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdG2 tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists ns ord,Y28 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YNW t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index)as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,Y28 fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(YdG4 u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yo(Yl u)heap)|change(YdE(Yl u)tab keys nodes order pos size stride cap)|change(Yx0(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydf(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yk7(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YCb(Yl u)nodes bits live tag stored i leaf d side)|change(YcT(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YNW fin tab(2*cap)).
{ apply(YblQ u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yo(Yl u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yl u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YNW(Yl t)tab(2*cap));rewrite<-Final;exact Frame];change(Y28(Yl t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O.

Import QlV QaC8 QaCF QaCh QBa QfK Qaa2 QaaC QaaF QaZr QWa.

Theorem YdG6 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdG2 tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->Yd2i t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybc9 pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];split.
2:{ change(Yx0(Yl t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
apply(Yd20 pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;
unfold pre,Ya;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(YbbN fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybb0 pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbE _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(YdG5 pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YNW(Yl t)tab(2*cap));rewrite Frame;exact Storage];change(Y28(Yl t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem YdG7 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:
Y28 s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdG2 tab heap keys nodes order cap stride key size ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yd2i t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& [Routed Link] &Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yd2i last tab heap keys nodes order size stride cap pos next).
apply(YdG6 st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Yx0(Yl st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qadg.

Module Qadh.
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
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QXI QaaC QaaG QaaH QlV Ql2.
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
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj Qte Q2O Qadf Qadg Qade Qadd.
Theorem YdG8 {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let cap:=YcZ a in let size:=Yau r in
Ybe s hp r ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YdG2 tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd66 s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold Ytz in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcZ,a;lia).
destruct(YdG7 s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd67 t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split;[exact(conj Base(conj Width(conj Wide(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':Ytz cnt next[])by(unfold Ytz;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=YcZ(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd67 t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yj t tab 32=Word hp)in Ks;change(Yj t tab 40=Word ns)in Ns;change(Yj t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd5s t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
Theorem YdG9 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
w2n Yz<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
assert(Q:YdG2 tab hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(Qas.table_stride r)key size).
{ split;[right;auto|apply(YdFz tab(array_keys a) (array_nodes a) (array_order a) (YcZ a) (Qas.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:YzG tab(array_order a)(YcZ a)key size)by(left;unfold YbYx;exact(N.le_trans _ _ _ End0(N.le_trans _ _ _ Lim High))).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd65 s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcZ a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- exact(YdG8 s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6b frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Ytz in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcZ in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd6i s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qadh.

Module QuD.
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
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj Qte Q2O Qadh Qacx.
Definition YJF tab ord cap key hp size:=
YdCm tab ord cap key hp size \/ (w2n Yz<=w2n key/\w2n key+size<=dimword 64).
Lemma YdGA {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:
YdE s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->
w2n hp<=w2n Yz ->YJF tab ord cap key hp size ->
YzG tab ord cap key size/\w2n key+size<=dimword 64.
Proof.
intros Lay End Al Limit[Rel|(High&Fit)].
- destruct(YdCn s tab hp ks ns ord pos cap key size stride Lay End Al Rel)as(Sep&_&Room&_);split;[exact Sep|pose proof(w2n_lt hp);lia].
- split;[left;unfold YbYx;lia|exact Fit].
Qed.
Theorem YdGB {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YJF tab(array_order a)(YcZ a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab size R H Al Lim[Rel|(High&Fit)]M T K V Run.
- exact(YdCo s t hp r key value ret R H Al Lim Rel M T K V Run).
- exact(YdG9 s t hp r key value ret R H Al Lim High Fit M T K V Run).
Qed.
End QuD.

Module QSK.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw Qae QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbd QcF Qbt QaI Qadb Qb9 QUT Qfi QaW Qbb Qa5 QpK Qadc QjI QHk QzW Qacx Qte Qacy Qnw QfB QfL QuD.
Theorem YdGC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Yam t bs pl rows n bo arr tx log builder msg fence first/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_&_&_&_&_&_&_&End&pos&idx&live&slots&Layout&_).
destruct(YdGA s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep&Fit).
pose proof(YdCp s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(YoS s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(YdGB s t hp r key(Word value)ret R H Al Limit Rel M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- pose proof(Yqr t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(YdFo s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(YdFt s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.
Theorem YdGD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YdCm(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Yam t bs pl rows n bo arr tx log builder msg fence first/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
exact(YdGC s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit(or_introl Rel)M T K V Run).
Qed.
End QSK.

Module Qadi.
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
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Qabe Qabf QpK QeP QUT QB1 Qabh QZe Qbz QjI QhE Qacw Qte Qacx Qacy Qbj QuD.
Theorem YdGE {F}(s t:state 64 F)hp r peer child key value ret:
YaP s hp r ->YaP s hp peer ->Yav(YZ peer)r ->
YH child ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall off,off+8<=280 ->Yaa(memory t)child off=Yaa(memory s)child off) /\
exists stop target,w2n hp<=w2n stop/\Yx target=Yx r/\Yau target=Yau r/\
YaP t stop target/\YaP t stop peer/\Yav(YZ peer)target/\
Yav(fun b n=>b=child/\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base&Width0&Wide&Min&Ak&An&Ao&End0&pos0&z&ls&slots0&Lay0&_) &_).
destruct(YdGA s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Limit Relative)as(Sep0&KeyFit).
pose proof(YdCp s t hp r key value ret R Ptr Limit Sep0 KeyFit M T K V Run)as W.
pose proof P as((PB&PW&PS&PC) &_).
assert(Pt:YaP t hp peer).
{ apply(Yep s t hp peer P(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(YcA s hp _ _ _ _ PC PB PS b len Seg)as(Low&Len&Top).
exact(W b len c(or_intror(conj Low(conj Len Top)))(proj1(Yfg _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low&Hi&_);change(w2n Yz<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold Yaa;f_equal;apply(W child 280 _).
+left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply(proj1(Yfg _ _)(Y7G s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+unfold YB;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YdGB s t hp r key(Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns&ord&stop&H&Align&New)].
+pose proof(Y7G t Yz r child(proj1(YdCl t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_&_&_&Min2&Ak2&An2&Ao2&End&pos&next&live&slots&Layout&_).
pose proof Layout as((_&NR&_) &_&KN&_).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(Y7G t Yz q child(proj1(YdCl t stop q New))(proj1 Fr))as Child.
pose proof(Yd7A s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(Yqr t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End Qadi.

Module Qadj.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi.
Definition YwZ {F}(s:state 64 F)tab key:=
exists hp,Yo s hp/\YJF tab(Yaa(memory s)tab 48) (w2n(Yaa(memory s)tab 80))key hp 20.
Theorem YdGF {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
YH ev ->YH root ->mapped s ->
let tab:=Yaa(memory s)ev 168 in
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YwZ s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yx a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybp).
rewrite<-Addr in Tab,Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdGA s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdCp s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(YdGC s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp key value ret Tables(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(stop&tgt&Hp&Span&_&_&_&New&Regions).
destruct(YoS s t hp ret M H Al Limit Run)as(Keys&stop2&H2&Sal&_).
unfold Yo in H2,Hp;rewrite Hp in H2;injection H2 as<-.
destruct(YdGE s t hp a b root key value ret Ra Rb Apart Fr H Al Limit Rel M Tab K V Run)as(_&roof&target&_&Ta&Tw&RaT&RbT&SepT&ChildT).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YB;lia].
apply(proj1(Yfg(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcA s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
assert(Updated:YbI stop fp top).
{ destruct Ord as(Bs&Lm&Floor&ArenaOrder&Ceiling&Al0&AlF&AlT);unfold Yo in H;rewrite Hp0 in H;injection H as<-;unfold YbI;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n Yz)with scratchStart;repeat split;assumption||lia. }
split;[exists stop,fp,top;split;[unfold YaL;split;[exact Hp|rewrite !Keys by(cbn;intuition congruence);auto]|exact Updated]|split;[destruct Ar as(f&u&Fptr&U&Ge);exists f,u;rewrite !Keys by(cbn;intuition congruence);auto|split]].
- split;[unfold YF;rewrite Keys by(cbn;intuition congruence);exact Ev|split;[rewrite Keys by(cbn;intuition congruence);exact Cur|split;[destruct Empty as(w&W);exists w;rewrite Keys by(cbn;intuition congruence);exact W|]]].
destruct Stack as(base&sp&cap&f&upper&S1&S2&S3&Rest);exists base,sp,cap,f,upper;unfold Yj in*;rewrite !(Word ev EvFr)by lia;rewrite !Keys by(cbn;intuition congruence);auto 8.
- split;[unfold Ybg,Yaa in*;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists target,b;split;[exact New|split].
+exists roof;unfold YeT,Yaa;rewrite Ta,Tw;rewrite !(Word root Fr)by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj SepT(conj ChildT Cb)))))))).
+unfold Ybg,Yaa in*;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qadj.

Module Qadk.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM.
Definition YdGG {F}(s:state 64 F)tab key:=
scratchStart<=w2n key \/YzG tab(Yaa(memory s)tab 48) (w2n(Yaa(memory s)tab 80))key 20.
Theorem YdGH {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
YH ev ->YH root ->mapped s ->
let tab:=Yaa(memory s)ev 168 in
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YdFl s tab ->YdGG s tab key ->w2n key+20<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Space HighKey Fit Tab K V Run.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yx a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybp).
rewrite<-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
assert(Sep:YzG(Yx a)(array_order(table_arrays_at a))(YcZ(table_arrays_at a))key(Yau a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite<-Addr in Rel. destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold YbYx;change(w2n(array_order(table_arrays_at a))+(YcZ(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite<-Wa in Fit;pose proof(YdFm s t hp a key(Word value)ret Ra Space Sep Fit M Tab K V Run)as RaT.
destruct(YoS s t hp ret M H Al Limit Run)as(Keys&stop&Hp&Sal&Span).
pose proof(Yqr t hp stop a(proj1 Span)RaT)as NewA.
pose proof(YdCp s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(YdFo s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp stop Tables(or_introl eq_refl)Field H Hp Sal Span Ready(proj1 NewA)D Byte(Keys(strlit "bs")ltac:(cbn;auto)) (Keys(strlit "ts")ltac:(cbn;auto)) (fun base len addr Bounds=>Keep base len addr(or_intror Bounds)))as(New&Regions).
assert(High:forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YB;lia].
apply(proj1(Yfg(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcA s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(RbT:YaP t hp b).
{ apply(Yep s t hp b Rb D Byte);intros base len addr Seg.
destruct(proj1 Rb)as(Bb&_&Wd&Cb0);apply(Keep base len addr(or_intror(YcA s hp _ _ _ _ Cb0 Bb Wd base len Seg))(proj1(Yfg _ _)Apart base len Seg)). }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
assert(Updated:YbI stop fp top).
{ destruct Ord as(Bs&Lm&Floor&Order&Ceiling&Al0&AlF&AlT);unfold Yo in H;rewrite Hp0 in H;injection H as<-;unfold YbI;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n Yz)with scratchStart;repeat split;assumption||lia. }
split;[exists stop,fp,top;split;[unfold YaL;split;[exact Hp|rewrite !Keys by(cbn;intuition congruence);auto]|exact Updated]|split;[destruct Ar as(f&u&Fptr&U&Ge);exists f,u;rewrite !Keys by(cbn;intuition congruence);auto|split]].
- split;[unfold YF;rewrite Keys by(cbn;intuition congruence);exact Ev|split;[rewrite Keys by(cbn;intuition congruence);exact Cur|split;[destruct Empty as(w&W);exists w;rewrite Keys by(cbn;intuition congruence);exact W|]]].
destruct Stack as(base&sp&cap&f&upper&S1&S2&S3&Rest);exists base,sp,cap,f,upper;unfold Yj in*;rewrite !(Word ev EvFr)by lia;rewrite !Keys by(cbn;intuition congruence);auto 8.
- split;[unfold Ybg,Yaa in*;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;split;[exact New|split].
+exists hp;unfold YeT,Yaa;rewrite !(Word root Fr)by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj Apart(conj Ca Cb)))))))).
+unfold Ybg,Yaa in*;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qadk.

Module Q9G.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbo QaB QgB Qii QaH Qak QadZ QDr Qadj Qadk Qada.
Definition YdGI {F}(s:state 64 F)ev:=
let tab:=Yaa(memory s)ev 168 in Yd6 s tab \/
(YdFl s tab/\exists key,Ya s(strlit "addr")key/\YdGG s tab key/\w2n key+20<=dimword 64) \/
(exists key,Ya s(strlit "addr")key/\YwZ s tab key).

Theorem YdGJ {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
YH child ->YH root ->mapped s ->
YfR s child rec root bs pl rows n bo arr tx log builder msg fence first ->
YdGI s child ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
YfR t child rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=Yaa(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycf s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybp s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:YfR en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YnL s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:YfR fin child rec root bs pl rows n bo arr tx log builder msg fence first).
{ destruct Empty as[Z|[(Space&addr&Addr&High&Fit)|(addr&Addr&Relative)]].
- exact(YdFk en fin child rec root bs pl rows n bo arr tx log builder msg fence first(Word(n2w 1))rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YdGH en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YdGF en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
exact(YnL fin t child rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)FrT)(f_equal(@memaddrs _ _)FrT)(f_equal(@be _ _)FrT)Post).
Qed.




Lemma YdGK {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
YH ev ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")(ev+n2w 240)%w ->YdGI s ev.
Proof.
intros(Floor&Roof&_) ((hp&fp&top& (Hp&_) &_) &_)Addr.
right;right;exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Q9G.

Module Qadl.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import finite_map.
Import asm.
Import Qac QU QT QN.
Open Scope N_scope.
Local Opaque evaluate.

Lemma YdGL {F}(s t:state 64 F)ret:
Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->
Yl t=Yl s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as _<-;reflexivity.
Qed.
End Qadl.

Module QXn.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaU Qbq QDT.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qao Qaw QU QEN QaP Qbf.
Fixpoint keeps_operand_on_descent key(leaf:prog 64->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b=>framed key a&& (keeps_operand_on_descent key leaf a&&keeps_operand_on_descent key leaf b)
|If _ a b=>keeps_operand_on_descent key leaf a&&keeps_operand_on_descent key leaf b
|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(name=key)) &&keeps_operand_on_descent key leaf q
|_=>true end.
Lemma YdGM(k j:mlstring):negb(bool_decide(k=j))=true ->k<>j.
Proof. intros N ->;assert(T:bool_decide(j=j)=true)by(apply bool_decide_spec;reflexivity);rewrite T in N;discriminate. Qed.
Section preservation.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(key:mlstring)(w:word 64).
Definition YdGN site f args:=forall x b ls rt rv t,reached root start site x ->P x ->Ya x key w ->
QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->P t.
Variable transfer:forall x y,Yl y=Yl x ->P x ->P y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Section key_leaves.
Hypothesis leaves:forall q,leaf q=true ->forall x t,reached root start q x ->P x ->Ya x key w ->evaluate(q,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdGN site f args.
Theorem YdGO p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->forall x t,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(None,t) ->P t.
Proof.
induction p;cbn[fallthrough_check keeps_operand_on_descent];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t R Px Key E;exact(leaves q H x t R Px Key E)|]end;try discriminate.
- intros Check Keep x t R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(transfer z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply Yat;[apply YdGM;exact No|exact Key]|exact B].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;[discriminate|].
apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
apply(IHp2 B KB z t);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(IHp1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold Ya;rewrite(Ybk key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(negb _)in E;[discriminate|injection E as<-].
eapply(transfer z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Check(conj eq_refl eq_refl)x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(transfer u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u At);[apply(transfer z en eq_refl)|apply Yat;[apply YdGM;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End key_leaves.
Hypothesis leaves:forall q,leaf q=true ->YdFU root start P q.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdGN site f args.


End preservation.
End QXn.

Module QFc.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn.
Lemma Y6u {F}(x:state 64 F)name addr p ls rt:
mapped x ->Ya x name addr ->
QJ.entry_call x(strlit "warm_address")[Var Local name]p ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros M Key(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QFc.

Module QLf.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Qadl.
Definition YdGP f:=YdFa f&&
negb(bool_decide(f=strlit "warm_address")||bool_decide(f=strlit "calculate_delegation_cost")).


Lemma YdGQ {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
YdFY q=true ->YdFU(Yob op)s(fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first)q.
Proof.
intros M Fr Root Sep Q x t At Px Run;apply orb_true_iff in Q as[Store|Read].
+destruct q;try discriminate Store;eapply setup_store_step;[exact Fr|exact Root|exact Sep|exact Store|exact Px|exact Run|exact Logic.I].
+pose proof(Ydk _(YbQ 5)q Read x t None(YP _ _(proj1 M)_ _ At)Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YnL x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
End QLf.

Module Qadm.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn.
Theorem YdGR {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop:
YH ev ->YH root ->table_heap_frame s t hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr Heap Keys High((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) &Links).
pose proof(YH0 s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Heap)as New.
destruct Heap as[H Hp Sal Span Bg Tg D Byte Low].
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YdCz s t bs pl rows n bo arr tx log builder msg fence first root floor a b hp Tables H Rows Links D Byte(fun addr B _=>Low addr B)(fun i I=>Word root Fr i ltac:(lia)))as(Rt&Lt).
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i B;destruct Tables as(h&old&fresh&warm&Ptr&_&_&_&_&_&Roof&Above&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Updated:YbI stop fp top).
{ destruct Ord as(Bs&Lm&Floor&ArenaOrder&Ceiling&Al0&AlF&AlT);unfold Yo in H;rewrite Hp0 in H;injection H as<-;unfold YbI;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n Yz)with scratchStart;repeat split;assumption||lia. }
split;[exists stop,fp,top;split;[unfold YaL;split;[exact Hp|rewrite !Keys by discriminate;auto]|exact Updated]|split;[destruct Ar as(f&u&Fptr&U&Ge);exists f,u;rewrite !Keys by discriminate;auto|split]].
- split;[unfold YF;rewrite Keys by discriminate;exact Ev|split;[rewrite Keys by discriminate;exact Cur|split;[destruct Empty as(w&W);exists w;rewrite Keys by discriminate;exact W|]]].
destruct Stack as(base&sp&cap&f&upper&S1&S2&S3&Rest);exists base,sp,cap,f,upper;unfold Yj in*;rewrite !(Word ev EvFr)by lia;rewrite !Keys by discriminate;auto 8.
- split;[unfold Ybg,Yaa in*;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;exact(conj New(conj(ex_intro _ hp Rt)Lt)).
Qed.
End Qadm.

Module Qadn.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn Qadj.
Lemma YdGS {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop:
YH ev ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->w2n hp+20<=w2n stop ->
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->
YwZ t(Yaa(memory t)ev 168)hp.
Proof.
intros(Floor&Roof&_) (_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Hp Ht Size Low High.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Header&_).
pose proof Lay as((HL&NR&_) &_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
assert(Handle:Yaa(memory t)ev 168=Yx a).
{ unfold Yaa;rewrite High;[change(Yaa(memory s)ev 168=Yx a);congruence|].
change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists stop;split;[exact Ht|left;right;split;[|auto]].
rewrite Handle;unfold Yaa,YbYx;rewrite !Low by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
unfold Yj in Order,Cap;rewrite Order,Cap;cbn[theWord];rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);exact End.
Qed.
End Qadn.

Module Qado.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn Qbf QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap.
Definition copy_twenty name(src:exp 64):prog 64:=
panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=
DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:
mapped s ->Ya s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Yc1 s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YW9 en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YNx en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yl t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(Yl t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import Qadn Qadj.
Theorem YdGT {F}(s t:state 64 F)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,Yo s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yo u stop/\
YwZ u(Yaa(memory u)ev 168)hp/\Ya u name hp/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp&fp&top& (Ptr&_) &Ord) &_).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaD(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YQ _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Fresh:P u).
{ apply(YdGR s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,Yab;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }
assert(Key:YwZ u(Yaa(memory u)ev 168)hp).
{ apply(YdGS s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Live Ptr S ltac:(lia));intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|left;exact B|exact(f_equal(fun m=>m q)Mem)|right;change(w2n stop<=scratchStart)in Limit;lia]. }
exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|split;[exact Key|split;[unfold Ya;rewrite Names;exact K|split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]]]]].
Qed.
Theorem YdGU {F}(s t:state 64 F)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,Yo s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yo u stop/\
Ya u name hp/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Fr R P Live Run;destruct(YdGT s t name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret M Fr R Live Run)as(h&stop&u&last&Hp&Al&Room&Ptr&_&Tail).
exists h,stop,u,last;exact(conj Hp(conj Al(conj Room(conj Ptr Tail)))).
Qed.
End Qado.

Module QEs.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap Qbg Qado Qbf QEN.
Definition YiM:=Yh guestFn_calculate_delegation_cost.
Definition YdGV:=match YiM with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YdGW:=match YdGV with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YRx:=match YdGW with Seq g _=>g|_=>panLang.Skip end.
Definition YdGX:=match YdGW with Seq _ b=>b|_=>panLang.Skip end.
Definition YdGY:=match YdGX with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YdGZ:exp 64:=Op Add[RField 0(Var Local(strlit "code"));panLang.Const(n2w 3)].
Example cost_buffer_shape:YdGX=alloc_copy_twenty(strlit "da")YdGZ YdGY.
Proof. reflexivity. Qed.
Example delegation_readers:arithmetic_reader 12(strlit "is_valid_delegation")=true/\
arithmetic_read_only(arithmetic_reader 12)YRx=true/\arithmetic_read_only(arithmetic_reader 12)YdGY=true.
Proof. vm_compute;auto. Qed.
Theorem YdGa {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Ev Root P Live Run Code.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(Ydk _(YbQ 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao4 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGW,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbQ 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(YnL mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YRx YdGX,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YRx,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YRx gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YRx gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YQ _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YdGU after fin(strlit "da")YdGZ YdGY ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root Pa Decision)
as(hp&stop&u&out&_&_&_&_&_&Pu&R&Q&Eq).
apply(Same out fin Eq);exact(Read YdGY u out _(path_mapped _ _ _ _ Ma R)Pu(proj2(proj2 delegation_readers))Q).
Qed.
End QEs.

Module Qadp.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap Qbg Qado Qbf QEN QEs.
Definition YdGb(tag:N)name(fee:N):exp 64:=
panLang.RStruct[panLang.Const(n2w tag);Var Local name;panLang.Const(n2w fee)].
Lemma YdGc {F}(s t:state 64 F)tag name fee ret:
evaluate(panLang.Return(YdGb tag name fee),s)=(Some(panSem.Return ret),t) ->
exists addr,FLOOKUP(locals s)name=Some addr/\ret=panSem.RStruct[ValWord(n2w tag);addr;ValWord(n2w fee)].
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body YdGb eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)name)as[v|]eqn:L in E;cbn in E;try discriminate E;destruct(_<=?_)in E;[injection E as<- _;exists v;auto|discriminate E].
Qed.
Lemma YdGd {F}(s t:state 64 F)g tag name fee r:
evaluate(If g(panLang.Return(YdGb tag name fee))panLang.Skip,s)=(r,t) ->
(r=None ->t=s) /\ (forall ret,r=Some(panSem.Return ret) ->exists addr,FLOOKUP(locals s)name=Some addr/\ret=panSem.RStruct[ValWord(n2w tag);addr;ValWord(n2w fee)]).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]in E;try solve[injection E as<- <-;split;intros;discriminate].
destruct(negb _)in E.
- split;[intros ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)in E;[destruct(_<=?_)in E|];discriminate E|intros ret ->;eapply YdGc;exact E].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[auto|intros;discriminate].
Qed.
Lemma YdGe {F}(s t:state 64 F)ret:evaluate(YRx,s)=(Some(panSem.Return ret),t) ->
exists addr,ret=panSem.RStruct[ValWord(n2w 0);addr;ValWord(n2w 0)].
Proof.
intro E;change(evaluate(If(Cmp Equal(Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(YdGb 0(strlit "addr")0))panLang.Skip,s)=(Some(panSem.Return ret),t))in E.
destruct(proj2(YdGd _ _ _ _ _ _ _ E)ret eq_refl)as(addr&_& ->);eauto.
Qed.
Lemma YdGf {F}(s t:state 64 F)hp ret:
Ya s(strlit "da")hp ->evaluate(YdGY,s)=(Some(panSem.Return ret),t) ->
exists fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord hp;ValWord(n2w fee)].
Proof.
intros Key E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Run&Tail&Exit).
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Km:Ya mid(strlit "da")hp)by(apply Yat;[discriminate|exact Key]).
change(evaluate(Seq(If(Cmp NotEqual(Var Local(strlit "warm"))(panLang.Const(n2w 0)))(panLang.Return(YdGb 1(strlit "da")100))panLang.Skip)(panLang.Return(YdGb 1(strlit "da")3000)),mid)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(If _ _ _,mid))as[[r|]u]eqn:G in Tail.
- injection Tail as -> <-;destruct(proj2(YdGd _ _ _ _ _ _ _ G)ret eq_refl)as(a&A& ->);exists 100;unfold Ya in Km;congruence.
- pose proof(proj1(YdGd _ _ _ _ _ _ _ G)eq_refl)as ->.
destruct(YdGc _ _ _ _ _ _ Tail)as(a&A& ->);exists 3000;unfold Ya in Km;congruence.
Qed.
End Qadp.

Module Q2H.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap Qbg Qado Qbf QEN Qadp QEs Qadj.
Definition YdGg {F}(s:state 64 F)ev ret:=
(exists addr,ret=panSem.RStruct[ValWord(n2w 0);addr;ValWord(n2w 0)]) \/
exists key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] /\YwZ s(Yaa(memory s)ev 168)key.
Lemma YUW {F}(s t:state 64 F)ev ret:
Yy t=Yy s ->YdGg s ev ret ->YdGg t ev ret.
Proof.
intros E[Z|(key&fee&R&hp&Hp&Rel)];[left;exact Z|right;exists key,fee;split;[exact R|exists hp]].
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
unfold Yo in*;rewrite Mem,Gl;auto.
Qed.
Theorem YdGh {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->YdGg t ev ret.
Proof.
intros M Ev Root P Live Run Code.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(Ydk _(YbQ 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao4 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(YUW last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGW,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbQ 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(YnL mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B(Same z mid eq_refl Pz))).
apply(YUW fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YRx YdGX,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YRx,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;left;exact(YdGe gate after ret Guard).
- pose proof(Read YRx gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YQ _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YdGT after fin(strlit "da")YdGZ YdGY ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root Pa Decision)
as(hp&stop&u&out&_&_&_&_&Placed&Key&Pu&R&Q&Eq).
apply(YUW out fin ev ret(f_equal(@Yy _)Eq)).
pose proof(Ydk _(YbQ 12)YdGY(proj2(proj2 delegation_readers))u out _(proj1(path_mapped _ _ _ _ Ma R))Q)as Data.
apply(YUW u out ev ret Data);right;destruct(YdGf u out hp ret Key Q)as(fee&V);exists hp,fee;auto.
Qed.
End Q2H.

Module Q5l.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
YH ev ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
YwZ s(Yaa(memory s)ev 168)key ->YwZ t(Yaa(memory t)ev 168)key.
Proof.
intros Fr(_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Gl Mem(hp&Hp&Rel).
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((HL&NR&_) &_) &_).
assert(Tab:Yaa(memory s)ev 168=Yx a)by congruence.
assert(Hd:Yaa(memory t)ev 168=Yaa(memory s)ev 168).
{ unfold Yaa;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Word:forall i,i<=80 ->Yaa(memory t)(Yx a)i=Yaa(memory s)(Yx a)i).
{ intros i Small;unfold Yaa;rewrite Mem;[reflexivity|]. intros j J;apply Yp5;[exact Fr|cbn in J;intuition lia|rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yo;now rewrite Gl|]. rewrite Hd,Tab in*;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Theorem YdGi {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->YwZ s(Yaa(memory s)ev 168)key ->evaluate(delegation_charge,s)=(None,t) ->
P t/\YwZ t(Yaa(memory t)ev 168)key/\locals t=locals s.
Proof.
intros M Fr Root Geo P Live Key E;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Gl:globals t=globals s)by(change(globals(Yl t)=globals s);rewrite Frame;exact(YdFh en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yl t)addr=memory s addr);rewrite Frame.
assert(Safe:YeW(Yh guestFn_charge_gas)en addr).
{ apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl Away). }
exact(YgR(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
split;[|exact(conj(gas_keeps_warm_key s t ev rec root bs pl rows n bo arr tx log builder msg fence first key Fr Live Gl Mem Key)Loc)].
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(YdFX s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B);[|exact Live].
intros addr Apart;apply Mem;intros i[<-|[<-|[]]];apply Apart;cbn;auto.
Qed.
End Q5l.

Module QYd.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp.
Definition delegated_warm:prog 64:=panLang.Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "code_address")].
Definition YSS:prog 64:=If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip.
Lemma YdGj {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s(strlit "code_address")key ->YwZ s(Yaa(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->P t.
Proof.
intros M Fr Root P Live Word Key E;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6u s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(YnL z t ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)).
apply(YdGJ en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(YnL s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run].
Qed.
Theorem YdGk {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->YdGg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YSS,s)=(None,t) ->P t.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Live.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdGi s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
refine(YdGj mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YQ _ _ _ _ C M)Fr Root Pm _ At E).
unfold Ya;now rewrite L.
Qed.
End QYd.

Module Qadq.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc.


Lemma YdGl {F} root(start x:state 64 F)site f args p ls rt:
reached root start site x ->YN site f args ->QJ.entry_call x f args p ls rt ->
reached root start p(set_locals ls(dec_clock x)).
Proof. intros R Here E;eapply reached_child;[exact R|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact E|eapply bound_run;exact E]. Qed.
End Qadq.

Module Q8j.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QYd QEs Qadq QBJ.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq YSS rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
End Q8j.

Module QHR.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QAh QXn QLf Q8j.
Definition YdGm name:prog 64:=panLang.Call(Some(None,None))(strlit "warm_address")[Var Local name].
Lemma YdGn {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s name(ev+n2w 240)%w ->evaluate(YdGm name,s)=(None,t) ->P t.
Proof.
intros M Fr Root P Live Word E;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6u s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:P en)by exact(YnL s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
apply(YnL z t ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)).
exact(YdGJ en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M Pen(YdGK en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)Run).
Qed.
Fixpoint after_warm_tail(p:prog 64):prog 64:=
match p with
|Dec _ _ _ q|Seq _ q=>after_warm_tail q
|DecCall _ _ f _ q=>if bool_decide(f=strlit "calculate_delegation_cost")
then match q with Dec _ _ _(Seq _ rest)=>rest|_=>panLang.Skip end else after_warm_tail q
|_=>panLang.Skip end.
Definition YdGo op:=after_warm_tail(Yob op).
End QHR.

Module Qh2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQH Qk5 Qaf QaN Qbr QbU Qah Qce QfI Qag QN QT QJ Qf5 Qbu Qgs QZ Qap QaZ QY QuA Qbz.
Open Scope N_scope.
Import Qam QC2 Qat QaE QU Qkl QaMg QwW Qy3 Qba QjD QeJ Q0D QAN Qax Qbl Qao QbX Qa0 ProtectedGlobal Qa3 Qbu Qnu QkY Qii Qaw Qch.
Import asm.
Import panLang.
Import QUx Qao Qak Q0D QAO QaMh Qim.
Definition Yc9:=Yh guestFn_extend_memory.
Definition YdGp(a e:exp 64):=match a with Op Add[Var Global k;Const w]=>bool_decide(k=strlit "ev")&&(bool_decide(w=n2w 32)||bool_decide(w=n2w 40))|_=>false end.
Definition YdGq(p:prog 64):=match p with Store a e=>YdGp a e|_=>false end.
Definition YdGr:=Eval vm_compute in grow_preparation 12(List.map strlit["frame_mem_alloc";"memzero"]).
Definition YdGs:=Ydr YdGr.
Definition YdGt:=Eval vm_compute in grow_preparation 12[strlit "frame_mem_alloc"].
Definition YdGu:=Ydr YdGt.
Example expand_helpers_closed:forallb(YaG YdGq YdGs)(functions guestAst)=true/\
forallb(YaG Y0x YdGu)(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Example expand_syntax:
YbRE YdGp(fun _ _=>false)(fun f=>YdGu f||bool_decide(f=strlit "memzero"))Yc9=true/\
scalar_store_scope YdGq YdGs FEMPTY Yc9=true/\keeps_key(strlit "ev")YmA Yc9=true.
Proof. vm_compute;auto. Qed.
Lemma YdGv a e:YdGp a e=true ->exists i,(i=32 \/i=40) /\a=Yfn(strlit "ev")i.
Proof. intro Q;unfold YdGp in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K&W);apply bool_decide_spec in K;subst;apply orb_true_iff in W as[Q|Q];apply bool_decide_spec in Q;subst;eauto.
Qed.
Definition YdGw {F}(s:state 64 F)(ev:word 64):=forall p u args b ls rt,
reached Yc9 s p u ->YN p(strlit "memzero")args ->QJ.entry_call u(strlit "memzero")args b ls rt ->
exists dst size,Ya(set_locals ls(dec_clock u))(strlit "dst")dst/\Ya(set_locals ls(dec_clock u))(strlit "n")(n2w size) /\w2n dst+size<=w2n ev.
End Qh2.

Module Q7E.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 QaF Qm2 QbK QV7 QbJ Qbp.
Definition expansion_names:=Ydr(map strlit["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->Y8 s ->
evaluate(Yh guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->Y8 t.
Proof.
intros M A E;refine(YvZ expansion_names _(Yh guestFn_extend_memory)eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]. exact(YazG(set_locals ls x)y val(proj1 Mx)Ax Run).
- assert(Fn:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct Ax as(h&fp&sp&Ptr&Ord);exists h,fp,sp;split;[unfold YaL;rewrite(YbS0(set_locals ls x)y _(proj1 Mx)Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:=
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\
(forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Theorem YdGx {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
Y8 t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D Byte(Heap&High) (_& (oldfp&sp&_&SP&OldBound) & (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&G).
destruct Arenas as(h&fp&top& (Hp&Fp&Top) &Ord);pose proof Ord as(_&_&Start&Order&Roof&_).
assert(TopS:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top))by(rewrite<-Keys by(cbn;auto 9);exact Top).
rewrite SP in TopS;injection TopS as<-.
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply High;[destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;intuition lia. }
assert(RFields:forall off,off=168 \/off=176 ->Yj t root off=Yj s root off).
{ intros off I;destruct Geo as[->|Later];[apply Field;cbn;intuition congruence|].
unfold Yj;apply High;[destruct Root as(_&Fit&_);change(w2n root+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia| |];apply YdFA;[rewrite Yq by(pose proof(proj1(proj2 Root))as Fit;change(w2n root+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia|lia|rewrite Yq by(pose proof(proj1(proj2 Root))as Fit;change(w2n root+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
assert(New:Ydb t bs pl rows n bo arr tx log builder msg fence first root a b).
{ apply(YyL s t bs pl rows n bo arr tx log builder msg fence first root a b G);try assumption.
intros k In;apply Keys;cbn in In|-*;tauto. }
split;[exists h,fp,sp;exact(conj(conj Hp(conj Fp Top))Ord)|split;[exists fp,sp;exact(conj Fp(conj Top(conj Order(proj2 OldBound))))|split]].
- split;[unfold YF;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v&Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base&cur&cap&f&u&B&S&C&Le&Cap&Place&Bound&OldTop&_&_&_&Upper);rewrite SP in OldTop;injection OldTop as<-.
exists base,cur,cap,fp,sp;rewrite !Field by(cbn;auto 6);repeat split;auto;lia.
- split;[|exists a,b;exact New].
destruct G as(_& (_&Pa&Pb&_) &A&B);destruct New as(_& (_&Qa&Qb&_) &X&Y).
unfold Ybg;assert(Slots:forall off,off=168 \/off=176 ->Yaa(memory t)ev off=Yaa(memory s)ev off).
{ intros i I;unfold Yaa;f_equal;apply Field;cbn;intuition congruence. }
rewrite !Slots by auto;split;congruence.
Qed.
End Q7E.

Module QM7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQH Qk5 Qaf QaN Qbr QbU Qah Qce QfI Qag QN QT QJ Qf5 Qbu Qgs QZ Qap QaZ QY QuA Qbz.
Open Scope N_scope.
Import Qam QC2 Qat QaE QU Qkl QaMg QwW Qy3 Qba QjD QeJ Q0D QAN Qax Qbl Qao QbX Qa0 ProtectedGlobal Qa3 Qbu Qnu QkY Qii Qaw Qch.
Import asm.
Import panLang.
Import QUx Qao Qak Q0D QAO QaMh Qim.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qbw QbX QadX QEa QadW Qbu QbU QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 QaF Qm2 QbK QV7 QbJ Qbp QUx Qao Qak Q0D QAO QaMh Qim Qacn Qh2 Q7E.


Definition YdGy k:Prop:=forallb(Qah.entry_ok k YdGs)(functions guestAst)=true/\keeps_key k YdGs Yc9=true.
Example expand_preserves_keys:List.Forall YdGy expansion_global_keys.
Proof. repeat(apply Forall_cons;[unfold YdGy;split;vm_compute;reflexivity|]);constructor. Qed.



Lemma YdGz {F}(s t:state 64 F)k rv:List.In k expansion_global_keys ->
code s=Yi ->evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;destruct(proj1(Forall_forall _ _)expand_preserves_keys k I)as(Closed&Body);exact(Yap k YdGs Closed(Yc9,s)C Body _ t E).
Qed.
End QM7.

Module Qadr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Open Scope N_scope.







Import QU.
Definition YdH0 dst len:prog 64:=
Seq(YFg dst len)
(Seq(panLang.Store(Yfn(strlit "ev")32) (Var Local(strlit "nlen")))
(panLang.Return(panLang.Const(n2w 0)))).
End Qadr.

Module Q39.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add[Ygk 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match Yc9 with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq(If expansion_cond growth_arm panLang.Skip)(YdH0 clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(Ygk 32)(Dec(strlit "cap")One(Ygk 40)
(Dec(strlit "nlen")One(Op Add[Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:Yc9=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.
End Q39.

Module Qads.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Definition YdH1(w:word 64):word 64*word 64:=
let a:=(w&&n2w 4294967295)%w in let b:=word_lsr w 32 in
let m:=word_add_carry(a*b)%w(b*a)%w(n2w 0)in
let lo:=word_add_carry(a*a)%w(word_lsl(fst m)32) (n2w 0)in
(fst lo,(b*b+(word_lsr(fst m)32+(word_lsl(snd m)32+(snd lo+n2w 0))))%w).
Lemma YdH2 {F}(s t:state 64 F)w v:
Ya s(strlit "a")w ->Ya s(strlit "b")w ->
evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return v),t) ->
v=panSem.RStruct[ValWord(fst(YdH1 w));ValWord(snd(YdH1 w))].
Proof.
intros A B E;unfold Yh in E;cbn[guestFn_mul64x64 body]in E;unfold Ya in A,B.
repeat lazymatch type of E with
|evaluate(Dec _ _ _ _,_)=_=>
let D:=fresh "D" in let v':=fresh "v" in let u:=fresh "u" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(v' &u&D&E' &_);clear E;rename E' into E;
YaJO D A B;injection D as<-
|evaluate(Seq(Primitive _ _ _)_,_)=_=>
let D:=fresh "D" in let vs:=fresh "vs" in let v':=fresh "v" in
destruct(YaJL _ _ _ _ _ _ _ E)as(vs&v' &D&P&E');clear E;rename E' into E;
YaJO D A B;injection D as<-;injection P as<-
end.
apply YaJD in E;YaJO E A B;injection E as<-.
reflexivity.
Qed.

Lemma YdH3(a b:word 64):snd(word_add_carry a b(n2w 0))=n2w 0 \/snd(word_add_carry a b(n2w 0))=n2w 1.
Proof. unfold word_add_carry;cbn[snd];destruct(_<=? _);auto. Qed.
Lemma YdH4(w:word 64):w2n w<=576460752303423487 ->snd(YdH1 w)=n2w 0 ->w2n w<4294967296.
Proof.
intros Limit Zero;unfold YdH1 in Zero;cbn[snd]in Zero.
set(b:=word_lsr w 32)in*;set(a:=(w&&n2w 4294967295)%w)in*.
set(m:=word_add_carry(a*b)%w(b*a)%w(n2w 0))in*.
set(lo:=word_add_carry(a*a)%w(word_lsl(fst m)32)(n2w 0))in*.
assert(B:w2n b=w2n w/4294967296)by(unfold b;rewrite w2n_lsr;reflexivity).
assert(Hb:w2n b<=134217727)by(pose proof(N.div_mod(w2n w)4294967296 ltac:(discriminate));lia).
assert(Sq:w2n b*w2n b<=18014398241046529)by(exact(N.mul_le_mono _ _ _ _ Hb Hb)).
assert(Mid:w2n(word_lsr(fst m)32)<=4294967295).
{ rewrite w2n_lsr;change(2^32)with 4294967296;pose proof(w2n_lt(fst m))as H;change(dimword 64)with 18446744073709551616 in H;pose proof(N.div_mod(w2n(fst m))4294967296 ltac:(discriminate));lia. }
assert(Carry:w2n(word_lsl(snd m)32)<=4294967296)by(unfold m;destruct(YdH3(a*b)%w(b*a)%w)as[->| ->];vm_compute;discriminate||reflexivity).
assert(Last:w2n(snd lo)<=1)by(unfold lo;destruct(YdH3(a*a)%w(word_lsl(fst m)32))as[->| ->];vm_compute;discriminate||reflexivity).
apply(f_equal w2n)in Zero;change(w2n(n2w 0:word 64))with 0 in Zero.
unfold word_add,word_mul in Zero;rewrite !w2n_n2w in Zero;change(dimword 64)with 18446744073709551616 in Zero;change(w2n(n2w 0:word 64))with 0 in Zero.
repeat rewrite N.mod_small in Zero by lia.
assert(w2n b=0)by nia;pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate));pose proof(N.div_mod(w2n w)4294967296 ltac:(discriminate));lia.
Qed.
End Qads.

Module QrF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf.
Definition YjY:word 64:=n2w 18446744073709551615.
Theorem YdH5 {F}(s t:state 64 F)x rv:
code s=Yi ->Ya s(strlit "size")x ->
evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return rv),t) ->
rv<>ValWord YjY ->w2n x<137438953472.
Proof.
intros C X Run Finite.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&Look&WRun&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "words_of")=Some([(strlit "n",One)],(Yh guestFn_words_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of WRun with evaluate(_,?en)=_=>destruct(YaL6 en z x val C eq_refl WRun)as(w& -> &Len&Max)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in Tail end.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&pc&ls&rt&val&z2&u2&Args2&Look2&Mul&End&_).
assert(W:Ya mid(strlit "w")w)by(apply Qbf.YaS).
cbn[extra.OPT_MMAP eval]in Args2;rewrite W in Args2;injection Args2 as<-.
assert(Cm:code mid=Yi)by(unfold mid;change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ WRun);exact C).
unfold lookup_code in Look2;rewrite Cm,YaJP in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Mul with evaluate(_,?en)=_=>pose proof(YdH2 en z2 w val ltac:(unfold Ya;cbn[locals set_locals];change(FLOOKUP(FEMPTY|+ (strlit "a",ValWord w) |+ (strlit "b",ValWord w))(strlit "a")=Some(ValWord w));rewrite !FLOOKUP_UPDATE;reflexivity)eq_refl Mul)as ->end.
lazymatch type of End with evaluate(Seq(If ?g _ _)_,?st)=_=>set(last:=st)in End;assert(G:eval last g=Some(ValWord(if bool_decide(snd(YdH1 w)=n2w 0)then n2w 0 else n2w 1)))end.
{ cbn[eval last set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(ValWord(if negb(bool_decide(snd(YdH1 w)=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(if bool_decide(snd(YdH1 w)=n2w 0)then n2w 0 else n2w 1):panSem.v 64));destruct(bool_decide(snd(YdH1 w)=n2w 0));reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G End)as Choice.
destruct(bool_decide(snd(YdH1 w)=n2w 0))eqn:High.
- apply bool_decide_spec in High;pose proof(YdH4 _ Max High);lia.
- change(Some(ValWord YjY)=Some rv)in Choice;injection Choice as<-;contradiction.
Qed.
End QrF.

Module Qrc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd.
Definition YdH6(v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<137438953472.

Lemma YdH7 {F}(s t:state 64 F)g e tail rv:
evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return rv),t) ->
eval s e=Some rv \/(eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return rv),t)).
Proof.
intro Run;destruct(Y5f _ _ _(panLang.Return e)_ _ eq_refl Run)as(w&G&Branch).
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst w;auto|left;exact(YtR _ _ _ _ Branch)].
Qed.
Lemma YdH8 {F}(s:state 64 F)l r:
eval s(Cmp NotLower l r)=Some(ValWord(n2w 0)) ->
exists x y,eval s l=Some(ValWord x) /\eval s r=Some(ValWord y) /\w2n x<w2n y.
Proof.
cbn[eval];destruct(eval s l)as[[[x]| |]|],(eval s r)as[[[y]| |]|];try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(w2n x<? w2n y)eqn:H;[intro;apply N.ltb_lt in H;exists x,y;auto|discriminate].
Qed.
Ltac quote_bind run YdH9 args lookup child next:=
let pc:=fresh "pc" in let ls:=fresh "ls" in let rt:=fresh "rt" in let val:=fresh "val" in
let z:=fresh "z" in let u:=fresh "u" in let vs:=fresh "vs" in
destruct(Ya8 _ _ _ _ _ _ _ _ run)as(vs&pc&ls&rt&val&z&u&args&lookup&child&next&_);
let G:=fresh "Guest" in assert(G:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ child);exact YdH9);
lazymatch type of next with evaluate(_,?st)=_=>let mid:=fresh "mid" in set(mid:=st)in next;
change(code mid=Yi)in G end;clear run;rename next into run.
Ltac quote_zero run:=apply YdH7 in run;destruct run as[run|[?guard run]];
[injection run as<-;eexists _,(n2w 0);split;[reflexivity|vm_compute;reflexivity]|].
Theorem YdHA {F}(s t:state 64 F)rv:
code s=Yi ->evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->YdH6 rv.
Proof.
intros C Run;unfold Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
Ltac step_quote H:=lazymatch type of H with evaluate(DecCall _ _ _ _ _,?s)=_=>let G:=fresh "G" in assert(G:code s=Yi)by assumption;
let A:=fresh in let L:=fresh in let B:=fresh in let T:=fresh in quote_bind H G A L B T end.
step_quote Run;quote_zero Run.
step_quote Run;step_quote Run;step_quote Run;quote_zero Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(curval&curout&Read&Tail&_);clear Run;rename Tail into Run.
lazymatch type of Run with evaluate(_,?st)=_=>let en:=fresh in set(en:=st)in Run;assert(code en=Yi)by assumption end.
step_quote Run;step_quote Run;quote_zero Run.
lazymatch goal with H:eval ?st(Cmp NotLower ?x ?y)=_|- _=>destruct(YdH8 st x y H)as(before&after&Bef&Aft&Lt)end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode:code st=Yi)by assumption end.
quote_bind Run CostCode Args Look Cost Tail.
cbn[extra.OPT_MMAP]in Args;rewrite Aft in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memory_gas_cost")=Some([(strlit "size",One)],(Yh guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite CostCode,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode2:code st=Yi)by assumption end.
quote_bind Run CostCode2 Args2 Look2 Cost2 Tail2.
quote_zero Run.
lazymatch type of Cost with evaluate(_,?en)=(Some(panSem.Return ?ca),_)=>assert(Finite:ca<>ValWord YjY)by(
intro Same;subst ca;match goal with H:eval ?st(Cmp Equal _ _)=Some(ValWord(n2w 0)) |- _=>unfold st in H;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;try discriminate H;
match type of H with context[FLOOKUP(locals ?mid)_]=>unfold mid in H;cbn[set_var set_locals locals]in H;rewrite FLOOKUP_UPDATE in H;discriminate H end end);
pose proof(YdH5 en _ after _ CostCode eq_refl Cost Finite)as Bound end.
apply YtR in Run.
lazymatch type of Run with eval ?st _=_=>set(last:=st)in Run end.
assert(Bindings:eval last(Var Local(strlit "after"))=Some(ValWord after) /\ eval last(Var Local(strlit "before"))=Some(ValWord before)).
{ unfold last,mid6,mid5;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn[eval]in Aft,Bef;split;assumption. }
destruct Bindings as[Af Be].
lazymatch type of Run with eval _(panLang.RStruct[?fee;?delta])=_=>remember fee as fe in Run;cbn[eval extra.OPT_MMAP]in Run;
cbn[eval]in Af,Be;rewrite Af,Be in Run;destruct(eval last fe)as[[[f]| |]|]eqn:FE;try discriminate Run;
try(subst fe;cbn[eval extra.OPT_MMAP]in FE;repeat match type of FE with context[FLOOKUP ?m ?k]=>destruct(FLOOKUP m k)as[[[?]| |]|]end;discriminate FE)end.
injection Run as<-;exists f,(after-before)%w;split;[reflexivity|rewrite word_sub_w2n by(apply WORD_LS;lia);lia].
Qed.
End Qrc.

Module Qadt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc QaB QaG QaK.
Definition YdHB(v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<274877906944.


Lemma YdHC {F}(s t:state 64 F)k sh es p rv:
code s=Yi ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->
exists f d(mid last:state 64 F),w2n d<137438953472/\code mid=Yi/\locals mid=locals s|+ (k,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(p,mid)=(Some(panSem.Return rv),last).
Proof.
intros C Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Ce:code en=Yi)by exact C end.
destruct(YdHA _ _ _ Ce Body)as(f&d& -> &Bound).
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end;repeat split;try assumption.
change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Body);exact C.
Qed.
Theorem YdHD {F}(s t:state 64 F)rv:code s=Yi ->
evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return rv),t) ->YdHB rv.
Proof.
intros C Run;destruct(YdHC _ _ _ _ _ _ _ C Run)as(a&x&m&u&X&Cm&Lm&Tail).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
apply YdH7 in Tail as[Early|(_&Tail)].
{ change(FLOOKUP(locals m)(strlit "a")=Some rv)in Early;rewrite A in Early;injection Early as<-;exists a,x;split;[reflexivity|lia]. }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(saved&q&Read&B&_).
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaD store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cm).
destruct(YdHC _ _ _ _ _ _ _ Cv After)as(b&y&m2&u2&Y&Cm2&Lm2&Rest).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(YaD store _ _ _ _ eq_refl Rest)as(fin&Second&Last)end.
pose proof(proj1(Ybj _ _ _ _ First))as Lv.
pose proof(proj1(Ybj _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord b;ValWord y])).
{ rewrite Lf,Lm2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf];apply YdH7 in Last as[Early|(_&Last)].
{ change(FLOOKUP(locals fin)(strlit "b")=Some rv)in Early;rewrite Bf in Early;injection Early as<-;exists b,y;split;[reflexivity|lia]. }
apply YtR in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Bf in Last.
change(Some(panSem.RStruct[ValWord(a+(b+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some rv)in Last.
rewrite !(proj1 WORD_ADD_0)in Last;injection Last as<-;exists(a+b)%w,(x+y)%w;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qadt.

Module Qtb.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qadt Qmd Qbl.
Definition YPh(p:prog 64):=match p with Seq(If(Cmp Equal(Var Local k)_)_ _)_=>bool_decide(k=strlit "expand_by")|_=>false end.
Definition YdHE:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "extend_memory")))
(grow_preparation 15(source_callees(Yob 244)++source_callees(Yob 250))).
Definition YdHF:=Ydr YdHE.
Lemma YdHG:forallb(YaG YPh YdHF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdHH {F}(s t:state 64 F):code s=Yi ->reached Yc9 s Yc9 t ->s=t.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_& ->)|(p&st&Step&More)];[reflexivity|].
assert(Cst:code st=Yi)by exact(Yfb _ _ _ _ C Step).
rewrite expansion_split in Step;inversion Step;subst;exfalso;
lazymatch type of More with reached ?p ?v _ _=>assert(Safe:excludes_site YPh YdHF p=true)by(vm_compute;reflexivity);
pose proof(YaT YPh YdHF YdHG p v Yc9 t Cst Safe More)as Bad;discriminate Bad end.
Qed.
Definition Y7Y:=strlit "x".
Definition Y1E:=RField 1(Var Local Y7Y):exp 64.
Definition YdHI {F}(active:bool)(s:state 64 F):=active=true ->
exists fee d,FLOOKUP(locals s)Y7Y=Some(panSem.RStruct[ValWord fee;ValWord d]) /\w2n d<274877906944.
Fixpoint quote_path(active:bool)(p:prog 64):bool:=
if excludes_site YPh YdHF p then true else negb(YPh p) &&
match p with
|Seq a b=>framed Y7Y a&&quote_path active a&&quote_path active b
|If _ a b=>quote_path active a&&quote_path active b
|Dec k _ _ b=>negb(bool_decide(k=Y7Y)) &&quote_path active b
|DecCall k _ f _ b=>YdHF f&&
(if bool_decide(k=Y7Y)then bool_decide(f=strlit "extend_memory_cost2") &&quote_path true b else quote_path active b)
|panLang.Call(Some(None,None))f[RField i(Var Local k)]=>active&&bool_decide(f=strlit "extend_memory") &&(i=?1) &&bool_decide(k=Y7Y)
|_=>false end.
Example handler_quote_sites:quote_path false(Yob 244)=true/\quote_path false(Yob 250)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qtb.

Module QOU.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qmd Qbl Qtb Qadt QXn.
Definition YdHJ {F}(s:state 64 F):=exists d,Ya s(strlit "expand_by")d/\w2n d<274877906944.
Lemma YdHK {F}active(s t:state 64 F):
FLOOKUP(locals t)Y7Y=FLOOKUP(locals s)Y7Y ->YdHI active s ->YdHI active t.
Proof. intros E H On;destruct(H On)as(f&d&Pair&Bound);exists f,d;split;[now rewrite E|exact Bound]. Qed.
Lemma YdHL {F}(s u:state 64 F)args b ls rt rv:
code s=Yi ->QJ.entry_call s(strlit "extend_memory_cost2")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
YdHI true(set_var Y7Y rv(set_locals(locals s)u)).
Proof.
intros C(vs&_&L&_)Run _.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YdHD(set_locals ls(dec_clock s))u _ C Run)as(f&d& -> &Bound);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma YdHM {F}(s t:state 64 F)b ls rt:code s=Yi ->YdHI true s ->
QJ.entry_call s(strlit "extend_memory")[Y1E]b ls rt ->
reached b(set_locals ls(dec_clock s))Yc9 t ->YdHJ t.
Proof.
intros C T(vs&Args&L&_)At;destruct(T eq_refl)as(f&d&P&Bound).
cbn[Y1E extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of At with reached _ ?en _ _=>rewrite<-(YdHH en t C At)end;exists d;split;[reflexivity|exact Bound].
Qed.
Local Opaque YPh excludes_site Yc9.
Theorem YdHN {F} p:forall active,quote_path active p=true ->forall(s t:state 64 F),
code s=Yi ->YdHI active s ->reached p s Yc9 t ->YdHJ t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site YPh YdHF p)eqn:Free end;
try solve[exfalso;pose proof(YaT _ _ YdHG _ _ _ _ C Free At)as Bad;assert(Mark:YPh Yc9=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(q&u&Step&More)];
try solve[subst;assert(Mark:YPh Yc9=true)by reflexivity;congruence];
assert(Cu:code u=Yi)by exact(Yfb _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply YdGM in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(YdHK active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L]R];inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu| |exact More]. apply(YdHK active start0);[eapply Ybk;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn]Id]K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(YdHM start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ YdHG _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(YaT _ _ YdHG _ _ _ _ Cu Clean More)as Bad;assert(Mark:YPh Yc9=true)by reflexivity;congruence;discriminate.
+destruct(bool_decide(_=Y7Y))eqn:Key in Rest.
*apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply bool_decide_spec in Fn;subst;eapply IHp;[exact Ok|exact Cu| |exact More];eapply YdHL;eassumption.
*eapply IHp;[exact Rest|exact Cu| |exact More]. apply(YdHK active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.

Corollary YdHO {F}op(s t:state 64 F):(op=244 \/op=250) ->code s=Yi ->
reached(Yob op)s Yc9 t ->YdHJ t.
Proof. intros[->| ->]C R;[eapply(YdHN _ false(proj1 handler_quote_sites))|eapply(YdHN _ false(proj2 handler_quote_sites))];[exact C|intros Bad;discriminate Bad|exact R|exact C|intros Bad;discriminate Bad|exact R]. Qed.
End QOU.

Module Qsi.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qmd Qbl Qtb Qadt QXn QOU Qrc.
Import alist.
Import QqJ Qnf QqS QoO QlI QJ QbX QZ Qox.
 
Definition YdHP(k:word 64)(n:N):bool:=(w2n k+8*n<=?24)||((48<=?w2n k)&&(w2n k+8*n<=?280)).
Definition YdHQ(v:exp 64):bool:=match v with RField i(Var Local x)=>(i=?0)&&bool_decide(x=strlit "dest") |_=>false end.
Definition field_mark(p:prog 64):bool:=match p with
|panLang.Store dst v=>match Yjn dst with Some k=>negb(if YdHQ v then YdHP k 1 else
match YdB6 v with Some n=>YdHP k n|None=>false end) |None=>false end
|StoreByte dst _=>match Yjn dst with Some k=>negb((w2n k+8<=?24)||((48<=?w2n k)&&(w2n k+8<=?280))) |None=>false end
|_=>false end.
Definition YdHR(x:varname)(sh:shape):bool:=if bool_decide(x=strlit "dest")then match sh with Comb[One;One;One;One]=>true|_=>false end else true.












Local Opaque Yi.






 


Lemma YdHS(x:v 64):shape_of x=One ->length(flatten x)=1%nat.
Proof. destruct x;cbn;intro H;try reflexivity;discriminate H. Qed.


 
End Qsi.

Module Qadu.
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
Import QT QN QU QQ QZ QY QAH Qap QcZ QbF Quh QbX QlI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QAD.
 
Definition YdHT {F}(s:state 64 F)(ev fp:word 64):=exists mem len cap:word 64,
Yj s ev 24=panSem.Word mem/\Yj s ev 32=panSem.Word len/\Yj s ev 40=panSem.Word cap/\
w2n mem+w2n cap<=w2n fp/\w2n len<=w2n cap.
Inductive chain_fmi {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
|fmi_base ev:chain_fmi s base base ev
|fmi_link rec ev parent prev m56:w2n rec+104<=w2n ev ->YH ev ->w2n ev+280<=w2n prev ->
w2n prev+104<=w2n parent ->YH parent ->
Yj s rec 0=panSem.Word parent ->Yj s rec 8=panSem.Word prev ->Yj s rec 56=panSem.Word m56 ->
YdHT s parent m56 ->chain_fmi s base prev parent ->chain_fmi s base rec ev.


Lemma YdHU {F}(s t:state 64 F)base rec ev:chain_fmi s base rec ev ->
(forall a,YJ4 rec ev a ->memory t a=memory s a) ->chain_fmi t base rec ev.
Proof.
intros Ch;induction Ch as[ev|rec ev parent prev m56 B R G1 G2 Rp P V M Fm Tail IH];intros Keep;[constructor|].
destruct(Ytu ev R)as(Hi&_);destruct(Ytu parent Rp)as(Hp&_).
assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->Yj t rec k=Yj s rec k).
{ intros k Kk;unfold Yj;apply Keep;unfold YJ4,YcLc;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
assert(Par:forall k,k<=40 ->Yj t parent k=Yj s parent k).
{ intros k Kk;unfold Yj;apply Keep;left;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hp;lia);lia. }
apply(fmi_link t base rec ev parent prev m56 B R G1 G2 Rp);try(rewrite Cell by lia;assumption).
- destruct Fm as(mem&len&cap&M24&M32&M40&L1&L2);exists mem,len,cap;rewrite !Par by lia;repeat split;assumption.
- apply IH;intros a A;apply Keep;left;right.
destruct A as[[In|Far]|In];change scratchEnd with 2965299200 in*;lia.
Qed.
 
Lemma YdHV {F}(s:state 64 F)base rec ev parent prev m56:chain_fmi s base rec ev ->rec<>base ->
Yj s rec 0=panSem.Word parent ->Yj s rec 8=panSem.Word prev ->Yj s rec 56=panSem.Word m56 ->
YdHT s parent m56/\chain_fmi s base prev parent.
Proof.
intros Ch Nb P V M;destruct Ch as[|rec ev parent' prev' m56' _ _ _ _ _ P' V' M' Fm Tail];[congruence|].
rewrite P in P';rewrite V in V';rewrite M in M';injection P' as<-;injection V' as<-;injection M' as<-;exact(conj Fm Tail).
Qed.
 
End Qadu.

Module Qadv.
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
Import QT QN QU QQ QZ QY QAH Qap QcZ QbF Quh QbX QlI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QAD Qadu.
 
Definition YdHW {F}(s:state 64 F)(ev:word 64):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
YdHT s ev fp/\w2n fp<=w2n sp.
Definition YdHX(ev a:word 64):=a=(ev+n2w 24)%w \/a=(ev+n2w 32)%w \/a=(ev+n2w 40)%w.
Lemma YdHY {F}(s t:state 64 F)ev fp fp':YdHT s ev fp ->(forall a,YdHX ev a ->memory t a=memory s a) ->
w2n fp<=w2n fp' ->YdHT t ev fp'.
Proof.
intros(mem&len&cap&M24&M32&M40&L1&L2)Keep Le;exists mem,len,cap;unfold Yj in*.
rewrite !Keep by(unfold YdHX;tauto);repeat split;try assumption;lia.
Qed.
 


 
Theorem pop_transfer {F}(s t:state 64 F)base rec ev parent prev kind m48 m56:
chain_fmi s base rec ev ->rec<>base ->
Yj s rec 0=panSem.Word parent ->Yj s rec 8=panSem.Word prev ->Yj s rec 16=panSem.Word kind ->
Yj s rec 48=panSem.Word m48 ->Yj s rec 56=panSem.Word m56 ->w2n m56<=w2n m48 ->
(forall a,YdHX parent a ->memory t a=memory s a) ->(forall a,YJ4 prev parent a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord m48) ->
YdHW t parent/\chain_fmi t base prev parent.
Proof.
intros Ch Nb P V _ _ M Ord KeepF KeepM Fp Sp.
destruct(YdHV s base rec ev parent prev m56 Ch Nb P V M)as(Fm&Tail).
split;[exists m56,m48;repeat split;try assumption;exact(YdHY s t parent m56 m56 Fm KeepF(N.le_refl _))|].
exact(YdHU s t base prev parent Tail KeepM).
Qed.
 


 


 
End Qadv.

Module QD3.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP Qpr Qa3 QkY Qgu QQ QbZ Qmp QcZ Qd9 Qah Qce Qag QJ Qaf QbX QAm Qwg Qyl Qaa Qbu Qap Quh QlI Qdv QoO Qox QqJ Qyq QDM Qmr Qda Qnc QbF Qkh QrR Qcs Qr4 QkS Qax QAD QEB QDN QER Qgp.
Import Parameters.
Import alignment.
 
Lemma YdHZ {F}(s t:state 64 F)base oev ocont rec0 ev0 kind msg fp sp len gas bank ret:
mapped s ->Yv8 s base oev ocont rec0 ev0 ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=w2n rec0 ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
Ybh s ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),ret=ValWord child/\w2n child+280<=w2n sp/\w2n rec+104<=w2n child/\YH child/\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
Yj t rec 0=panSem.Word ev0/\Yj t rec 8=panSem.Word rec0/\Yj t rec 16=panSem.Word kind/\
marked_chain t base rec0 ev0/\Yj t base 0=panSem.Word oev/\Yj t base 8=panSem.Word ocont.
Proof.
intros M Placed K Msg Fp Sp Low Order Floor Place Room Len Fit Gas Bank Empty Run.
pose proof Placed as(Ev&Cc&Chain&O0&O8).
pose proof(YdBN s base rec0 ev0 Chain)as Fc.
destruct(YcLd s base rec0 ev0 Fc)as(B0&R0);destruct(Ytu ev0 R0)as(Hi0&_).
destruct(YcLa s t ev0 rec0 kind msg fp sp len gas bank ret M Ev Cc K Msg Fp Sp Low Order ltac:(lia)
Place Room Len Fit Gas Bank Empty Run)as(child&rec& -> &Record&Gap&Below&Evt&Rt&L0&L8&L16&Keep).
assert(Kept:forall a,YJ4 rec0 ev0 a ->memory t a=memory s a)by(intros a C;apply Keep;unfold YJ4,YcLc in C;lia).
assert(Base:forall k,k<=16 ->Yj t base k=Yj s base k).
{ intros k Kk;unfold Yj;apply Keep;destruct(YcLe s base rec0 ev0 Fc)as[<-|Far].
- rewrite(cell_offset rec0 ev0 k R0 B0 ltac:(lia));lia.
- rewrite(YcLg s base rec0 ev0 k Fc ltac:(lia));lia. }
exists child,rec;refine(conj eq_refl(conj Gap(conj Below(conj Record(conj Evt(conj Rt(conj L0(conj L8(conj L16(conj _(conj _ _))))))))))).
- exact(YdBP s t base rec0 ev0 Chain Kept).
- rewrite Base by lia;exact O0.
- rewrite Base by lia;exact O8.
Qed.
Example frame_start_fragment:
YXj(Yh guestFn_frame_start)=true/\decls_good YnU(Yh guestFn_frame_start)=true/\
excludes_site mark_store neutral(Yh guestFn_frame_start)=true/\excludes_site mark_store neutral Yge=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QiT.
 
Definition YdHa:list funname:=map strlit["frame_mem_alloc";"frame_mem_release";"mem_init"].
Definition YdHb:list funname:=map strlit
["mem_init"; "frame_mem_alloc"; "frame_mem_release"; "extend_memory"; "charge_with_memory"; "frame_new";
"op_keccak"; "op_mstore"; "op_mstore8"; "op_mload"; "op_mcopy"; "op_log"; "copy_from_buffer";
"op_calldatacopy"; "op_codecopy"; "op_extcodecopy"; "op_returndatacopy"; "op_return"; "op_revert";
"op_dispatch"; "frame_open"; "finish_child"; "run_frames"; "start_child"; "process_message";
"process_create_message"; "generic_create"; "op_create"; "op_create2"; "generic_call"; "op_call";
"op_callcode"; "op_delegatecall"; "op_staticcall"; "process_message_call";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "process_transaction";
"process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3";
"attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition YdHc(f:funname):bool:=neutral f&&negb(existsb(fun g=>bool_decide(g=f))YdHb).
Example fp_closed:List.forallb(Qah.entry_ok(strlit "frame_mem_ptr")YdHc)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_fp:keeps_key(strlit "frame_mem_ptr")YdHc Yge=true.
Proof. vm_compute;reflexivity. Qed.
 
Import Qmi QDN.
 


Example frame_start_sp:excludes_site YCT neutral(Yh guestFn_frame_start)=true/\check_live false(Yh guestFn_frame_start)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdHd:Yqc(Yh guestFn_frame_start).
Proof. intros k In;cbn[YIe List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Theorem marked_start_child_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdBW Rr fs_ok)root(start s t:state 64 F)msg kind ret base oev ocont rec0 ev0 m48 m56:
code start=Yi ->Ypk root=true ->decls_good YnU root=true ->YtJ YnU start ->
YKy start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_start_child)s ->
mapped s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")kind ->kind<>n2w 0 ->Ybh s ->
YiP s YfD ->Ya s(strlit "child_mark")m48 ->Ya s(strlit "child_mem_mark")m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->
Yv8 s base oev ocont rec0 ev0 ->Yd7(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->YXj p=true ->excludes_site YCT neutral p=true ->check_live false p=true ->Yqc p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yd7(w2n rec)(globals w) ->Y5Z p w) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->
w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),w2n child+280<=w2n rec0/\Yv8 t base oev ocont rec child/\Yd7(w2n rec)(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp&Dp&Xp&Lp&Fa&Da&Xa&La).
destruct frame_start_fragment as(Fs&Ds&Xs&Xmp).
assert(GlR:forall p w,reached root start p w ->YtJ YnU w)
by(intros p w P;exact(proj1(YcM2 YnU guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YKy w).
{ intros p w P;destruct Es as(x&Gx&Sx);destruct(YdB3 root start p w _ _ P Gx)as(y&Gy&Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&endst& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(s0:=st)in Body end.
destruct(Ydq Yge _ s0 endst ret
(fun a b x Bad=>Yio Yge eq_refl a b _ Bad)Body)as(u&Prefix&Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::YfD) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn[YfD List.map List.In]in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals u)?key]=>rewrite(Ybk key Yge eq_refl _ _ _ Prefix Logic.I)end;
unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:Ya u(strlit "cm")msg/\Ya u(strlit "kind")kind).
{ split;unfold Ya;rewrite Keep_u by(cbn;auto);assumption. }
destruct(YLZ _ _ _ _ _ _ _ Guard)as(G&Skip).
assert(Rs0:reached root start(Seq Yge(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(Yh guestFn_start_child)s(Seq Yge(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start Yge s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq Yge(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr Yge s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Skip.
destruct(Yql _ _ _ _ _ _ Skip)as(args&pc&ls&sh&value&opened&A&L&Call&Rest).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call)as Normal.
assert(Ru:exists q,reached root start(Seq q YmC)u/\reached(Yh guestFn_start_child)s(Seq q YmC)u/\Rr(Seq q YmC)u/\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcQp g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcQp g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcQp g q _ _ _ eq_refl Guard))end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo&Ru&RuL&RuR&Nq).
assert(Rentry:reached root start YmC(set_locals(locals u)opened))
by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr YmC(set_locals(locals u)opened))
by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn[eval extra.OPT_MMAP]in A;rewrite(proj1 U),(proj2 U)in A;injection A as<-.
assert(Mu:mapped u)by exact(YQ _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),Yadf in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st)in Call end.
 
assert(P0:Yv8 s0 base oev ocont rec0 ev0)by exact(YJq s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:Yd7(w2n rec0)(globals s0))by(unfold s0;cbn[set_locals globals];exact Order).
assert(C1:code s0=Yi)by(unfold s0;cbn[set_locals code];exact C).
destruct(YdBT Yge s0 s0 u Yge None base oev ocont rec0 ev0 C1(Y1G root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0
(ResF Yge s0 rec0 RrP Fp Xp Lp YdBb(proj1(proj2 P0))O0)Prefix)as(Pu&_).
pose proof(YYC Yge s0 u(w2n rec0)None C1 Xp Lp YdBb O0 Prefix I)as Su.
 
assert(Om0:Yd7(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn[set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(YYC Yge s0 u(w2n msg)None C1 Xp Lp YdBb Om0 Prefix I)as(fp&sp&Fpu&Spu&Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))
by exact(Yap(strlit "frame_mem_ptr")YdHc fp_closed(Yge,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn[set_var set_locals globals]in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(Yj u msg 120)as[len]eqn:Len;destruct(Yj u msg 40)as[gas]eqn:Gas;destruct(Yj u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' &sp' &Fg&Sg&O');rewrite Fpu in Fg;injection Fg as<-;rewrite Spu in Sg;injection Sg as<-.
assert(K:Ya frame(strlit "kind")kind/\Ya frame(strlit "msg")msg)by(split;unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) ||change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU&_).
pose proof(YGi frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:Ybh frame).
{ destruct Ew as(w&Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(Yap(strlit "evm_empty")YdBd empty_closed(Yge,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(YdHZ frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu))
(YJq u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)
Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)
as(child&rec& -> &Gap&Below&Record&Evt&Rt&N0&N8&N16&Tail&B0&B8).
destruct(Ybpd frame opened _(proj1 Mu)Call)as(_& (rec' &Rc&So)).
rewrite Rt in Rc;injection Rc as<-.
 
set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=Yi).
{ change(code opened=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(YQ _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:YiP entry(strlit "csnap"::YfD)).
{ intros k[<-|In].
- pose proof(YbFQ(strlit "csnap")Yge eq_refl s0 u None Prefix Logic.I)as Shape.
unfold YIQ,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w&W);exists w;unfold Ya;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)
as(entry2&final&out&At2r&Me2&Ge2&F48&F56&F0&Upper&Body2&End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,YJ4 rec0 ev0 a \/w2n rec0<=w2n a ->~Qmi.YIK rec a).
{ intros a Where(off&Off& ->).
unfold YJ4,YcLc in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(YcLd opened base rec0 ev0(YdBN opened base rec0 ev0 Tail))as(Bt&_).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(YdBP opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(YdBN opened base rec0 ev0 Tail)as Fc.
rewrite(YcLg opened base rec0 ev0 k Fc ltac:(lia));destruct(YcLe opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(YcLd opened base rec0 ev0 Fc);lia. }
assert(P2:Yv8 entry2 base oev ocont rec child).
{ split;[rewrite Ge2;exact Evt|split;[rewrite Ge2;exact Rt|split]].
- apply(marked_link entry2 base rec child ev0 rec0 kind m48 m56 Below Record).
+rewrite F0 by auto;exact N0.
+rewrite F0 by auto;exact N8.
+rewrite F0 by auto;exact N16.
+exact Nz.
+apply F48;unfold Ya;change(FLOOKUP(locals u)(strlit "child_mark")=Some(ValWord m48));rewrite Keep_u by(cbn;tauto);exact M48.
+apply F56;unfold Ya;change(FLOOKUP(locals u)(strlit "child_mem_mark")=Some(ValWord m56));rewrite Keep_u by(cbn;tauto);exact M56.
+exact L1.
+exact L2.
+exact L3.
+lia.
+exact Tail2.
- split;unfold Yj;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF&LvF).
destruct(YdBT(Yh guestFn_frame_start)entry2 entry2 final(Yh guestFn_frame_start)_ base oev ocont rec child(proj1 Me2)
(Y1G root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2
(ResF _ entry2 rec At2r Fs XsF LvF YdHd ltac:(rewrite Ge2;exact Rt)ltac:(rewrite Ge2;exact So))Body2)as(Pf&_).
pose proof(YYC YmC entry endst(w2n rec)_ Ce Xa La YdBc So Rest I)as Send.
injection End2 as Mend Gend.
exists child,rec;split;[lia|split;[|exact Send]].
exact(YJq endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl
(YJq final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End QD3.

Module QB3.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP Qpr Qa3 QkY Qgu QQ QbZ Qmp QcZ Qd9 Qah Qce Qag QJ Qaf QbX QAm Qwg Qyl.
Import Qaa Qbu Qap Quh QlI Qdv QoO Qox QqJ Qyq QDM Qmr Qda Qnc QbF Qkh QrR Qcs Qr4 QkS Qax QAD QEB QDN QER Qgp QD3 QcA QvU Qdt QcH ProtectedGlobal QAH Qay.
Import Parameters.
Import alignment.
Lemma YdHe {F} name sh e p(s t:state 64 F)value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Lemma YdHf {F}(s:state 64 F)x v k w:Ya s k w ->x<>k ->Ya(set_var x v s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];intros H N;rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|exact H]. Qed.
Lemma YdHg {F}(s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Lemma YdHh:FLOOKUP Yi(strlit "frame_mem_release")=
Some([(strlit "m",One)],(Yh guestFn_frame_mem_release,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdHi {F} pc ls rt(s t:state 64 F)m v:
lookup_code Yi(strlit "frame_mem_release")[ValWord m]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s|+ (strlit "frame_mem_ptr",ValWord m) /\memory t=memory s.
Proof.
unfold lookup_code;rewrite YdHh;destruct(_&&_)%bool;[intros[= <- <- <-]E|discriminate].
unfold Yh in E;cbn[guestFn_frame_mem_release body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E.
match type of E with context[eval ?entry ?ex]=>assert(V:eval entry ex=Some(ValWord m))by(change(FLOOKUP(FEMPTY|+ (strlit "m",ValWord m))(strlit "m")=Some(ValWord m));rewrite FLOOKUP_UPDATE;reflexivity);rewrite V in E end.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_);[injection E as<- <-;auto|discriminate E].
Qed.
Fixpoint strip_decs(n:nat)(p:prog 64):prog 64:=match n,p with S n,Dec _ _ _ b=>strip_decs n b|_,_=>p end.
Definition YdHj:=strip_decs 11(Yh guestFn_finish_child).
Definition YtH:=match YdHj with Seq a _=>a|_=>panLang.Skip end.
Definition YwJ:=match YdHj with Seq _(Seq _(Seq _(Seq d _)))=>d|_=>panLang.Skip end.
Definition YG7:=match YdHj with Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ g)))))=>g|_=>panLang.Skip end.
Definition ld(k:N):exp 64:=panLang.Load One(increment(strlit "rec")(n2w k)).
Example finish_body_shape:Yh guestFn_finish_child=
Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev"))
(Dec(strlit "parent")One(ld 0)(Dec(strlit "kind")One(ld 16)(Dec(strlit "msg")One(ld 40)
(Dec(strlit "new_account_charged")One(ld 64)(Dec(strlit "child_mark")One(ld 48)(Dec(strlit "child_mem_mark")One(ld 56)
(Dec(strlit "out_start")One(ld 72)(Dec(strlit "out_size")One(ld 80)(Dec(strlit "contract_address")One(ld 88)
(Seq YtH(Seq Y2Q(Seq YVZ(Seq YwJ
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YG7)))))))))))))))).
Proof. vm_compute;reflexivity. Qed.
Example finish_fragments:
YXj YtH=true/\decls_good YnU YtH=true/\excludes_site mark_store neutral YtH=true/\
no_return YtH=true/\keeps_local(strlit "rec")YtH=true/\keeps_local(strlit "parent")YtH=true/\
keeps_local(strlit "child_mark")YtH=true/\keeps_local(strlit "child_mem_mark")YtH=true/\
YXj YwJ=true/\decls_good YnU YwJ=true/\excludes_site mark_store neutral YwJ=true/\
no_return YwJ=true/\keeps_local(strlit "child_mark")YwJ=true/\keeps_local(strlit "child_mem_mark")YwJ=true/\
YXj YG7=true/\decls_good YnU YG7=true/\excludes_site mark_store neutral YG7=true/\
YG7=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YtH YwJ YG7 YdHj strip_decs ld Y2Q YVZ.
Ltac hw:=repeat first[exact(YdHg _ _ _)|(apply YdHf;[|discriminate])].
Lemma YdHk {F}(w:state 64 F)rec k v c:Ya w(strlit "rec")rec ->eval w(ld k)=Some v ->Yj w rec k=panSem.Word c ->v=ValWord c.
Proof.
intros H E G;destruct(YXB _ _ _ _(Ybd _ _ _(n2w k)H)E)as(x& -> &M).
change(Yj w rec k=panSem.Word x)in M;rewrite G in M;injection M as ->;reflexivity.
Qed.
 


Import Qmi Qmr Qkh QkS.
Example finish_sp:excludes_site YCT neutral YtH=true/\check_live false YtH=true/\
excludes_site YCT neutral YwJ=true/\check_live false YwJ=true/\
excludes_site YCT neutral YG7=true/\check_live false YG7=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdHl:Yqc YtH.
Proof. intros k In;cbn[YIe List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YdHm:Yqc YwJ.
Proof. intros k In;cbn[YIe List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YdHn:Yqc YG7.
Proof. intros k In;cbn[YIe List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdHe _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdBW Rr fs_ok)root(start s t:state 64 F)base oev ocont rec ev ret:
code start=Yi ->Ypk root=true ->decls_good YnU root=true ->YtJ YnU start ->
YKy start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_finish_child)s ->mapped s ->
Yv8 s base oev ocont rec ev ->rec<>base ->Yd7(w2n rec)(globals s) ->
(forall p w rec,Rr p w ->YXj p=true ->excludes_site YCT neutral p=true ->check_live false p=true ->Yqc p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yd7(w2n rec)(globals w) ->Y5Z p w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists prev parent,Yv8 t base oev ocont prev parent/\Yd7(w2n prev)(globals t) /\w2n ev+280<=w2n prev.
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp&SLp&SXq&SLq&SXt&SLt).
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
assert(GlR:forall p w,reached root start p w ->YtJ YnU w)
by(intros p w P;exact(proj1(YcM2 YnU guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YKy w).
{ intros p w P;destruct Es as(x&Gx&Sx);pose proof(YdB3 root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y&Gy&Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev&Cc&Chain&O0&O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YdHk st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YdHk st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(YdHk st rec0 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YdHk st rec0 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,Yv8 u11 base oev ocont prev parent/\Yd7(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev).
{ destruct Final as(pr&pa&Pl&Ord&Rest);exists pr,pa;rewrite Gend.
split;[exact(YJq _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq YtH(Seq Y2Q(Seq YVZ(Seq YwJ
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YG7))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq YtH(Seq Y2Q(Seq YVZ(Seq YwJ
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YG7))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:Yd7(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=Yi)by exact C.
assert(Pw:Yv8 w base oev ocont rec0 ev0)by exact(YJq s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:Ya w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:Ya w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->YJ4 rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YJ4,YcLc;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(YtH,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YtH,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y2Q,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y2Q,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YVZ,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YVZ,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(YwJ,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YwJ,a)Nq _ _ Bad x eq_refl)).
 
pose proof(Ydq YtH _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1&A1&E12).
assert(Rpre:reached root start YtH w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr YtH w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YdBT YtH w w y1 YtH None base oev ocont rec0 ev0 Cw(Y1G root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw
(ResF YtH w rec0 RrPre Fp SXp SLp YdHl(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1&Keep1).
assert(Lk:forall key,keeps_local key YtH=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(YeG key(YtH,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:Yj y1 rec0 0=panSem.Word parent)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yj y1 rec0 16=panSem.Word kind)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:Yj y1 rec0 48=panSem.Word m48)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:Yj y1 rec0 56=panSem.Word m56)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
 
pose proof(Ydq Y2Q _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2&A2&E13).
pose proof(Ydq YVZ _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3&A3&E14).
destruct(YdBU y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)
as(prev' &m48' &m56' &P3&Gap' &G48' &G56' &L1' &L2' &L3' &Mem3).
rewrite G48 in G48';injection G48' as<-;rewrite G56 in G56';injection G56' as<-.
assert(Ry3:reached root start(Seq YwJ(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YG7)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(YcLX _ _ _ _ A2)as Hd17;destruct Hd17 as(e2&_&Y2);pose proof(YcLX _ _ _ _ A3)as Hd18;destruct Hd18 as(e3&_&Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:Yd7(w2n prev')(globals y3)).
{ destruct(YYC YtH w y1(w2n rec0)None Cw SXp SLp YdHl ZOw A1 I)as(zfp&zsp&ZF1&ZS1&ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq YwJ(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YG7)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
 
pose proof(Ydq YwJ _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4&A4&E15).
assert(Rpost:reached root start YwJ y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr YwJ y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YdBT YwJ y3 y3 y4 YwJ None base oev ocont prev' parent(YP _ _ C0 _ _ Rpost)(Y1G root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3
(ResF YwJ y3 prev' RrPost Fq SXq SLq YdHm(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4&_).
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeG _(YwJ,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeG _(YwJ,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YG7))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(YP _ _ C0 _ _ Ry4)as Cy4.
 
pose proof E15 as E15'.
pose proof(Yql _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1&pc1&ls1&sh1&val1&z1&Ar1&Lr1&Cr1&E16).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as<-.
rewrite Cy4 in Lr1;pose proof(YaCu pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1&Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YG7)y5)
by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(YP _ _ C0 _ _ Ry5)as Cy5.
 
pose proof E16 as E16'.
pose proof(Yql _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2&pc2&ls2&sh2&val2&z2&Ar2&Lr2&Cr2&E17).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as<-.
rewrite Cy5 in Lr2;pose proof(YdHi pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2&Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start YG7 y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr YG7 y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:Yd7(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:Yv8 y6 base oev ocont prev' parent).
{ apply(YdBQ y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn[set_locals memory];rewrite Mz2,Y5;cbn[set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
 
pose proof(YdBT YG7 y6 y6 _ YG7 _ base oev ocont prev' parent(YP _ _ C0 _ _ Ry6)(Y1G root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6
(ResF YG7 y6 prev' RrY6 Ft SXt SLt YdHn(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend&_).
rewrite Tail in E17.
pose proof(Yql _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3&pc3&ls3&sh3&val3&z3&Ar3&Lr3&Cr3&E18).
pose proof(YP _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as<-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(YvW _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _<-|discriminate E18].
exists prev',parent;split;[|split;[|exact Gap']].
- refine(YJq _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn[globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
Qed.
End QB3.

Module RunInv.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qrg Qbu Qbl QqS Qao.
Open Scope N_scope.
 
Definition is_leaf(p:prog 64):bool:=match p with Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|panLang.Call _ _ _|DecCall _ _ _ _ _=>false|_=>true end.
Section RunInv.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Hypothesis Pmg:forall s t,memory t=memory s ->globals t=globals s ->P s ->P t.
Hypothesis Leaf:forall q u r t,reached_av W root start q u ->is_leaf q=true ->P u ->evaluate(q,u)=(r,t) ->P t.
Hypothesis GlobalRet:forall o f args s name h,reached_av W root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->P u ->P t.
Hypothesis Fam:forall p s f args b ls rt o z,reached_av W root start p s ->W f=true ->YN p f args ->
entry_call s f args b ls rt ->P s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->P z.






End RunInv.
End RunInv.

Module QsU.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qmd Qbl Qtb Qadt QXn QOU Qrc.
 
Definition YdHo:=[strlit "charge_with_memory";strlit "op_mcopy";strlit "copy_from_buffer";strlit "op_call";strlit "op_callcode";strlit "op_create";strlit "op_create2";strlit "op_delegatecall";strlit "op_extcodecopy";strlit "op_keccak";strlit "op_log";strlit "op_return";strlit "op_returndatacopy";strlit "op_revert";strlit "op_staticcall"].
Definition YdHp:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "extend_memory")))
(grow_preparation 15(List.flat_map(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>source_callees b|None=>[]end)YdHo)).
Definition YdHq:=Ydr YdHp.
Lemma YdHr:forallb(YaG YPh YdHq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint quote_path2(active:bool)(p:prog 64):bool:=
if excludes_site YPh YdHq p then true else negb(YPh p) &&
match p with
|Seq a b=>framed Y7Y a&&quote_path2 active a&&quote_path2 active b
|If _ a b=>quote_path2 active a&&quote_path2 active b
|Dec k _ _ b=>negb(bool_decide(k=Y7Y)) &&quote_path2 active b
|DecCall k _ f _ b=>YdHq f&&
(if bool_decide(k=Y7Y)then(bool_decide(f=strlit "extend_memory_cost2")||bool_decide(f=strlit "extend_memory_cost1")) &&quote_path2 true b else quote_path2 active b)
|panLang.Call(Some(None,None))f[RField i(Var Local k)]=>active&&bool_decide(f=strlit "extend_memory") &&(i=?1) &&bool_decide(k=Y7Y)
|_=>false end.
Example cm_quote_sites:forallb(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>quote_path2 false b|None=>false end)YdHo=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdHs {F}(s u:state 64 F)args b ls rt rv:
code s=Yi ->QJ.entry_call s(strlit "extend_memory_cost1")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
YdHI true(set_var Y7Y rv(set_locals(locals s)u)).
Proof.
intros C(vs&_&L&_)Run _.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YdHA(set_locals ls(dec_clock s))u _ C Run)as(f&d& -> &Bound);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
Qed.


Theorem YdHt {F} p:forall active,quote_path2 active p=true ->forall(s t:state 64 F),
code s=Yi ->YdHI active s ->reached p s Yc9 t ->YdHJ t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path2]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site YPh YdHq p)eqn:Free end;
try solve[exfalso;pose proof(YaT _ _ YdHr _ _ _ _ C Free At)as Bad;assert(Mark:YPh Yc9=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(q&u&Step&More)];
try solve[subst;assert(Mark:YPh Yc9=true)by reflexivity;congruence];
assert(Cu:code u=Yi)by exact(Yfb _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply YdGM in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(YdHK active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L]R];inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu| |exact More]. apply(YdHK active start0);[eapply Ybk;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn]Id]K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(YdHM start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ YdHr _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(YaT _ _ YdHr _ _ _ _ Cu Clean More)as Bad;assert(Mark:YPh Yc9=true)by reflexivity;congruence;discriminate.
+destruct(bool_decide(_=Y7Y))eqn:Key in Rest.
*apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply orb_true_iff in Fn;eapply IHp;[exact Ok|exact Cu| |exact More].
destruct Fn as[Fn|Fn];apply bool_decide_spec in Fn;subst;[eapply YdHL|eapply YdHs];eassumption.
*eapply IHp;[exact Rest|exact Cu| |exact More]. apply(YdHK active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
 
Corollary YdHu {F} f ps b sh(s t:state 64 F):In f YdHo ->FLOOKUP Yi f=Some(ps,(b,sh)) ->code s=Yi ->
reached b s Yc9 t ->YdHJ t.
Proof.
intros In Fn C R;pose proof cm_quote_sites as Q;apply List.forallb_forall with(x:=f)in Q;[|exact In].
cbn beta in Q;rewrite Fn in Q.
eapply(YdHt _ false Q);[exact C|intros Bad;discriminate Bad|exact R].
Qed.
 
Lemma YdHv(mem len cap fp sp d:word 64):w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
w2n len<=w2n cap ->w2n d<274877906944 ->w2n len+w2n d<1099511627776/\w2n cap<1099511627776.
Proof. intros;change scratchEnd with 2965299200 in*;lia. Qed.
End QsU.

Module Qadw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Definition YdHw:prog 64:=match Yh guestFn_extend_memory_cost1 with
|DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ p))))))))=>p
|_=>panLang.Skip end.
Lemma YdHx {F}(s t:state 64 F)before after fee delta:
code s=Yi ->Ya s(strlit "before")before ->Ya s(strlit "after")after ->
evaluate(YdHw,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>YjY ->w2n after<=w2n before+w2n delta.
Proof.
intros C B A Run Fin.
unfold YdHw,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(if w2n before<? w2n after then n2w 0 else n2w 1))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(_<? _);reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail;destruct(N.ltb_spec(w2n before)(w2n after))as[L|L];[|lia].
quote_bind Tail C Args Look Child Next.
lazymatch type of Tail with evaluate(_,?st)=_=>let H:=fresh in assert(H:code st=Yi)by assumption;quote_bind Tail H Args2 Look2 Child2 Next2 end.
destruct(YdH7 _ _ _ _ _ _ Tail)as[Max|(_&Last)].
{ injection Max as<- <-;contradiction. }
apply YtR in Last.
assert(Keep:Ya mid0(strlit "after")after/\Ya mid0(strlit "before")before).
{ unfold mid0,mid,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keep as[Af Be].
lazymatch type of Last with eval _(panLang.RStruct[?cost;_])=_=>remember cost as fe in Last;cbn[eval extra.OPT_MMAP]in Last;
rewrite Af,Be in Last;destruct(eval mid0 fe)as[costval|]in Last;[|discriminate Last]end.
injection Last as _ Eq;subst delta;rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qadw.

Module Qr1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qe5 Qrc Qa61.
Local Opaque Yi evaluate.
Lemma Y9T {F}(s t:state 64 F)x y out:
Ya s(strlit "a")x ->Ya s(strlit "b")y ->
evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->out<>ValWord YjY ->
exists sum,out=ValWord sum/\w2n sum=w2n x+w2n y.
Proof.
intros X Y E Fin;destruct(returned_decl _ _ _ _ _ _ _ E)as(sum&u&Val&Run&_).
destruct(YAX _ _ _ _ Val)as(a&b&V&U& ->).
change(FLOOKUP(locals s) (strlit "a")=Some(ValWord a))in V;rewrite X in V;injection V as<-.
change(FLOOKUP(locals s)(strlit "b")=Some(ValWord b))in U;rewrite Y in U;injection U as<-.
set(st:=set_var(strlit "s") (ValWord(x+y)%w)s)in*.
assert(A:Ya st(strlit "a")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:Ya st(strlit "s") (x+y)%w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval st(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=
Some(ValWord(if w2n(x+y)%w<? w2n x then n2w 1 else n2w 0)))by
(cbn[eval];rewrite S,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as branch;destruct(N.ltb_spec(w2n(x+y)%w) (w2n x)).
- change(Some(ValWord(n2w 18446744073709551615))=Some out)in branch;injection branch as<-.
contradiction.
- change(evaluate(panLang.Return(Var Local(strlit "s")),st)=(Some(panSem.Return out),u))in branch.
apply YtR in branch;change(FLOOKUP(locals st) (strlit "s")=Some out)in branch;rewrite S in branch;injection branch as<-;exists(x+y)%w;split;[reflexivity|].
unfold word_add in*;rewrite w2n_n2w in*;pose proof(w2n_lt x)as Xb;pose proof(w2n_lt y)as Yb.
destruct(N.lt_ge_cases(w2n x+w2n y)(dimword 64))as[Fit|Over];[now apply N.mod_small|].
assert(W:(w2n x+w2n y)mod dimword 64=w2n x+w2n y-dimword 64).
{ replace(w2n x+w2n y)with((w2n x+w2n y-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by lia;apply N.mod_small;lia. }
lia.
Qed.
End Qr1.

Module Qadx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qadw Qr1.
Lemma YdHy {F}(s t:state 64 F)x z:
code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
z<>YjY ->w2n z mod 32=0.
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem&u&Read&Tail&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as<-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:Ya st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as<-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia);exact Z.
- destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(vs&pc&ls&sh&val&mid&last&Args&L&Body&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply YtR in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(Y9T en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w&Eq&Exact)end.
injection Eq as<-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod(w2n x)32 ltac:(discriminate))as Parts;fold r in Parts.
replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate.
Qed.
End Qadx.

Module Qady.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qadx Qrc.
Local Opaque Yi evaluate.
Lemma YdHz {F}(s mid:state 64 F)vs pc ls rt val:
code s=Yi ->lookup_code(code s)(strlit "ceil32")vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
forall z,val=ValWord z ->z<>YjY ->w2n z mod 32=0.
Proof.
intros C L Body z ->Fin.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool eqn:Test in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Test as[_ Types];apply bool_decide_spec in Types.
inversion Types as[|? arg ? rest Shape More];subst;inversion More;subst.
destruct arg as[[x]| |];try discriminate Shape.
lazymatch type of Body with evaluate(_,?en)=_=>exact(YdHy en mid x z C eq_refl Body Fin)end.
Qed.
Theorem YdI0 {F}(s t:state 64 F)rv:
code s=Yi ->evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->exists fee delta:word 64,rv=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta mod 32=0.
Proof.
intros C Run;unfold Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
Ltac step_quote H:=lazymatch type of H with evaluate(DecCall _ _ _ _ _,?s)=_=>let G:=fresh "G" in assert(G:code s=Yi)by assumption;
let A:=fresh in let L:=fresh in let B:=fresh in let T:=fresh in quote_bind H G A L B T end.
step_quote Run;quote_zero Run.
step_quote Run;step_quote Run;step_quote Run;quote_zero Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(curval&curout&Read&Tail&_);clear Run;rename Tail into Run.
lazymatch type of Run with evaluate(_,?st)=_=>let en:=fresh in set(en:=st)in Run;assert(code en=Yi)by assumption end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(C1:code st=Yi)by assumption end.
quote_bind Run C1 ArgsB LookB CallB TailB.
lazymatch type of Run with evaluate(_,?st)=_=>assert(C2:code st=Yi)by assumption end.
quote_bind Run C2 ArgsA LookA CallA TailA;quote_zero Run.
lazymatch goal with H:eval ?st(Cmp NotLower ?x ?y)=_|- _=>destruct(YdH8 st x y H)as(before&after&Bef&Aft&Lt)end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode:code st=Yi)by assumption end.
quote_bind Run CostCode Args Look Cost Tail.
cbn[extra.OPT_MMAP]in Args;rewrite Aft in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memory_gas_cost")=Some([(strlit "size",One)],(Yh guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite CostCode,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode2:code st=Yi)by assumption end.
quote_bind Run CostCode2 Args2 Look2 Cost2 Tail2.
quote_zero Run.
lazymatch type of Cost with evaluate(_,?en)=(Some(panSem.Return ?ca),_)=>assert(Finite:ca<>ValWord YjY)by(
intro Same;subst ca;match goal with H:eval ?st(Cmp Equal _ _)=Some(ValWord(n2w 0)) |- _=>unfold st in H;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;try discriminate H;
match type of H with context[FLOOKUP(locals ?mid)_]=>unfold mid in H;cbn[set_var set_locals locals]in H;rewrite FLOOKUP_UPDATE in H;discriminate H end end);
pose proof(YdH5 en _ after _ CostCode eq_refl Cost Finite)as Bound end.
apply YtR in Run.
lazymatch type of Run with eval ?st _=_=>set(last:=st)in Run end.
assert(Bindings:eval last(Var Local(strlit "after"))=Some(ValWord after) /\ eval last(Var Local(strlit "before"))=Some(ValWord before)).
{ unfold last,mid6,mid5;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn[eval]in Aft,Bef;split;assumption. }
destruct Bindings as[Af Be].
lazymatch type of Run with eval _(panLang.RStruct[?fee;?delta])=_=>remember fee as fe in Run;cbn[eval extra.OPT_MMAP]in Run;
cbn[eval]in Af,Be;rewrite Af,Be in Run;destruct(eval last fe)as[[[f]| |]|]eqn:FE;try discriminate Run;
try(subst fe;cbn[eval extra.OPT_MMAP]in FE;repeat match type of FE with context[FLOOKUP ?m ?k]=>destruct(FLOOKUP m k)as[[[?]| |]|]end;discriminate FE)end.
injection Run as<-;exists f,(after-before)%w;split;[reflexivity|].
assert(Nonsat:forall w:word 64,w2n w<=w2n after ->w<>YjY).
{ intros w Wle ->;change(18446744073709551615<=w2n after)in Wle;lia. }
assert(BA:w2n before mod 32=0).
{ eapply(YdHz _ _ _ _ _ _ _ C1 LookB CallB before);[|apply Nonsat;lia].
cbn[eval]in Bef;unfold mid4,mid3 in Bef;cbn[set_var set_locals locals]in Bef;rewrite !FLOOKUP_UPDATE in Bef;injection Bef as BeforeEq;exact BeforeEq. }
assert(AA:w2n after mod 32=0).
{ eapply(YdHz _ _ _ _ _ _ _ C2 LookA CallA after);[|apply Nonsat;lia].
cbn[eval]in Aft;unfold mid4 in Aft;cbn[set_var set_locals locals]in Aft;rewrite FLOOKUP_UPDATE in Aft;injection Aft as AfterEq;exact AfterEq. }
rewrite word_sub_w2n by(apply WORD_LS;lia).
pose proof(N.div_mod(w2n before)32 ltac:(discriminate));pose proof(N.div_mod(w2n after)32 ltac:(discriminate)).
replace(w2n after-w2n before)with((w2n after/32-w2n before/32)*32)by lia;apply N.mod_mul;discriminate.
Qed.
End Qady.

Module Qadz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc QaB QaG QaK Qadt Qady.
 
Definition YdI1(v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<274877906944/\w2n delta mod 32=0.
Lemma YdI2 {F}(s t:state 64 F)k sh es p rv:
code s=Yi ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->
exists f d(mid last:state 64 F),w2n d<137438953472/\w2n d mod 32=0/\code mid=Yi/\locals mid=locals s|+ (k,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(p,mid)=(Some(panSem.Return rv),last).
Proof.
intros C Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Ce:code en=Yi)by exact C end.
destruct(YdHA _ _ _ Ce Body)as(f&d& -> &Bound).
destruct(YdI0 _ _ _ Ce Body)as(f' &d' &Eq&Ald);injection Eq as<- <-.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end;repeat split;try assumption.
change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Body);exact C.
Qed.
Theorem YdI3 {F}(s t:state 64 F)rv:code s=Yi ->
evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return rv),t) ->YdI1 rv.
Proof.
intros C Run;destruct(YdI2 _ _ _ _ _ _ _ C Run)as(a&x&m&u&X&AX&Cm&Lm&Tail).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
apply YdH7 in Tail as[Early|(_&Tail)].
{ change(FLOOKUP(locals m)(strlit "a")=Some rv)in Early;rewrite A in Early;injection Early as<-;exists a,x;split;[reflexivity|split;[lia|exact AX]]. }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(saved&q&Read&B&_).
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaD store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cm).
destruct(YdI2 _ _ _ _ _ _ _ Cv After)as(b&y&m2&u2&Y&AY&Cm2&Lm2&Rest).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(YaD store _ _ _ _ eq_refl Rest)as(fin&Second&Last)end.
pose proof(proj1(Ybj _ _ _ _ First))as Lv.
pose proof(proj1(Ybj _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord b;ValWord y])).
{ rewrite Lf,Lm2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf];apply YdH7 in Last as[Early|(_&Last)].
{ change(FLOOKUP(locals fin)(strlit "b")=Some rv)in Early;rewrite Bf in Early;injection Early as<-;exists b,y;split;[reflexivity|split;[lia|exact AY]]. }
apply YtR in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Bf in Last.
change(Some(panSem.RStruct[ValWord(a+(b+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some rv)in Last.
rewrite !(proj1 WORD_ADD_0)in Last;injection Last as<-;exists(a+b)%w,(x+y)%w;split;[reflexivity|].
assert(W:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite W;split;[lia|rewrite N.Div0.add_mod,AX,AY;reflexivity].
Qed.
End Qadz.

Module Qum.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qmd Qbl Qtb Qadt QXn QOU Qrc QsU Qadz Qady.
 
Definition YdI4 {F}(active:bool)(s:state 64 F):=active=true ->
exists fee d,FLOOKUP(locals s)Y7Y=Some(panSem.RStruct[ValWord fee;ValWord d]) /\w2n d<274877906944/\w2n d mod 32=0.
Definition YdI5 {F}(s:state 64 F):=exists d,Ya s(strlit "expand_by")d/\w2n d<274877906944/\w2n d mod 32=0.
Lemma YdI6 {F}active(s t:state 64 F):
FLOOKUP(locals t)Y7Y=FLOOKUP(locals s)Y7Y ->YdI4 active s ->YdI4 active t.
Proof. intros E H On;destruct(H On)as(f&d&Pair&Bound);exists f,d;rewrite E;exact(conj Pair Bound). Qed.
Lemma YdI7 {F}(s u:state 64 F)args b ls rt rv:
code s=Yi ->QJ.entry_call s(strlit "extend_memory_cost2")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
YdI4 true(set_var Y7Y rv(set_locals(locals s)u)).
Proof.
intros C(vs&_&L&_)Run _.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YdI3(set_locals ls(dec_clock s))u _ C Run)as(f&d& -> &Bound&Al);exists f,d;
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Bound Al)].
Qed.
Lemma YdI8 {F}(s u:state 64 F)args b ls rt rv:
code s=Yi ->QJ.entry_call s(strlit "extend_memory_cost1")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
YdI4 true(set_var Y7Y rv(set_locals(locals s)u)).
Proof.
intros C(vs&_&L&_)Run _.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YdHA(set_locals ls(dec_clock s))u _ C Run)as(f&d& -> &Bound).
destruct(YdI0(set_locals ls(dec_clock s))u _ C Run)as(f' &d' &Eq&Al);injection Eq as<- <-.
exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[lia|exact Al]].
Qed.
Lemma YdI9 {F}(s t:state 64 F)b ls rt:code s=Yi ->YdI4 true s ->
QJ.entry_call s(strlit "extend_memory")[Y1E]b ls rt ->
reached b(set_locals ls(dec_clock s))Yc9 t ->YdI5 t.
Proof.
intros C T(vs&Args&L&_)At;destruct(T eq_refl)as(f&d&P&Bound&Al).
cbn[Y1E extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of At with reached _ ?en _ _=>rewrite<-(YdHH en t C At)end;exists d;split;[reflexivity|exact(conj Bound Al)].
Qed.
Local Opaque YPh excludes_site Yc9.
Theorem YdIA {F} p:forall active,quote_path2 active p=true ->forall(s t:state 64 F),
code s=Yi ->YdI4 active s ->reached p s Yc9 t ->YdI5 t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path2]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site YPh YdHq p)eqn:Free end;
try solve[exfalso;pose proof(YaT _ _ YdHr _ _ _ _ C Free At)as Bad;assert(Mark:YPh Yc9=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(q&u&Step&More)];
try solve[subst;assert(Mark:YPh Yc9=true)by reflexivity;congruence];
assert(Cu:code u=Yi)by exact(Yfb _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply YdGM in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(YdI6 active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L]R];inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu| |exact More]. apply(YdI6 active start0);[eapply Ybk;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn]Id]K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(YdI9 start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ YdHr _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(YaT _ _ YdHr _ _ _ _ Cu Clean More)as Bad;assert(Mark:YPh Yc9=true)by reflexivity;congruence;discriminate.
+destruct(bool_decide(_=Y7Y))eqn:Key in Rest.
*apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply orb_true_iff in Fn;eapply IHp;[exact Ok|exact Cu| |exact More].
destruct Fn as[Fn|Fn];apply bool_decide_spec in Fn;subst;[eapply YdI7|eapply YdI8];eassumption.
*eapply IHp;[exact Rest|exact Cu| |exact More]. apply(YdI6 active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
Corollary YdIB {F} f ps b sh(s t:state 64 F):In f YdHo ->FLOOKUP Yi f=Some(ps,(b,sh)) ->code s=Yi ->
reached b s Yc9 t ->YdI5 t.
Proof.
intros In Fn C R;pose proof cm_quote_sites as Q;apply List.forallb_forall with(x:=f)in Q;[|exact In].
cbn beta in Q;rewrite Fn in Q.
eapply(YdIA _ false Q);[exact C|intros Bad;discriminate Bad|exact R].
Qed.
End Qum.

Module Qff.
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
Import QT QN QU QQ QZ QY QAH Qap QcZ QbF Quh QbX QlI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QAD Qadu Qadv.
 
Definition Ydy {F}(s:state 64 F)(ev:word 64):=exists len:word 64,Yj s ev 32=panSem.Word len/\w2n len mod 32=0.
Inductive chain_aligned {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
|al_base ev:chain_aligned s base base ev
|al_link rec ev parent prev:w2n rec+104<=w2n ev ->YH ev ->w2n ev+280<=w2n prev ->
w2n prev+104<=w2n parent ->YH parent ->
Yj s rec 0=panSem.Word parent ->Yj s rec 8=panSem.Word prev ->
Ydy s parent ->chain_aligned s base prev parent ->chain_aligned s base rec ev.
Lemma YrQ {F}(s t:state 64 F)ev:Ydy s ev ->memory t(ev+n2w 32)%w=memory s(ev+n2w 32)%w ->Ydy t ev.
Proof. intros(len&L&A)K;exists len;unfold Yj in*;rewrite K;exact(conj L A). Qed.
Lemma YdIC {F}(s t:state 64 F)base rec ev:chain_aligned s base rec ev ->
(forall a,YJ4 rec ev a ->memory t a=memory s a) ->chain_aligned t base rec ev.
Proof.
intros Ch;induction Ch as[ev|rec ev parent prev B R G1 G2 Rp P V La Tail IH];intros Keep;[constructor|].
destruct(Ytu ev R)as(Hi&_);destruct(Ytu parent Rp)as(Hp&_).
assert(Cell:forall k,k<=16 ->Yj t rec k=Yj s rec k).
{ intros k Kk;unfold Yj;apply Keep;unfold YJ4,YcLc;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(al_link t base rec ev parent prev B R G1 G2 Rp);try(rewrite Cell by lia;assumption).
- apply(YrQ s t parent La);apply Keep;left;right;
rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hp;lia);lia.
- apply IH;intros a A;apply Keep;left;right;destruct A as[[In|Far]|In];change scratchEnd with 2965299200 in*;lia.
Qed.




 
Lemma YdID {F}(t:state 64 F)child:Yj t child 32=panSem.Word(n2w 0) ->Ydy t child.
Proof. intro Z;exists(n2w 0);split;[exact Z|reflexivity]. Qed.
 
End Qff.

Module Qae0.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU QQ Qav Qae.
Import Parameters.
Import QV7.
Lemma YdIE {F}(s t:state 64 F)fp sp n rv:code s=Yi ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=scratchEnd ->Ya s(strlit "n")n ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->
rv=ValWord fp/\memory t=memory s/\globals t=globals s|+ (strlit "frame_mem_ptr",ValWord(Yab fp n)) /\
w2n fp+w2n n<=w2n(Yab fp n)<=w2n sp.
Proof.
intros C Fp Sp Order End Arg E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as<-.
apply Y2m in First;[|exact C];destruct First as(Test&Next).
destruct(YOa _ _ _ Test)as(avail&req&Diff&Narg&Enough).
destruct(Ya8X _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord req))in Narg;rewrite Arg in Narg;injection Narg as<-.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Arg in Calc.
assert(Q:qv=ValWord(Yab fp n))by(unfold Yab;rewrite align_bitwise_and;injection Calc as<-;reflexivity).
subst qv;apply Y2m in Second;[|exact C];destruct Second as(Test2&Done).
destruct(YOa _ _ _ Test2)as(z&q&High2&Qlocal&Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as<-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as<-.
apply(YavJ _ _ _ fp(Yab fp n)_)in Done;
try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(Rv&Mem&G);repeat split;try assumption;exact(YazF fp n sp Order End Enough).
Qed.
End Qae0.

Module Qae1.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU Qa5u Qa5r Qa5t.
Definition after_bitmap:=match Y0u with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ Qa65 QbF QTe QaAZ QaAb QaAc QaAd.
Theorem YdIF {F} (s t:state 64 F)e msg fp sp ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->
scratch_below t fp sp/\forall i,i<80 ->Yj t e i=Yj s e i.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybd s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(YbUu entry z len rv Map eq_refl Call)as Fit.
destruct(Y2z entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbH next u _(local_arg "jd")_ bm(Ybd next _ _(n2w 80)En)Jd Put)as(_&New&Other).
destruct(Ybj _ _ _ _ Put)as(Lu&Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia. }
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(MapU:mapped u)by exact(YQ _ _ _ _ Put(YQ _ _ _ _ Call Map:mapped next)).
split.
- assert(Ceiling:scratch_below u fp sp)by(exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia).
exact(YbUs u last fp sp ret MapU Ceiling End).
- intros i Bound;assert(Addr:w2n(e+n2w i)%w=w2n e+i)by(apply Yq;lia).
unfold Yj;change(memory last(e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(proj2(YawI u last fp e _ ret MapU Ar Eu Room ltac:(rewrite Addr;lia)End)),Other.
+change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;lia.
+intro Eq;apply(f_equal w2n)in Eq;rewrite Addr,Yq in Eq by lia;lia.
Qed.
End Qae1.

Module QbM.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU.
Definition Yad {F}(s:state 64 F)ev:=
let base:=w2n(Yaa(memory s)ev 24)in let len:=w2n(Yaa(memory s)ev 32)in
let cap:=w2n(Yaa(memory s)ev 40)in exists fp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=base/\len<=cap/\base+cap<=w2n fp.
End QbM.

Module Qae2.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU QQ Qa5s Qa64 QaAZ Qbz Qae0 Qae1 QaAd QbF QTe QbM Qae.
Import Parameters.
Theorem YdIG {F}(s t:state 64 F)e msg fm fp sp ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->Ya s(strlit "mem_mark")fm ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e<=scratchEnd ->w2n e+280<=dimword 64 ->
Yj s e 32=panSem.Word(n2w 0) ->evaluate(YavS,s)=(Some(panSem.Return ret),t) ->
Yj t e 24=panSem.Word fp/\Yj t e 32=panSem.Word(n2w 0) /\Yj t e 40=panSem.Word(n2w 1024) /\Yad t e.
Proof.
intros Mapping De Sr Mark Fp Sp Floor Ord Below Roof Bounds Zero E;pose proof(proj1 Mapping)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Call&Body&Finish).
injection A as<-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdIE en z fp sp(n2w 1024)rv C Fp Sp Ord ltac:(lia)eq_refl Call)as(-> &M&Gl&Fit&Top)end.
set(q:=Yab fp(n2w 1024))in*;change(w2n fp+1024<=w2n q)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "mem")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0&Sr0&Mk&Mp).
destruct(YcO _ _ _ _ _ _ Body)as(v&Put&T1).
destruct(Ybj _ _ _ _ Put)as[Lv Gv].
destruct(YbH entry v _(local_arg "mem_mark")_ fm(Ybd _ _ _(n2w 224)De0)Mk Put)as(_&W224&Ov).
assert(Dev:Ya v(strlit "e")e/\ Ya v(strlit "mem")fp)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev&Pv).
destruct(YcO _ _ _ _ _ _ T1)as(w&Put24&T2).
destruct(Ybj _ _ _ _ Put24)as[Lw Gw].
destruct(YbH v w _(local_arg "mem")_ fp(Ybd v _ _(n2w 24)Dev)Pv Put24)as(_&W24&Ow).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;now rewrite Lw).
destruct(YcO _ _ _ _ _ _ T2)as(y&Put40&T3).
destruct(Ybj _ _ _ _ Put40)as[Ly Gy].
destruct(YbH w y _(panLang.Const(n2w 1024))_(n2w 1024) (Ybd w _ _(n2w 40)Dew)eq_refl Put40)as(_&W40&Oy).
assert(Keys:Ya y(strlit "e")e/\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
change(evaluate(YavE,y)=(Some(panSem.Return ret),last))in T3;rewrite YavG in T3.
destruct(YavD YavF Y0u y last e msg ret DeY SrY T3)as(u&Lu&Gu&Mu&Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia).
assert(K:forall i,i=24 \/i=32 \/i=40 ->Yj u e i=Yj y e i).
{ intros i I;unfold Yj;rewrite Mu;apply Yayf;intros d j In;cbn[YavF List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as<- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros[Code Dom];rewrite Finish in Ct,Dt;change(code last=code s)in Ct;change(memaddrs last=memaddrs s)in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail)as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Ld;split;congruence. }
assert(Gu':globals u=globals s|+ (strlit "frame_mem_ptr",ValWord q))by(rewrite Gu,Gy,Gw,Gv;exact Gl).
assert(Fu:FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord q))by(rewrite Gu',FLOOKUP_UPDATE;reflexivity).
assert(Su:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gu',FLOOKUP_UPDATE;exact Sp).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact DeY).
assert(Msg:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact SrY).
destruct(YdIF u last e msg q sp ret(Map Mapping)Eu Msg Fu Su Top Below Bounds Tail)as[(lastsp&Final&_)Saved].
subst t;change(Yj last e 24=panSem.Word fp/\Yj last e 32=panSem.Word(n2w 0) /\Yj last e 40=panSem.Word(n2w 1024) /\Yad last e).
assert(B:Yj last e 24=panSem.Word fp)by(rewrite Saved,K by lia;unfold Yj;rewrite Oy by(apply DistinctSlots;lia);exact W24).
assert(L:Yj last e 32=panSem.Word(n2w 0))by(rewrite Saved,K by lia;unfold Yj;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 32)%w=panSem.Word(n2w 0));rewrite M;exact Zero).
assert(Cap:Yj last e 40=panSem.Word(n2w 1024))by(rewrite Saved,K by lia;exact W40).
split;[exact B|split;[exact L|split;[exact Cap|]]].
unfold Yad,Yaa;unfold Yj in B,L,Cap;rewrite B,L,Cap;exists q;change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord q) /\scratchStart<=w2n fp/\0<=1024/\w2n fp+1024<=w2n q);repeat split;try assumption;lia.
Qed.
End Qae2.

Module Qae3.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa64 Qa66 QbF Qa67 Qa5o Qa5n QaAa QaAd QaAZ QaAe Qae2 QbM.
Import Parameters.
Lemma fresh_frame_zero_words {F} (s z:state 64 F)base pc ls sh value:
code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->YauV z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,YWj in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
refine(Yaug 280 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room E).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YdIH {F}(s t:state 64 F)e msg sm fm fp top ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n e ->YH e ->
evaluate(YaMc,s)=(Some(panSem.Return ret),t) ->
Yj t e 24=panSem.Word fp/\Yj t e 32=panSem.Word(n2w 0) /\Yj t e 40=panSem.Word(n2w 1024) /\Yad t e.
Proof.
intros Map De Sr Sm Fm Fp Sp Floor Ord Below(Lo&Roof&Align)E.
pose proof(proj1 Map)as C;assert(Bounds:w2n e+280<=dimword 64)by(change(w2n e+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 4 ltac:(lia))as Fresh.
destruct(Y4L s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YzF in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(YyT(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yp4(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\
Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(YcO _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybj _ _ _ _ Put)as[Lx Gx].
destruct(YbH entry x _(local_arg "stack_mark")_ sm(Ybd _ _ _(n2w 208)De0)Sm0 Put)as(_&W208&Ox).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YcO _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybj _ _ _ _ Put8)as(Ly&Gy).
destruct(YbH x y _(local_arg "stk")_ stack(Ybd _ _ _(n2w 8)Ex)Sx Put8)as(_&W8&Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YcO _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybj _ _ _ _ Put232)as(Lw&Gw).
destruct(YbH y w _(panLang.Const(n2w 32))_(n2w 32) (Ybd _ _ _(n2w 232)Ey)eq_refl Put232)as(_&W232&Ow).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)
by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).

assert(Mw:mapped w)by exact(YawL _ _ _ _ Tail(YQ _ _ _ _ E Map)).
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Sp in Hi;injection Hi as<-;rewrite Gz,Fp in Low;injection Low as<-.
specialize(Cap Ord);change(w2n stack+1024<=w2n top)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
assert(Fw':FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gs,FLOOKUP_UPDATE,Gz;exact Fp).
assert(Sw':FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord stack))by(rewrite Gs,FLOOKUP_UPDATE;reflexivity).
assert(W32:Yj w e 32=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 32)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
apply(YdIG w endstate e msg fm fp stack ret Mw Ew Sw Fw Fw' Sw' Floor Avail ltac:(lia)ltac:(lia)Bounds W32 Tail).
Qed.
End Qae3.

Module Qae4.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa64 Qa66 QbF Qa67 Qa5o Qa5n QaAa QaAd QaAZ QaAe Qae2 QbM.
Import Parameters.
Import Qae3.
Theorem YdII {F}(s t:state 64 F)msg fp sp ret:
mapped s ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\YH child/\w2n child+280<=w2n sp/\
Yj t child 24=panSem.Word fp/\Yj t child 32=panSem.Word(n2w 0) /\Yj t child 40=panSem.Word(n2w 1024) /\Yad t child.
Proof.
intros Map Msg Fp Sp Low Order Hi E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP Yi(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(vm_compute;reflexivity).
assert(FM:FLOOKUP Yi(strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(vm_compute;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as
(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;rewrite<-C in SM.
destruct(YaMe _ _ _ _ _ _ _ _ _ SM Sp Look M)as(Gu&Cu& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as
(vs&pc' &ls' &sh' &m&v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.

rewrite<-C,<-Cu in FM;rewrite<-Gu in Fp.
destruct(YaMe _ _ _ _ _ _ _ _ _ FM Fp Look' M')as(Gv&Cv& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail')as
(vs&pc'' &ls'' &sh'' &e&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YzF in Look''.
destruct(_&&_)%bool in Look'';[|discriminate Look''];injection Look'' as<- <- <-.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ M' (YQ _ _ _ _ M Map):mapped v)).
apply(YyT(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(p&low&S0&F0&Above&Room& -> &Mem&Globals).
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0;rewrite Gv in F0;rewrite Sp in S0;rewrite Fp in F0;injection S0 as<-;injection F0 as<-.
specialize(Room Order);change(w2n(Yp4(n2w 280)sp)+280<=w2n sp)in Room.

set(child:=Yp4(n2w 280)sp)in*.
assert(Fr:YH child).
{ split;[lia|split;[lia|unfold child,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align]]. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")child/\Ya entry(strlit "msg")msg/\Ya entry(strlit "stack_mark")sp/\Ya entry(strlit "mem_mark")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(De&Sr&Sm&Fm).
assert(Gf:FLOOKUP(globals entry)(strlit "frame_mem_ptr")=Some(ValWord fp))by(change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Globals,FLOOKUP_UPDATE;change(FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gv;exact Fp).
assert(Gs:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord child))by(change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child));rewrite Globals,FLOOKUP_UPDATE;reflexivity).
exists child;split;[eapply(YYc _ _ frame_constructor_returns_allocation);[exact De|exact Rest]|split;[exact Fr|split;[exact Room|]]].
exact(YdIH entry last'' child msg sp fp fp child ret Mz De Sr Sm Fm Gf Gs Low Above ltac:(lia)Fr Rest).
Qed.
End Qae4.

Module Qhw.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU QQ Qav Qae.
Import Parameters.
Import QV7.
Import list.
Import alist.
Import Q8r Qae QAH Qak Qbl QoV QaZ QvU Qax QAO QAm QJ Qaa Qao Qdv Qah QY QaP Qbu Qam QbJ QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Section Reach.
Context {F:Type}.
Lemma rs_seq a b(s:state 64 F)p u:reached(Seq a b)s p u ->
(p=Seq a b/\u=s) \/reached a s p u \/exists s',evaluate(a,s)=(None,s') /\reached b s' p u.
Proof. intro R;destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(q&t&E&R')];[left;auto|right];inversion E;subst;[left;exact R'|right;eexists;split;eassumption]. Qed.
Lemma rs_dec x sh e b(s:state 64 F)p u:reached(Dec x sh e b)s p u ->
(p=Dec x sh e b/\u=s) \/exists v,eval s e=Some v/\reached b(set_var x v s)p u.
Proof. intro R;destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(q&t&E&R')];[left;auto|right];inversion E;subst;eexists;split;eassumption. Qed.
Lemma rs_if g a b(s:state 64 F)p u:reached(If g a b)s p u ->
(p=If g a b/\u=s) \/exists w,eval s g=Some(ValWord w) /\reached(if negb(bool_decide(w=n2w 0))then a else b)s p u.
Proof. intro R;destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(q&t&E&R')];[left;auto|right];inversion E;subst;eexists;split;eassumption. Qed.
Lemma YdIJ q(s:state 64 F)p u:reached q s p u ->(forall q' u',~child_run q s q' u') ->p=q/\u=s.
Proof. intros R N;destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(q' &t&E&_)];[auto|destruct(N _ _ E)]. Qed.
Lemma YdIK d f args(s:state 64 F)p u:reached(panLang.Call(Some(d,None))f args)s p u ->
(p=panLang.Call(Some(d,None))f args/\u=s) \/exists body ls rt,QJ.entry_call s f args body ls rt/\reached body(set_locals ls(dec_clock s))p u.
Proof. intro R;destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(q&t&E&R')];[left;auto|right];inversion E;subst;do 3 eexists;split;eassumption. Qed.
End Reach.
Lemma YdIL(p n lim:word 64):w2n p<=w2n lim ->w2n n<=w2n(lim-p)%w ->w2n lim<4611686018427387904 ->
w2n p+w2n n<=w2n(Yab p n).
Proof.
intros P Narg Lim;rewrite word_sub_w2n in Narg by(apply WORD_LS;assumption).
unfold Yab;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Theorem YdIM {F}(s t:state 64 F)fp sp nv val:code s=Yi ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
Ya s(strlit "n")nv ->w2n fp<=w2n sp ->w2n sp<4611686018427387904 ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->
exists q,w2n fp+w2n nv<=w2n q/\w2n q<=w2n sp/\globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q) /\memory t=memory s.
Proof.
intros C Fp Sp Nv Ord Small E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as<-.
apply Y2m in First;[|exact C];destruct First as(Test&Next).
destruct(YOa _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8X _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
unfold Ya in Nv;rewrite Nv in Narg;injection Narg as<-.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Nv in Calc.
assert(Q:qv=ValWord(Yab fp nv))by(unfold Yab;rewrite align_bitwise_and;injection Calc as<-;reflexivity).
subst qv;apply Y2m in Second;[|exact C];destruct Second as(Test2&Done).
destruct(YOa _ _ _ Test2)as(z&q&High2&Qlocal&Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as<-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as<-.
apply(YavJ _ _ _ fp(Yab fp nv)_)in Done;
try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_&Mt&G);exists(Yab fp nv);split;[exact(YdIL fp nv sp Ord Enough Small)|split;[exact Cap|split;[cbn[globals set_locals];exact G|exact Mt]]].
Qed.
 
Definition lv(k:string):exp 64:=Var Local(strlit k).
Definition YdIN:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[Op asm.Sub[lv "ncap";lv "cap"]])
(Seq(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[panLang.Load One(Yfn(strlit "ev")24);lv "cap"];Op asm.Sub[lv "ncap";lv "cap"]])
(panLang.Store(Yfn(strlit "ev")40)(lv "ncap"))).
Definition YdIO:prog 64:=Dec(strlit "ncap")One(Panop Mul[lv "cap";panLang.Const(n2w 2)])
(Seq(If(Cmp asm.Lower(lv "ncap")(lv "nlen"))(Assign Local(strlit "ncap")(Op asm.Add[lv "nlen";panLang.Const(n2w 1024)]))panLang.Skip)YdIN).
Definition YdIP:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[panLang.Load One(Yfn(strlit "ev")24);lv "len"];lv "expand_by"])
(Seq(panLang.Store(Yfn(strlit "ev")32)(lv "nlen"))(panLang.Return(panLang.Const(n2w 0)))).
Definition YdIQ:prog 64:=Seq(If(Cmp asm.Equal(lv "expand_by")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)
(Dec(strlit "len")One(panLang.Load One(Yfn(strlit "ev")32))(Dec(strlit "cap")One(panLang.Load One(Yfn(strlit "ev")40))
(Dec(strlit "nlen")One(Op asm.Add[lv "len";lv "expand_by"])(Seq(If(Cmp asm.Lower(lv "cap")(lv "nlen"))YdIO panLang.Skip)YdIP)))).
Definition YdIR(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memzero")|_=>false end.
Definition YdIS(f:funname):bool:=bool_decide(f=strlit "frame_mem_alloc") ||bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "trap_with").
Example mz_table:forallb(YaG YdIR YdIS)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma YdIT {F}(u:state 64 F)f args b ls rt q w a:code u=Yi ->QJ.entry_call u f args b ls rt ->YdIS f=true ->
reached b(set_locals ls(dec_clock u))q w ->YN q(strlit "memzero")a ->False.
Proof.
intros C En Al R Here;pose proof(YaT YdIR YdIS mz_table _ _ q w(C:code(set_locals ls(dec_clock u))=Yi)(Yeq _ _ mz_table _ _ _ _ _ _ C En Al)R)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YdIR]in Off;
rewrite(proj2(bool_decide_spec _)eq_refl)in Off;discriminate Off.
Qed.
Lemma ev_load {F}(s:state 64 F)ev k v c:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(panLang.Load One(Yfn(strlit "ev")k))=Some v ->Yj s ev k=panSem.Word c ->v=ValWord c.
Proof.
intros G E Cell;destruct(YXB _ _ _ _(Ydx s _ ev k G)E)as(x& -> &M).
change(Yj s ev k=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
Lemma YdIU {F}(s:state 64 F)x v k w:Ya s k w ->x<>k ->Ya(set_var x v s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];intros H N;rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|exact H]. Qed.
Lemma YdIV {F}(s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Ltac hwt:=repeat first[exact(YdIV _ _ _)|assumption|(apply YdIU;[|discriminate])].
Lemma lv_eq {F}(s:state 64 F)k w v:Ya s(strlit k)w ->eval s(lv k)=Some(ValWord v) ->v=w.
Proof. unfold Ya,lv;cbn[eval];intros H E;rewrite H in E;injection E as ->;reflexivity. Qed.
Lemma YIb {F}(s:state 64 F)x y v:eval s(Op asm.Add[x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\v=ValWord(a+b)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intros[= <-];exists a,b;split;[reflexivity|split;[reflexivity|]].
change(ValWord(a+(b+n2w 0))%w=ValWord(a+b)%w);rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma mul_inputs {F}(s:state 64 F)x c v:eval s(Panop Mul[x;panLang.Const c])=Some v ->
exists a,eval s x=Some(ValWord a) /\v=ValWord(a*c)%w.
Proof. cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|];try discriminate;intros[= <-];exists a;split;reflexivity. Qed.
Lemma YdIW {A B}(f:A->option B)x0 x1 y0 y1:extra.OPT_MMAP f[x0;x1]=Some[y0;y1] ->f x0=Some y0/\f x1=Some y1.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1);intro H;try discriminate H;injection H as -> ->;auto. Qed.
Lemma YdIX {A B}(f:A->option B)x0 x1 vs:extra.OPT_MMAP f[x0;x1]=Some vs ->exists y0 y1,vs=[y0;y1] /\f x0=Some y0/\f x1=Some y1.
Proof. cbn[extra.OPT_MMAP];destruct(f x0)as[y0|],(f x1)as[y1|];intro H;try discriminate H;injection H as<-;exists y0,y1;auto. Qed.
Lemma YdIY {F}(s:state 64 F)x y v:eval s(Op asm.Sub[x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\v=ValWord(a-b)%w.
Proof.
intro E;destruct v as[[w]|vs|nm vs];try(cbn[eval extra.OPT_MMAP]in E;destruct(eval s x)as[[[a]| |]|],(eval s y)as[[[b]| |]|];discriminate E).
destruct(Ya8X _ _ _ _ E)as(a&b&A&B& ->);exists a,b;auto.
Qed.
Lemma wadd(a b:word 64):w2n a+w2n b<dimword 64 ->w2n(a+b)%w=w2n a+w2n b.
Proof. intro H;unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
Lemma YdIZ {F} g k ex(s t:state 64 F):evaluate(If g(Assign Local k ex)panLang.Skip,s)=(None,t) ->
exists w,eval s g=Some(ValWord w) /\((w=n2w 0/\t=s) \/(w<>n2w 0/\exists v,eval s ex=Some v/\t=set_var k v s)).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
intro E;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- left;split;[apply bool_decide_spec in Z;exact Z|congruence].
- right;split;[intro W;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|].
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E];exists v;auto.
Qed.
Lemma YdIa {F}(s:state 64 F)l r w:eval s(Cmp asm.Lower l r)=Some(ValWord w) ->
exists a b,eval s l=Some(ValWord a) /\eval s r=Some(ValWord b) /\(w<>n2w 0 ->w2n a<w2n b) /\(w=n2w 0 ->w2n b<=w2n a).
Proof.
cbn[eval];destruct(eval s l)as[[[a]|fs|m fs]|],(eval s r)as[[[b]|ys|m' ys]|];try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(w2n a<?w2n b)eqn:O;intros[= <-];exists a,b;(split;[reflexivity|split;[reflexivity|]]).
- apply N.ltb_lt in O;split;[auto|intro Z;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z].
- apply N.ltb_ge in O;split;[intro N;contradiction N;reflexivity|auto].
Qed.
Lemma YdIb {F}(s:state 64 F)q:FLOOKUP(globals s|+ (strlit "frame_mem_ptr",ValWord q))(strlit "ev")=FLOOKUP(globals s)(strlit "ev").
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|reflexivity]. Qed.
Lemma YdIc {F} g c(s t:state 64 F):evaluate(If g(panLang.Return c)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[destruct(eval s c);[destruct(_<=?_)|];discriminate|congruence].
Qed.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
exists b ls rt v z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as<-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.
Example memzero_checked:Ypk(Yh guestFn_memzero)=true/\keeps_key(strlit "ev")neutral(Yh guestFn_memzero)=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Lemma YdId {F}(u z:state 64 F)args b ls rt v dst size a:code u=Yi ->
QJ.entry_call u(strlit "memzero")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
Ya(set_locals ls(dec_clock u))(strlit "dst")dst ->Ya(set_locals ls(dec_clock u))(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n a ->memory z a=memory u a/\FLOOKUP(globals z)(strlit "ev")=FLOOKUP(globals u)(strlit "ev").
Proof.
intros C Entry Run D N Fit Le.
assert(Fn:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct memzero_checked as(Ck&Kev).
assert(Ce:code(set_locals ls(dec_clock u))=Yi)by exact C.
pose proof(YcNt _ dst size a D N Fit Le)as(T1&T2).
assert(L:YcLS(Yh guestFn_memzero)(set_locals ls(dec_clock u))a 0).
{ split;[intros e value s dst' v' R _;exact(T1 e value s dst' v' R)|intros e value s dst' R _;exact(T2 e value s dst' R)]. }
split.
- exact(YcLU _ _ _ _ Ce L(_,_)(reached_root _ _)Ck _ _ Run(N.le_0_l _)).
- destruct neutral_frame_globals as(Gev&_).
exact(Yap(strlit "ev")neutral Gev(_,_)Ce Kev _ _ Run).
Qed.
Theorem YdIe {F}(e:state 64 F)ev mem len cap x fp sp:
code e=Yi ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ya e(strlit "expand_by")x ->
Yj e ev 24=panSem.Word mem ->Yj e ev 32=panSem.Word len ->Yj e ev 40=panSem.Word cap ->
FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->w2n ev<1099511627776 ->
w2n len+w2n x<1099511627776 ->w2n cap<1099511627776 ->
forall p u args,reached YdIQ e p u ->YN p(strlit "memzero")args ->
forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp.
Proof.
intros C Ev X M24 M32 M40 Fp Sp Lm Lf Lc Hev Bev Bl Bc p u args R Here d n A.
unfold YdIQ in R.
destruct(rs_seq _ _ _ _ _ R)as[(-> & ->)|[R1|(e1&E1&R1)]];[cbn in Here;contradiction| |].
{ destruct(rs_if _ _ _ _ _ _ R1)as[(-> & ->)|(w&_&R2)];[cbn in Here;contradiction|].
destruct(negb _);destruct(YdIJ _ _ _ _ R2 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction. }
apply YdIc in E1;subst e1.
destruct(rs_dec _ _ _ _ _ _ _ R1)as[(-> & ->)|(v1&V1&R2)];[cbn in Here;contradiction|].
pose proof(ev_load e ev 32 v1 len Ev V1 M32)as ->.
destruct(rs_dec _ _ _ _ _ _ _ R2)as[(-> & ->)|(v2&V2&R3)];[cbn in Here;contradiction|].
pose proof(ev_load _ ev 40 v2 cap Ev V2 M40)as ->.
destruct(rs_dec _ _ _ _ _ _ _ R3)as[(-> & ->)|(v3&V3&R4)];[cbn in Here;contradiction|].
destruct(YIb _ _ _ _ V3)as(a1&b1&A1&B1& ->).
pose proof(fun H=>lv_eq _ _ len a1 H A1)as L1;specialize(L1 ltac:(hwt));subst a1.
pose proof(fun H=>lv_eq _ _ x b1 H B1)as L2;specialize(L2 ltac:(hwt));subst b1.
set(e4:=set_var(strlit "nlen")(ValWord(len+x)%w)(set_var(strlit "cap")(ValWord cap)(set_var(strlit "len")(ValWord len)e)))in R4.
assert(Wnl:w2n(len+x)%w=w2n len+w2n x)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(C4:code e4=Yi)by exact C.
assert(W2:w2n(cap*n2w 2)%w=w2n cap*2).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
set(e5:=set_var(strlit "ncap")(ValWord(cap*n2w 2)%w)e4).
assert(K6gen:forall e6,evaluate(If(Cmp asm.Lower(lv "ncap")(lv "nlen"))(Assign Local(strlit "ncap")(Op asm.Add[lv "nlen";panLang.Const(n2w 1024)]))panLang.Skip,e5)=(None,e6) ->
exists nc,Ya e6(strlit "ncap")nc/\Ya e6(strlit "cap")cap/\Ya e6(strlit "len")len/\
Ya e6(strlit "nlen")(len+x)%w/\Ya e6(strlit "expand_by")x/\globals e6=globals e/\memory e6=memory e/\code e6=Yi/\
w2n len+w2n x<=w2n nc/\w2n nc<4398046511104).
{ intros e6 E6;destruct(YdIZ _ _ _ _ _ E6)as(w' &G' & [(-> & ->)|(Hw&v&Ve& ->)]).
- destruct(YdIa _ _ _ _ G')as(c3&nl3&Cv3&Nv3&_&Ge).
pose proof(fun H=>lv_eq _ _(cap*n2w 2)%w c3 H Cv3)as L6;specialize(L6 ltac:(hwt));subst c3.
pose proof(fun H=>lv_eq _ _(len+x)%w nl3 H Nv3)as L7;specialize(L7 ltac:(hwt));subst nl3.
specialize(Ge eq_refl);rewrite Wnl,W2 in Ge.
exists(cap*n2w 2)%w;split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[reflexivity|split;[reflexivity|split;[exact C|]]]]]]]].
rewrite W2;lia.
- destruct(YIb _ _ _ _ Ve)as(a4&b4&A4&B4& ->).
pose proof(fun H=>lv_eq _ _(len+x)%w a4 H A4)as L8;specialize(L8 ltac:(hwt));subst a4.
cbn[eval]in B4;injection B4 as<-.
exists((len+x)+n2w 1024)%w;split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[reflexivity|split;[reflexivity|split;[exact C|]]]]]]]].
rewrite wadd by(rewrite Wnl;change(w2n(n2w 1024:word 64))with 1024;change(dimword 64)with 18446744073709551616;lia).
rewrite Wnl;change(w2n(n2w 1024:word 64))with 1024;lia. }
assert(K7gen:forall(e6 e7:state 64 F)nc,Ya e6(strlit "ncap")nc ->Ya e6(strlit "cap")cap ->globals e6=globals e ->memory e6=memory e ->code e6=Yi ->
w2n cap<=w2n nc ->evaluate(panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[Op asm.Sub[lv "ncap";lv "cap"]],e6)=(None,e7) ->
exists q,w2n fp+(w2n nc-w2n cap)<=w2n q/\w2n q<=w2n sp/\globals e7=globals e|+ (strlit "frame_mem_ptr",ValWord q) /\
memory e7=memory e/\locals e7=locals e6/\code e7=Yi).
{ intros e6 e7 nc Hnc Hcap G6 M6 C6 Le E7.
destruct(call_none _ _ _ _ E7)as(b&ls&rt&v&z&En&Run& ->).
assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Ar&Look&_);rewrite C6 in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Dl Look)as(m& -> &Nm& ->).
cbn[extra.OPT_MMAP]in Ar;destruct(eval e6 _)as[vm|]eqn:Vm in Ar;[|discriminate Ar];injection Ar as ->.
destruct(Ya8X _ _ _ _ Vm)as(a5&b5&A5&B5& ->).
pose proof(lv_eq _ _ _ a5 Hnc A5)as ->;pose proof(lv_eq _ _ _ b5 Hcap B5)as ->.
assert(Fp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "frame_mem_ptr")=Some(ValWord fp))by(cbn[globals set_locals dec_clock set_clock];rewrite G6;exact Fp).
assert(Sp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "scratch_ptr")=Some(ValWord sp))by(cbn[globals set_locals dec_clock set_clock];rewrite G6;exact Sp).
destruct(YdIM(set_locals ls(dec_clock e6))z fp sp(nc-cap)%w v C6 Fp6 Sp6 Nm Lf ltac:(lia)Run)as(q&Room&Qs&Gz&Mz).
rewrite word_sub_w2n in Room by(apply WORD_LS;lia).
exists q;split;[exact Room|split;[exact Qs|split;[cbn[globals set_locals];rewrite Gz;cbn[globals set_locals dec_clock set_clock];rewrite G6;reflexivity|split;[cbn[memory set_locals];rewrite Mz;exact M6|split;[reflexivity|]]]]].
cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C6. }
 
assert(K9:forall(e9:state 64 F),evaluate(If(Cmp asm.Lower(lv "cap")(lv "nlen"))YdIO panLang.Skip,e4)=(None,e9) ->
FLOOKUP(globals e9)(strlit "ev")=Some(ValWord ev) /\Yj e9 ev 24=panSem.Word mem/\Ya e9(strlit "len")len/\
Ya e9(strlit "expand_by")x/\code e9=Yi/\w2n mem+(w2n len+w2n x)<=w2n sp).
{ intros e9 E9;rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9.
destruct(eval e4 _)as[[[w]| |]|]eqn:G;try discriminate E9.
destruct(YdIa _ _ _ _ G)as(c1&nl1&Cv&Nv&Lt&Ge).
pose proof(fun H=>lv_eq _ _ cap c1 H Cv)as L3;specialize(L3 ltac:(hwt));subst c1.
pose proof(fun H=>lv_eq _ _(len+x)%w nl1 H Nv)as L4;specialize(L4 ltac:(hwt));subst nl1.
rewrite Wnl in Lt,Ge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E9.
- rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9;injection E9 as<-.
apply bool_decide_spec in Z;specialize(Ge Z).
split;[exact Ev|split;[exact M24|split;[hwt|split;[hwt|split;[exact C|lia]]]]].
- assert(Wn0:w<>n2w 0)by(intro W0;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z).
specialize(Lt Wn0).
unfold YdIO in E9;rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9.
destruct(eval e4(Panop Mul[lv "cap";panLang.Const(n2w 2)]))as[v5|]eqn:V5;[|discriminate E9].
destruct(mul_inputs _ _ _ _ V5)as(c2&Cv2& ->).
pose proof(fun H=>lv_eq _ _ cap c2 H Cv2)as L5;specialize(L5 ltac:(hwt));subst c2.
destruct(bool_decide _)in E9;[|discriminate E9].
destruct(evaluate(Seq _ YdIN,_))as[o t]eqn:B in E9;injection E9 as Ho He9;subst o.
change(set_locals(locals e4|+ (strlit "ncap",ValWord(cap*n2w 2)%w))e4)with e5 in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e5))as[o1 e6]eqn:Q1 in B;destruct o1 as[r1|];[discriminate B|].
destruct(K6gen e6 Q1)as(nc&Hnc&Hcap&Hlen&Hnl&Hx6&G6&M6&C6&Le6&Bn6).
unfold YdIN in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e6))as[o2 e7]eqn:Q2 in B;destruct o2 as[r2|];[discriminate B|].
destruct(K7gen e6 e7 nc Hnc Hcap G6 M6 C6 ltac:(lia)Q2)as(q&Room&Qs&G7&M7&L7&C7).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e7))as[o3 e8]eqn:Q3 in B;destruct o3 as[r3|];[discriminate B|].
destruct(call_none _ _ _ _ Q3)as(bz&lz&rz&vz&z&Ez&Rz& ->).
assert(Fz:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs&Az&Lz&_);pose proof Lz as Lz';unfold lookup_code in Lz;rewrite C7,Fz in Lz.
destruct(_&&_)%bool in Lz;[|discriminate Lz];injection Lz as<- <- _.
destruct(YdIX _ _ _ _ Az)as(y0&y1& -> &D1&D2).
destruct(YIb _ _ _ _ D1)as(a6&b6&A6&B6& ->).
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,YdIb;exact Ev).
assert(M7c:Yj e7 ev 24=panSem.Word mem)by(unfold Yj;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold Ya;rewrite L7;exact Hcap)B6)as ->.
destruct(YdIY _ _ _ _ D2)as(a7&b7&A7&B7& ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold Ya;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold Ya;rewrite L7;exact Hcap)B7)as ->.
assert(Wmc:w2n(mem+cap)%w=w2n mem+w2n cap)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wnc:w2n(nc-cap)%w=w2n nc-w2n cap)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(We24:w2n(ev+n2w 24)%w=w2n ev+24)by(rewrite wadd;change(w2n(n2w 24:word 64))with 24;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct(YdId e7 z _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 24)%w C7 Ez Rz
ltac:(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,We24;lia))as(Mz&Gz).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval _(Yfn(strlit "ev")40))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "ncap"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as<-.
assert(Ev8:FLOOKUP(globals(set_locals(locals e7)z))(strlit "ev")=Some(ValWord ev))by(cbn[globals set_locals];rewrite Gz;cbn[globals set_locals dec_clock set_clock];exact Ev7).
rewrite(Ydx _ _ ev 40 Ev8)in Da;injection Da as<-.
unfold lv in Vv;cbn[eval locals set_locals]in Vv;rewrite L7 in Vv;unfold Ya in Hnc;rewrite Hnc in Vv;injection Vv as<-.
assert(Keep:mm(ev+n2w 24)%w=memory(set_locals(locals e7)z)(ev+n2w 24)%w).
{ refine(YB3 _ _ _ _ _ _ _ Sm).
cbn[flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite We24,wadd in Eq;change(w2n(n2w 40:word 64))with 40 in*;[lia|change(dimword 64)with 18446744073709551616;lia]. }
subst e9;split;[|split;[|split;[|split;[|split]]]].
+cbn[globals set_locals set_memory];exact Ev8.
+unfold Yj;cbn[memory set_locals set_memory];rewrite Keep;cbn[memory set_locals];rewrite Mz;unfold Yj in M7c;exact M7c.
+unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals e)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hlen.
+unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals e)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hx6.
+cbn[code set_locals set_memory];rewrite(evaluate_code_invariant _ _ _ _ Rz);exact C7.
+lia. }
destruct(rs_seq _ _ _ _ _ R4)as[(-> & ->)|[R5|(e9&E9&R5)]];[cbn in Here;contradiction| |].
- destruct(rs_if _ _ _ _ _ _ R5)as[(-> & ->)|(w&G&R6)];[cbn in Here;contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Tk;
[|destruct(YdIJ _ _ _ _ R6 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction].
destruct(YdIa _ _ _ _ G)as(c1&nl1&Cv&Nv&Lt&_).
pose proof(fun H=>lv_eq _ _ cap c1 H Cv)as L3;specialize(L3 ltac:(hwt));subst c1.
pose proof(fun H=>lv_eq _ _(len+x)%w nl1 H Nv)as L4;specialize(L4 ltac:(hwt));subst nl1.
assert(Wn0:w<>n2w 0)by(intro Z;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Tk;discriminate Tk).
specialize(Lt Wn0);rewrite Wnl in Lt.
unfold YdIO in R6.
destruct(rs_dec _ _ _ _ _ _ _ R6)as[(-> & ->)|(v5&V5&R7)];[cbn in Here;contradiction|].
destruct(mul_inputs _ _ _ _ V5)as(c2&Cv2& ->).
pose proof(fun H=>lv_eq _ _ cap c2 H Cv2)as L5;specialize(L5 ltac:(hwt));subst c2.
fold e5 in R7.
destruct(rs_seq _ _ _ _ _ R7)as[(-> & ->)|[R8|(e6&E6&R8)]];[cbn in Here;contradiction| |].
{ destruct(rs_if _ _ _ _ _ _ R8)as[(-> & ->)|(w' &_&R9)];[cbn in Here;contradiction|].
destruct(negb(bool_decide(w'=n2w 0)));destruct(YdIJ _ _ _ _ R9 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction. }
destruct(K6gen e6 E6)as(nc&Hnc&Hcap&Hlen&Hnl&Hx6&G6&M6&C6&Le6&Bn6).
unfold YdIN in R8.
destruct(rs_seq _ _ _ _ _ R8)as[(-> & ->)|[R9|(e7&E7&R9)]];[cbn in Here;contradiction| |].
{ destruct(YdIK _ _ _ _ _ _ R9)as[(-> & ->)|(b&ls&rt&En&Rb)];[cbn in Here;destruct Here as[Ef _];discriminate Ef|].
exfalso;exact(YdIT e6 _ _ _ _ _ _ _ _ C6 En ltac:(vm_compute;reflexivity)Rb Here). }
destruct(K7gen e6 e7 nc Hnc Hcap G6 M6 C6 ltac:(lia)E7)as(q&Room&Qs&G7&M7&L7&C7).
destruct(rs_seq _ _ _ _ _ R9)as[(-> & ->)|[R10|(e8&E8&R10)]];[cbn in Here;contradiction| |].
+destruct(YdIK _ _ _ _ _ _ R10)as[(-> & ->)|(b' &ls' &rt' &En' &Rb')].
*cbn[YN]in Here;destruct Here as[_ Ha];subst args;destruct(YdIW _ _ _ _ _ A)as(D1&D2).
destruct(YIb _ _ _ _ D1)as(a6&b6&A6&B6&Hd);injection Hd as ->.
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,YdIb;exact Ev).
assert(M7c:Yj e7 ev 24=panSem.Word mem)by(unfold Yj;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold Ya;rewrite L7;exact Hcap)B6)as ->.
destruct(Ya8X _ _ _ _ D2)as(a7&b7&A7&B7& ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold Ya;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold Ya;rewrite L7;exact Hcap)B7)as ->.
rewrite word_sub_w2n by(apply WORD_LS;lia);rewrite wadd by(change(dimword 64)with 18446744073709551616;lia);lia.
*exfalso;exact(YdIT e7 _ _ _ _ _ _ _ _ C7 En' ltac:(vm_compute;reflexivity)Rb' Here).
+destruct(YdIJ _ _ _ _ R10 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction.
- destruct(K9 e9 E9)as(Ev9&M9&Hl9&Hx9&C9&Bd9).
unfold YdIP in R5.
destruct(rs_seq _ _ _ _ _ R5)as[(-> & ->)|[R6|(e10&E10&R6)]];[cbn in Here;contradiction| |].
+destruct(YdIK _ _ _ _ _ _ R6)as[(-> & ->)|(b' &ls' &rt' &En' &Rb')].
*cbn[YN]in Here;destruct Here as[_ Ha];subst args;destruct(YdIW _ _ _ _ _ A)as(D1&D2).
destruct(YIb _ _ _ _ D1)as(a6&b6&A6&B6&Hd);injection Hd as ->.
pose proof(ev_load _ ev 24 _ mem Ev9 A6 M9)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 Hl9 B6)as ->.
pose proof(lv_eq _ _ _ n Hx9 D2)as ->.
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia);lia.
*exfalso;exact(YdIT e9 _ _ _ _ _ _ _ _ C9 En' ltac:(vm_compute;reflexivity)Rb' Here).
+destruct(rs_seq _ _ _ _ _ R6)as[(-> & ->)|[R7|(e11&_&R7)]];[cbn in Here;contradiction| |];
destruct(YdIJ _ _ _ _ R7 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction.
Qed.
End Qhw.

Module Qae5.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa64 Qa66 QbF Qa67 Qa5o Qa5n QaAa QaAd QaAZ QaAe Qae2 QbM.
Import Parameters.
Open Scope N_scope.
Import Qae4 Qae3 QbK Qdo Qda QbJ Qim Qav QQ Qa5s Qap Qhw.
Local Opaque evaluate Yi.
 
Definition YdIf K(gs:fmap mlstring(panSem.v 64)):=exists fp sp,
FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP gs(strlit "scratch_ptr")=Some(ValWord sp) /\
K<=w2n fp/\w2n fp<=w2n sp/\w2n sp<4611686018427387904.
Lemma YdIg K gs key v:YaD5 Global key=true ->YdIf K gs ->YdIf K(gs|+ (key,v)).
Proof.
intros H(fp&sp&Fp&Sp&Ord);apply bool_decide_spec in H;exists fp,sp;rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Lemma YdIh {F} K:@Yso(YdIf K)F YbPZ.
Proof.
intros f H vs p ls sh L s t v Map(fp&sp&Fp&Sp&Kf&Ord&Small)Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(Yd1 _ _ _ _ _ _ _ _ YzF L)as(n&_&Arg& ->).
destruct(YyT n(set_locals ls s)t v(proj1 Map)Arg Run)as(old&low&S&Fp' &Low&Room&_&_&G).
cbn[globals set_locals]in S;cbn[globals set_locals]in Fp'.
rewrite Sp in S;injection S as<-;rewrite Fp in Fp';injection Fp' as<-;specialize(Room Ord).
exists fp,(Yp4 n sp);rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn L)as(n&_&Arg& ->).
destruct(YdIM(set_locals ls s)t fp sp n v(proj1 Map)Fp Sp Arg Ord Small Run)as(q&Room&Qs&G&_).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;
repeat destruct(decide _);try congruence;lia.
Qed.
Lemma YdIi {F} K:@Yso(YdIf K)F YbPb.
Proof. exact(Yoz _ _(YCx _(YdIg K)(F:=F))_ _(YdIh K)). Qed.
Example before_header_checked:arena_check YbPb YavR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdIj {F} K:@Y6T(YdIf K)F YavR.
Proof. exact(YpB _(YdIg K)_(YdIi K)_ before_header_checked). Qed.
Theorem YdIk {F}(s t:state 64 F)fp sp ret:mapped s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<4611686018427387904 ->
evaluate(YavS,s)=(Some(panSem.Return ret),t) ->YdIf(w2n fp+1024)(globals t).
Proof.
intros Map Fp Sp Ord Small E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Call&Body&Finish).
injection A as<-;unfold lookup_code in L;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of Call with evaluate(_,?st)=_=>assert(Mc:mapped st)by exact Map;assert(Hn:Ya st(strlit "n")(n2w 1024))by(unfold Ya;cbn;reflexivity)end.
destruct(YdIM _ z fp sp(n2w 1024)rv(proj1 Mc)Fp Sp Hn Ord Small Call)as(q&Room&Qs&G&_).
change(w2n(n2w 1024:word 64))with 1024 in Room.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Call Mc).
assert(Fl:YdIf(w2n fp+1024)(globals(set_var(strlit "mem")rv(set_locals(locals s)z)))).
{ exists q,sp;cbn[globals set_var set_locals];rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals dec_clock set_clock];
repeat destruct(decide _);try congruence;repeat split;try assumption;lia. }
assert(Mv:mapped(set_var(strlit "mem")rv(set_locals(locals s)z)))by exact(conj(proj1 Mz)(proj2 Mz)).
pose proof(YdIj(w2n fp+1024)_ _ _ Mv Fl Body Logic.I)as Fu.
subst t;exact Fu.
Qed.
Theorem tail_floor {F}(s t:state 64 F)e fp top ret:
mapped s ->Ya s(strlit "e")e ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->
w2n fp<=w2n top ->w2n top<=w2n e ->YH e ->
evaluate(YaMc,s)=(Some(panSem.Return ret),t) ->YdIf(w2n fp+1024)(globals t).
Proof.
intros Map De Fp Sp Ord Below(Lo&Roof&Align)E.
pose proof(proj1 Map)as C;assert(Bounds:w2n e+280<=dimword 64)by(change(w2n e+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
destruct(Y4L s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&_).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YzF in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
apply(YyT(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yp4(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
destruct(YcO _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybj _ _ _ _ Put)as[Lx Gx].
destruct(YcO _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybj _ _ _ _ Put8)as(Ly&Gy).
destruct(YcO _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybj _ _ _ _ Put232)as(Lw&Gw).
assert(Mw:mapped w)by exact(YawL _ _ _ _ Tail(YQ _ _ _ _ E Map)).
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Sp in Hi;injection Hi as<-;rewrite Gz,Fp in Low;injection Low as<-.
specialize(Cap Ord);change(w2n stack+1024<=w2n top)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
assert(Fw':FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gs,FLOOKUP_UPDATE,Gz;exact Fp).
assert(Sw':FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord stack))by(rewrite Gs,FLOOKUP_UPDATE;reflexivity).
exact(YdIk w endstate fp stack ret Mw Fw' Sw' Avail ltac:(change(w2n e+280<=2965299200)in Roof;lia)Tail).
Qed.
End Qae5.

Module Qae6.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Import Qae5 QaAe QaAf Qgp QcZ QX0 Qnc QD3 QpU QlI Qap QZ QQ QbF Qk4 QaF Qd4 Qim QPs QbK Qdo Qda QbJ Qav Qa5s.
 
Definition YdIl {F}(s:state 64 F)(ev rec:word 64):=exists base cap,
Yj s ev 8=panSem.Word base/\Yj s ev 232=panSem.Word cap/\
(w2n base+32*w2n cap<=w2n rec \/w2n rec+64<=w2n base).








 
End Qae6.

Module Qae7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qadw.
Lemma YdIm {F}(s t:state 64 F)x rv:
Ya s(strlit "v")x ->w2n x mod 32=0 ->
evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return rv),t) ->rv=ValWord x.
Proof.
intros X Al Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem&u&Read&Tail&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(word_and(n2w 31:word 64)word_T)with(n2w 31:word 64)in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;rewrite Al in Read;injection Read as<-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(G:eval st(Cmp Equal(Var Local(strlit "r"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1)))by reflexivity.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early;change(FLOOKUP(locals st)(strlit "v")=Some rv)in Early;congruence.
Qed.
Lemma YdIn {F}(s t:state 64 F)key x name q rv:
code s=Yi ->Ya s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists z(u last:state 64 F),code u=Yi/\locals u=locals s|+ (key,ValWord z) /\w2n x<=w2n z/\
(w2n x mod 32=0 ->z=x) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros C X Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YaL5 en mid x out C eq_refl Body)as(z& -> &Le);
assert(Aligned:w2n x mod 32=0 ->z=x)by(intro Al;pose proof(YdIm en mid x(ValWord z)eq_refl Al Body)as H;injection H as Eq;exact Eq)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 7].
Qed.
Definition YdIo:=DecCall(strlit "before")One(strlit "ceil32")[Var Local(strlit "cur")]
(DecCall(strlit "after")One(strlit "ceil32")[Var Local(strlit "endp")]YdHw).
Theorem YdIp {F}(s t:state 64 F)cur endpoint fee delta:
code s=Yi ->Ya s(strlit "cur")cur ->Ya s(strlit "endp")endpoint ->w2n cur mod 32=0 ->
evaluate(YdIo,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>YjY ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Fin.
destruct(YdIn _ _ _ _ _ _ _ C Cur Run)as(before&u&last&Cu&Lu&_&Same&Tail);specialize(Same Al);subst before.
assert(E:Ya u(strlit "endp")endpoint)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(YdIn _ _ _ _ _ _ _ Cu E Tail)as(after&v&z&Cv&Lv&Le&_&Decision).
assert(B:Ya v(strlit "before")cur)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:Ya v(strlit "after")after)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
pose proof(YdHx v z cur after fee delta Cv B A Decision Fin);lia.
Qed.
End Qae7.

Module Qae8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR.
Definition YRE:prog 64:=match Yh guestFn_extend_memory_cost1 with
|DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem YdIq {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->
evaluate(YRE,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>YjY ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Fin.
unfold YRE,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YaL4 entry mid off out eq_refl Body)as(endpoint& -> &Min).
pose proof(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const YjY))=Some(ValWord(if bool_decide(endpoint=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=YjY))eqn:Z.
{ change(Some(panSem.RStruct[ValWord YjY;ValWord(n2w 0)])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Branch;injection Branch as<- <-;contradiction. }
assert(NZ:endpoint<>YjY)by(intro Eq;assert(B:bool_decide(endpoint=YjY)=true)by(now apply bool_decide_spec);congruence).
destruct(Y9T entry mid off size(ValWord endpoint)eq_refl eq_refl Body ltac:(intros H;injection H as Eq;contradiction))as(sum&Eq&Exact);injection Eq as<-.
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value&z&Read&More&_).
assert(Mu:mapped u)by(exact(YQ _ entry mid _ Body M)).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:Yj u ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(Ygk 32)=Some value)in Read;rewrite(YeI u ev 32 cur Eu(Ycf u ev 32 Mu Fr ltac:(lia)eq_refl)Cu)in Read;injection Read as<-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:Ya v(strlit "cur")cur)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':Ya v(strlit "endp")endpoint)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(YdIp v z cur endpoint fee delta(proj1 Mu)Cv Ev' Al More Fin);lia.
Qed.
End Qae8.

Module QoS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import QnL QGw Qag QeY.
Definition Yhy(a b c d:word 64):word 64:=
if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0)then a else YjY.
Lemma YdIr {F}(s t:state 64 F)a b c d out:
FLOOKUP(locals s)(strlit "v")=Some(Yi6 a b c d) ->
evaluate(Yh guestFn_sat_word,s)=(Some(panSem.Return out),t) ->out=ValWord(Yhy a b c d).
Proof.
intros V E;unfold Yhy.
lazymatch type of E with evaluate(?p,_)=_=>let q:=eval cbv[Yh guestFn_sat_word body]in p in
lazymatch q with Seq(If ?g _ _)_=>assert(G:eval s g=Some(ValWord(if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0)then n2w 0 else n2w 1)))end end.
{ cbn[eval extra.OPT_MMAP];rewrite !V;change(Some(ValWord(if negb(bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0))then(n2w 1:word 64)else n2w 0))=Some(ValWord(if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0)then n2w 0 else n2w 1)));destruct(bool_decide _);reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G E)as T;destruct(bool_decide _).
- change(evaluate(panLang.Return(RField 0(Var Local(strlit "v"))),s)=(Some(panSem.Return out),t))in T.
apply YtR in T;cbn[eval]in T;rewrite V in T;injection T as<-;reflexivity.
- injection T as<-;reflexivity.
Qed.
Lemma YdIs {F}(s t:state 64 F)key name fn formal body q(arg:v 64)answer rv:
mapped s ->FLOOKUP(locals s)name=Some arg ->
FLOOKUP Yi fn=Some([(formal,Yg9)],(body,One)) ->Ylx(fun _=>false)body=true ->
(forall en mid:state 64 F,forall out,FLOOKUP(locals en)formal=Some arg ->evaluate(body,en)=(Some(panSem.Return out),mid) ->out=ValWord answer) ->
evaluate(DecCall key One fn[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists(u z:state 64 F),mapped u/\Yy u=Yy s/\locals u=locals s|+ (key,ValWord answer) /\evaluate(q,u)=(Some(panSem.Return rv),z).
Proof.
intros M Arg Lookup Pure Returns Run;pose proof(proj1 M)as C;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&z&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>assert(A:FLOOKUP(locals entry)formal=Some arg)by(cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (formal,arg))formal=Some arg);rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity);
pose proof(Returns entry mid out A Body)as ->;
pose proof(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)body Pure entry mid _ C Body)as Data end.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,z end;split;[exact(YQ _ _ _ _ Body M)|auto 7].
Qed.
End QoS.

Module Qs4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Lemma YdIt {F}(s t:state 64 F)key name a b c d q rv:
mapped s ->FLOOKUP(locals s)name=Some(Yi6 a b c d) ->
evaluate(DecCall key One(strlit "sat_word")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists(u z:state 64 F),mapped u/\Yy u=Yy s/\
locals u=locals s|+ (key,ValWord(Yhy a b c d)) /\evaluate(q,u)=(Some(panSem.Return rv),z).
Proof.
intros M A;apply(YdIs s t key name(strlit "sat_word")(strlit "v")(Yh guestFn_sat_word)q(Yi6 a b c d)_ rv M A).
- vm_compute;reflexivity.
- reflexivity.
- intros en mid out;exact(YdIr en mid a b c d out).
Qed.
Theorem YdIu {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>YjY ->Yhy h i j k=n2w 0 \/
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(Yi6 h i j k=YI1))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(YdIs s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(Yi6 h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(YaSi en mid h i j k out A NZ))E)as(u&z&Mu&Du&Lu&Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(Yi6 a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YdIt _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v&last&Mv&Dv&Lv&Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(Yi6 h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YdIt _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w&final&Mw&Dw&Lw&Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(YdIq w final ev cur _ _ fee delta Mw Fr);try assumption.
+unfold YF;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+unfold Yj;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qs4.

Module Qae9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qa61 QsK.
Definition YTj w:=3*w+w*w/512.
Definition YdIv budget:=N.sqrt(768*768+512*(budget+1)-1)-768.
Example block_memory_words_checked:YdIv 200000000=319232.
Proof. vm_compute;reflexivity. Qed.
Lemma YdIw w budget:YTj w<=budget ->w<=YdIv budget.
Proof.
unfold YTj,YdIv;intro H.
pose proof(N.div_mod(w*w)512 ltac:(discriminate))as D;pose proof(N.mod_lt(w*w)512 ltac:(discriminate))as R.
assert(Sq:(w+768)*(w+768)<=768*768+512*(budget+1)-1)by nia.
apply N.sqrt_le_mono in Sq;rewrite N.sqrt_square in Sq;lia.
Qed.
Lemma YdIx(w:word 64):w2n w<4294967296 ->w2n(fst(YdH1 w))=w2n w*w2n w.
Proof.
intro Small;assert(A:(w&&n2w 4294967295)%w=w).
{ unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,N.mod_small,n2w_w2n;[reflexivity|exact Small]. }
assert(B:word_lsr w 32=n2w 0).
{ rewrite<-(n2w_w2n(word_lsr w 32)),w2n_lsr,N.div_small;[reflexivity|exact Small]. }
unfold YdH1;rewrite A,B,YaJM.
assert(Z:(w*n2w 0)%w=n2w 0)by(unfold word_mul;rewrite N.mul_0_r;reflexivity).
rewrite Z;change(w2n(fst(word_add_carry(w*w)%w(n2w 0)(n2w 0)))=w2n w*w2n w).
unfold word_add_carry;cbn[fst];unfold word_mul;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by nia;reflexivity.
Qed.
Lemma YdIy(w:word 64):w2n w<4294967296 ->snd(YdH1 w)=n2w 0.
Proof.
intro Small;assert(A:(w&&n2w 4294967295)%w=w).
{ unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,N.mod_small,n2w_w2n;[reflexivity|exact Small]. }
assert(B:word_lsr w 32=n2w 0).
{ rewrite<-(n2w_w2n(word_lsr w 32)),w2n_lsr,N.div_small;[reflexivity|exact Small]. }
unfold YdH1;rewrite A,B,YaJM.
assert(Z:(w*n2w 0)%w=n2w 0)by(unfold word_mul;rewrite N.mul_0_r;reflexivity).
rewrite Z;change((n2w 0+(n2w 0+(n2w 0+(snd(word_add_carry(w*w)%w(n2w 0)(n2w 0))+n2w 0))))%w=n2w 0).
assert(No:snd(word_add_carry(w*w)%w(n2w 0)(n2w 0))=n2w 0).
{ unfold word_add_carry;cbn[snd];change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r.
destruct(dimword 64<=?w2n(w*w)%w)eqn:Large;[apply N.leb_le in Large;pose proof(w2n_lt(w*w)%w);lia|reflexivity]. }
rewrite No;reflexivity.
Qed.
Import Qae7.
Lemma YdIz {F}(s t:state 64 F)x out:
code s=Yi ->Ya s(strlit "n")x ->w2n x mod 32=0 ->
evaluate(Yh guestFn_words_of,s)=(Some(panSem.Return out),t) ->out=ValWord(word_lsr x 5).
Proof.
intros C X Al Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&mid&z&Args&L&Call&Ret&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YdIm en mid x val eq_refl Al Call)as ->end.
apply YtR in Ret;cbn[eval set_var set_locals locals]in Ret;rewrite FLOOKUP_UPDATE in Ret;injection Ret as<-;reflexivity.
Qed.
Theorem YdJ0 {F}(s t:state 64 F)x fee:
code s=Yi ->Ya s(strlit "size")x ->
evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return(ValWord fee)),t) ->
(fee<>YjY \/ (w2n x mod 32=0/\w2n x/32<4294967296)) ->exists n,w2n x<=32*n+31/\w2n fee=YTj n/\(w2n x mod 32=0 ->n=w2n x/32).
Proof.
intros C X Run Finite.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&Look&WRun&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "words_of")=Some([(strlit "n",One)],(Yh guestFn_words_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of WRun with evaluate(_,?en)=_=>destruct(YaL6 en z x val C eq_refl WRun)as(w& -> &Len&Max)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in Tail end.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args&pc&ls&rt&val&z2&u2&Args2&Look2&Mul&End&_).
assert(W:Ya mid(strlit "w")w)by(apply Qbf.YaS).
cbn[extra.OPT_MMAP eval]in Args2;rewrite W in Args2;injection Args2 as<-.
assert(Cm:code mid=Yi)by(unfold mid;change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ WRun);exact C).
unfold lookup_code in Look2;rewrite Cm,YaJP in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Mul with evaluate(_,?en)=_=>pose proof(YdH2 en z2 w val ltac:(unfold Ya;cbn[locals set_locals];change(FLOOKUP(FEMPTY|+ (strlit "a",ValWord w) |+ (strlit "b",ValWord w))(strlit "a")=Some(ValWord w));rewrite !FLOOKUP_UPDATE;reflexivity)eq_refl Mul)as ->end.
lazymatch type of End with evaluate(Seq(If ?g _ _)_,?st)=_=>set(last:=st)in End;assert(G:eval last g=Some(ValWord(if bool_decide(snd(YdH1 w)=n2w 0)then n2w 0 else n2w 1)))end.
{ cbn[eval last set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(ValWord(if negb(bool_decide(snd(YdH1 w)=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(if bool_decide(snd(YdH1 w)=n2w 0)then n2w 0 else n2w 1):panSem.v 64));destruct(bool_decide(snd(YdH1 w)=n2w 0));reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G End)as Choice.
destruct(bool_decide(snd(YdH1 w)=n2w 0))eqn:High.
2:{ change(Some(ValWord YjY)=Some(ValWord fee))in Choice;injection Choice as<-;destruct Finite as[Bad|(Al&Small)];[contradiction|].
lazymatch type of WRun with evaluate(_,?en)=_=>pose proof(YdIz en z x(ValWord w)C eq_refl Al WRun)as U;injection U as U end.
assert(HighZero:snd(YdH1 w)=n2w 0)by(apply YdIy;rewrite U,w2n_lsr;exact Small).
assert(Yes:bool_decide(snd(YdH1 w)=n2w 0)=true)by(now apply bool_decide_spec);congruence. }
apply bool_decide_spec in High;pose proof(YdH4 _ Max High)as Small.
pose proof(YdIx _ Small)as Low.
destruct(Ya8 _ _ _ _ _ _ _ _ Choice)as(vs&body&ls&sh&out&z3&fin&AddArgs&L&Add&Ret&_).
assert(Wl:Ya last(strlit "w")w)by(unfold last,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Sq:FLOOKUP(locals last)(strlit "sq")=Some(panSem.RStruct[ValWord(fst(YdH1 w));ValWord(snd(YdH1 w))]))by(unfold last;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(left:=(w*n2w 3)%w);set(right:=word_lsr(fst(YdH1 w))9).
assert(Args3:vs=[ValWord left;ValWord right]).
{ cbn[extra.OPT_MMAP eval]in AddArgs;rewrite Wl,Sq in AddArgs;injection AddArgs as<-;reflexivity. }
subst vs;assert(Cz:code last=Yi)by(unfold last;change(code z2=Yi);rewrite(evaluate_code_invariant _ _ _ _ Mul);exact Cm).
assert(Fadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fadd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(A:w2n left=w2n w*3)by(unfold left,word_mul;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n w*w2n(n2w 3:word 64)<18446744073709551616);change(w2n(n2w 3:word 64))with 3;lia]).
assert(B:w2n right=(w2n w*w2n w)/512)by(unfold right;rewrite w2n_lsr,Low;reflexivity).
assert(Fit:w2n left+w2n right<dimword 64).
{ rewrite A,B;change(dimword 64)with 18446744073709551616;assert(Lim:w2n w*w2n w<=18446744065119617025)by nia.
pose proof(N.div_le_mono _ _ 512 ltac:(discriminate)Lim)as U;change(18446744065119617025/512)with 36028797002186752 in U;lia. }
lazymatch type of Add with evaluate(_,?en)=_=>pose proof(Yay0 en z3 left right out ltac:(unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY|+ (strlit "a",ValWord left) |+ (strlit "b",ValWord right))(strlit "a")=Some(ValWord left));rewrite !FLOOKUP_UPDATE;reflexivity)eq_refl Fit Add)as ->end.
apply YtR in Ret;cbn[eval set_var set_locals locals]in Ret;rewrite FLOOKUP_UPDATE in Ret;injection Ret as<-.
exists(w2n w);split;[exact Len|split;[unfold word_add,YTj;rewrite w2n_n2w,N.mod_small by exact Fit;lia|]].
intro Al;lazymatch type of WRun with evaluate(_,?en)=_=>pose proof(YdIz en z x(ValWord w)C eq_refl Al WRun)as U;injection U as ->end;rewrite w2n_lsr;reflexivity.
Qed.
Corollary YdJ1 {F}(s t:state 64 F)x fee budget:
code s=Yi ->Ya s(strlit "size")x ->
evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return(ValWord fee)),t) ->
w2n fee<=budget ->budget<18446744073709551615 ->w2n x<=32*YdIv budget+31.
Proof.
intros C X Run Paid Cap;assert(Finite:fee<>YjY)by(intro Eq;subst fee;change(w2n YjY)with 18446744073709551615 in Paid;lia).
destruct(YdJ0 s t x fee C X Run(or_introl Finite))as(n&Len&Fee&_);rewrite Fee in Paid;pose proof(YdIw n budget Paid);lia.
Qed.
Corollary YdJ2 {F}(s t:state 64 F)x fee:
code s=Yi ->Ya s(strlit "size")x ->w2n x mod 32=0 ->
evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return(ValWord fee)),t) ->
w2n fee<=200000000 ->w2n x<=10215424.
Proof.
intros C X Al Run Paid;pose proof(YdJ1 s t x fee 200000000 C X Run Paid ltac:(reflexivity))as H.
rewrite block_memory_words_checked in H;pose proof(N.div_mod(w2n x)32 ltac:(discriminate));lia.
Qed.
End Qae9.

Module QaeA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qadw Qae9.
Lemma YdJ3 {F}(s t:state 64 F)key name x q rv:
code s=Yi ->Ya s name x ->
evaluate(DecCall key One(strlit "memory_gas_cost")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists(en z:state 64 F)val(u last:state 64 F),code en=Yi/\Ya en(strlit "size")x/\
evaluate(Yh guestFn_memory_gas_cost,en)=(Some(panSem.Return val),z) /\
code u=Yi/\locals u=locals s|+ (key,val) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros C X Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&endp&A&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in A;rewrite X in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "memory_gas_cost")=Some([(strlit "size",One)],(Yh guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>lazymatch type of Tail with evaluate(_,?u)=_=>exists en,z,val,u,endp end end.
repeat split;try assumption;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
Qed.
Theorem YdJ4 {F}(s t:state 64 F)before after fee delta:
code s=Yi ->Ya s(strlit "before")before ->Ya s(strlit "after")after ->
w2n before<w2n after ->evaluate(YdHw,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>YjY ->
exists(pre post pz sz:state 64 F)cb ca,code pre=Yi/\code post=Yi/\
Ya pre(strlit "size")before/\Ya post(strlit "size")after/\
evaluate(Yh guestFn_memory_gas_cost,pre)=(Some(panSem.Return(ValWord cb)),pz) /\
evaluate(Yh guestFn_memory_gas_cost,post)=(Some(panSem.Return(ValWord ca)),sz) /\
fee=(ca-cb)%w/\delta=(after-before)%w/\ca<>YjY/\
(w2n cb+w2n fee<=200000000 ->w2n after mod 32=0 ->w2n after<=10215424).
Proof.
intros C B A Grow Run Fin.
unfold YdHw,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before<? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(YdJ3 _ _ _ _ _ _ _ C A Tail)as(post&sz&cv&u&zz&Cpost&Apost&After&Cu&Lu&More).
assert(Bu:Ya u(strlit "before")before)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(YdJ3 _ _ _ _ _ _ _ Cu Bu More)as(pre&pz&bv&v&endp&Cpre&Bpre&Before&Cv&Lv&Guard).
destruct(YdH7 _ _ _ _ _ _ Guard)as[Bad|(NotMax&Last)];[injection Bad as<- <-;contradiction|].
apply YtR in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Lv,!FLOOKUP_UPDATE in Last;cbn in Last;rewrite Lu,!FLOOKUP_UPDATE in Last.
unfold Ya in A,B;rewrite A,B in Last.
destruct cv as[[ca]| |],bv as[[cb]| |];try discriminate Last.
injection Last as<- <-.
assert(Finite:ca<>YjY).
{ intro Eq;subst ca;cbn[eval]in NotMax;rewrite Lv,FLOOKUP_UPDATE in NotMax;cbn in NotMax;rewrite Lu,FLOOKUP_UPDATE in NotMax;discriminate. }
exists pre,post,pz,sz,cb,ca;repeat first[assumption|split;[reflexivity|]|split;[assumption|]].
intros Paid Al;apply(YdJ2 post sz after ca Cpost Apost Al After).
destruct(N.le_gt_cases(w2n cb)(w2n ca))as[Le|Gt];[rewrite word_sub_w2n in Paid by(now apply WORD_LS);lia|lia].
Qed.
End QaeA.

Module QaeB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qadw Qae9 QaeA.
Lemma YdJ5 x y:x<=y ->YTj x<=YTj y.
Proof. unfold YTj;intro H;pose proof(N.div_le_mono(x*x)(y*y)512 ltac:(discriminate) (N.mul_le_mono _ _ _ _ H H));lia. Qed.
Definition YdJ6(before fee delta:word 64):=
YTj((w2n before+w2n delta)/32)=YTj(w2n before/32)+w2n fee/\ w2n fee<72057594037927936.
Theorem YdJ7 {F}(s t:state 64 F)before after fee delta:
code s=Yi ->Ya s(strlit "before")before ->Ya s(strlit "after")after ->
evaluate(YdHw,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n before mod 32=0 ->w2n delta mod 32=0 ->fee<>YjY ->YdJ6 before fee delta.
Proof.
intros C B A Run Al Align Fin;unfold YdJ6.
destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Covered].
- destruct(YdJ4 s t before after fee delta C B A Grow Run Fin)
as(pre&post&pz&sz&cb&ca&Cp&Cs&Bp&Asz&OldRun&NewRun&Fee&Delta&FinC&_).
assert(High:w2n after<137438953472)by(apply(YdH5 post sz after(ValWord ca)Cs Asz NewRun);intro E;injection E as Bad;contradiction).
assert(Small:w2n before/32<4294967296)by(pose proof(N.div_mod(w2n before)32 ltac:(discriminate));lia).
destruct(YdJ0 pre pz before cb Cp Bp OldRun(or_intror(conj Al Small)))as(n&_&Price&N);rewrite(N Al)in Price.
assert(Size:w2n before+w2n delta=w2n after)by(rewrite Delta,word_sub_w2n by(apply WORD_LS;lia);lia).
assert(Ali:w2n after mod 32=0)by(rewrite<-Size;rewrite N.add_mod by discriminate;rewrite Al,Align;reflexivity).
destruct(YdJ0 post sz after ca Cs Asz NewRun(or_introl FinC))as(m&_&Cost&W);rewrite(W Ali)in Cost.
assert(Le:w2n cb<=w2n ca)by(rewrite Price,Cost;apply YdJ5,N.div_le_mono;lia).
assert(D:w2n fee=w2n ca-w2n cb)by(rewrite Fee,word_sub_w2n by(now apply WORD_LS);reflexivity).
rewrite Size;split;[lia|].
assert(H:w2n after/32<=4294967295)by(pose proof(N.div_mod(w2n after)32 ltac:(discriminate));lia).
pose proof(YdJ5 _ _ H)as Max;change(YTj 4294967295)with 36028809887088637 in Max;lia.
- unfold YdHw,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before<? w2n after)=false)by(now apply N.ltb_ge);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Early;injection Early as<- <-.
change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;split;reflexivity.
Qed.
End QaeB.

Module QaeC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.

Import QaeA Qae9 Qae7 Qady Qs4 QaeB.
Lemma YdJ8 {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->
evaluate(YRE,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>YjY ->w2n delta mod 32=0 ->YdJ6 cur fee delta.
Proof.
intros M Fr Ev Len Al Off Size Run Fin Align.
unfold YRE,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YaL4 entry mid off out eq_refl Body)as(endpoint& -> &Min).
pose proof(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const YjY))=Some(ValWord(if bool_decide(endpoint=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=YjY))eqn:Z.
{ change(Some(panSem.RStruct[ValWord YjY;ValWord(n2w 0)])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Branch;injection Branch as<- <-;contradiction. }
assert(NZ:endpoint<>YjY)by(intro Eq;assert(B:bool_decide(endpoint=YjY)=true)by(now apply bool_decide_spec);congruence).
destruct(Y9T entry mid off size(ValWord endpoint)eq_refl eq_refl Body ltac:(intros H;injection H as Eq;contradiction))as(sum&Eq&Exact);injection Eq as<-.
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value&z&Read&More&_).
assert(Mu:mapped u)by(exact(YQ _ entry mid _ Body M)).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:Yj u ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(Ygk 32)=Some value)in Read;rewrite(YeI u ev 32 cur Eu(Ycf u ev 32 Mu Fr ltac:(lia)eq_refl)Cu)in Read;injection Read as<-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:Ya v(strlit "cur")cur)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':Ya v(strlit "endp")endpoint)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
destruct(YdIn v _ _ _ _ _ _(proj1 Mu)Cv More)as(before&v1&z1&C1&Loc1&_&Same&Next);specialize(Same Al);subst before.
assert(Ep1:Ya v1(strlit "endp")endpoint)by(unfold Ya;rewrite Loc1,FLOOKUP_UPDATE;exact Ev').
destruct(YdIn _ _ _ _ _ _ _ C1 Ep1 Next)as(after&v2&z2&C2&Loc2&_&_&Decision).
assert(Bo:Ya v2(strlit "before")cur)by(unfold Ya;rewrite Loc2,FLOOKUP_UPDATE;cbn;rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
assert(Af:Ya v2(strlit "after")after)by(unfold Ya;rewrite Loc2,FLOOKUP_UPDATE;reflexivity).
exact(YdJ7 v2 z2 cur after fee delta C2 Bo Af Decision Al Align Fin).
Qed.
Theorem YdJ9 {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>YjY ->YdJ6 cur fee delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(YdI0 s t _(proj1 M)E)as(f&d' & [= <- <-] &Align).
destruct(decide(Yi6 h i j k=YI1))as[Z|NZ].
{ rewrite Z in Size;unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(YdIs s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q YI1(n2w 1)_ M Size ltac:(vm_compute;reflexivity)eq_refl YaSe E)as(u&z&_&_&L&Guard)end.
assert(Zu:Ya u(strlit "z")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Zu;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Early;injection Early as<- <-.
unfold YdJ6;change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;split;reflexivity. }
unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(YdIs s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(Yi6 h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(YaSi en mid h i j k out A NZ))E)as(u&z&Mu&Du&Lu&Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(Yi6 a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YdIt _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v&last&Mv&Dv&Lv&Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(Yi6 h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YdIt _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w&final&Mw&Dw&Lw&Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(YdJ8 w final ev cur(Yhy a b c d)(Yhy h i j k)fee delta Mw Fr);try assumption.
+unfold YF;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+unfold Yj;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaeC.

Module QaeD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import Qs4 Qady Qbg.
Example single_quote_read_only:arithmetic_read_only(arithmetic_reader 5)(Yh guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Import QaeC QaeB QhL.
Lemma YdJA {F}(s t:state 64 F)key sh es q rv:
mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->
exists f d(mid last:state 64 F),mapped mid/\Yy mid=Yy s/\
locals mid=locals s|+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\
w2n d<137438953472/\w2n d mod 32=0/\
forall ev cur,YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
f<>YjY ->YdJ6 cur f d.
Proof.
intros M Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Well in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdHA entry z val(proj1 M)Body)as(f&d& -> &Bound).
destruct(YdI0 entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(Ydk _(YbQ 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(YQ _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur Fr Ev Cell A Fin.
apply Bool.andb_true_iff in Well as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
repeat match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
repeat match goal with H:snd(_,Yg9)=shape_of ?v|- _=>let x:=fresh in let y:=fresh in let z':=fresh in let w:=fresh in
destruct(YIP v(eq_sym H))as(x&y&z' &w& ->);clear H end.
eapply(YdJ9 entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
Qed.
End QaeD.
