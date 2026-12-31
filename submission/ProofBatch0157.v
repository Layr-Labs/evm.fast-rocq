From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0155 ProofBatch0003 ProofBatch0012 ProofBatch0011 ProofBatch0040 ProofBatch0002 ProofBatch0035 ProofBatch0009 ProofBatch0013 ProofBatch0001 ProofBatch0047 ProofBatch0054 ProofBatch0055 ProofBatch0046 ProofBatch0021 ProofBatch0036 ProofBatch0028 ProofBatch0067 ProofBatch0071 ProofBatch0051 ProofBatch0025 ProofBatch0023 ProofBatch0026 ProofBatch0019 ProofBatch0039 ProofBatch0018 ProofBatch0034 ProofBatch0082 ProofBatch0074 ProofBatch0024 ProofBatch0044 ProofBatch0020 ProofBatch0041 ProofBatch0043 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0068 ProofBatch0120 ProofBatch0119 ProofBatch0154 ProofBatch0005 ProofBatch0014 ProofBatch0017 ProofBatch0063 ProofBatch0156 ProofBatch0072 ProofBatch0077 ProofBatch0076 ProofBatch0073 ProofBatch0080 ProofBatch0100 ProofBatch0095 ProofBatch0106 ProofBatch0128 ProofBatch0124 ProofBatch0022 ProofBatch0088 ProofBatch0084 ProofBatch0059 ProofBatch0057 ProofBatch0062 ProofBatch0091 ProofBatch0078 ProofBatch0045 ProofBatch0083 ProofBatch0132 ProofBatch0125 ProofBatch0075 ProofBatch0133 ProofBatch0136 ProofBatch0129 ProofBatch0092 ProofBatch0090 ProofBatch0058 ProofBatch0097 ProofBatch0081 ProofBatch0138 ProofBatch0123 ProofBatch0037 ProofBatch0126 ProofBatch0108 ProofBatch0139 ProofBatch0066 ProofBatch0098 ProofBatch0086 ProofBatch0093 ProofBatch0085 ProofBatch0096 ProofBatch0089 ProofBatch0114 ProofBatch0122 ProofBatch0121 ProofBatch0111 ProofBatch0127 ProofBatch0144 ProofBatch0142 ProofBatch0053 ProofBatch0116 ProofBatch0065 ProofBatch0117 ProofBatch0134 ProofBatch0061 ProofBatch0140 ProofBatch0153 ProofBatch0101 ProofBatch0032 ProofBatch0118 ProofBatch0069 ProofBatch0056 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0042 ProofBatch0050 ProofBatch0052 ProofBatch0102 ProofBatch0064 ProofBatch0060 ProofBatch0015 ProofBatch0152 ProofBatch0151 ProofBatch0094 ProofBatch0113 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0099 ProofBatch0107 ProofBatch0131 ProofBatch0070 ProofBatch0143 ProofBatch0109 ProofBatch0103 ProofBatch0104 ProofBatch0016.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters SourceAllocation.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Stdlib Require Lia List Relations ZArith.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
Module QdLw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbY QaA QaR QJ Qc6 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Ykk5 {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:YbF C root start body terminal -> (forall s n v r t k,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->reached root start body(dec_clock s) ->mapped s ->has_heap s ->evaluate(body,dec_clock s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YF body(dec_clock s)=Some k ->k+C*room t<=price+C*room s) -> (forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yeh C s(While g body) (terminal+YF(While g body)+(YF(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaD YF body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back s n v _ u j I G Nz(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H B ltac:(auto)J)as Stay;destruct next as(m&smaller&next);destruct(YaD YF(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End QdLw.
Module QdLx.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qab QaN QaX QaP Qad QwT Qau QaCl.
Import QN QT QJ Qe7 QfA Qwh Qzn Qxd Q0x QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf Qbe FrameIterationWork.
Import QU QcE QQ Qm4 QaE ProtectedGlobal Qap QaA QbY.
Import Q2J QcL Qc6 Qat QdLv QdLr QdLq QIy QdLw QjZ Qy9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ykk6 {F}(s:state 64 F):=forall x,witer journal_guard journal_body s x ->exists bs pl rows n bo arr tx log buf address msg fence first prior,Yr8 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior.
Theorem live_loop {F} (s:state 64 F):Ykk6 s ->mapped s ->has_heap s ->Yeh 12 s YGL(restore_pass+4+Ykjv 60723*YES s).
Proof.
intros P M Hp.
refine(Ykk5 12 YGL s journal_guard journal_body(fun st n=>n=YES st/\ witer journal_guard journal_body s st)60755 restore_pass _ _ _(YES s)s(reached_root _ _)M Hp(conj eq_refl(wi0 _ _ _))).
- apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;exact(@YeF F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x m v r t k(_&Wi)G Nz R Map Heap E[->| ->]W.
+destruct(P x Wi)as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&prior&Lv).
exact(Ykk4 x t bs pl rows n bo arr tx log buf address msg fence first prior v k Map Lv G Nz E W).
+exfalso;exact(YiI journal_body eq_refl(dec_clock x)t _ E).
- intros st n v res u _ Map(-> &Wi)Guard Nz Pos Run Nt.
assert(Positive:0<YES st).
{ destruct(YapM st v Guard Nz)as(snap&len&S&L&Less);unfold YES,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiI journal_body eq_refl(dec_clock st)u _ Run).
+exists(YES u);split;[exact(YapN(dec_clock st)u v Map Guard Nz Run)|split;[reflexivity|eapply wi1;[exact Wi|exact Guard|exact Nz|lia|exact Run|auto]]].
Qed.
Theorem live_work {F}(s:state 64 F):Ykk6 s ->mapped s ->has_heap s ->YES s<=524288 ->Qb5.Ybr s(Yh guestFn_state_restore)YIM.
Proof.
intros P M Hp Bound r t k E Good W.
pose proof(live_loop s P M Hp)as B.
assert(H:room s<=2952790017)by(destruct Hp as(low&h&A&_&Z);rewrite(Yv7 s h A Z);change(w2n Yy)with 2952790016;lia).
pose proof(N.mul_le_mono_l _ _(Ykjv 60723)Bound)as L;unfold YIM,Ykjw.
change(evaluate(Seq YGL(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YF(Seq YGL(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaW in W;cbn[work_layer]in W;destruct(evaluate(YGL,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-YaW in W;destruct(YaD YF YGL s)as(j&J);rewrite J in W;injection W as<-.
pose proof(proj1(B _ _ _ Loop Good J));change(1+j<=restore_pass+7+Ykjv 60723*524288+12*2952790017);lia.
- rewrite<-YaW in W;destruct(YaD YF YGL s)as(j&J);rewrite J in W;injection W as<-.
pose proof(proj1(B _ _ _ Loop ltac:(discriminate)J));change(1+(j+2)<=restore_pass+7+Ykjv 60723*524288+12*2952790017);lia.
Qed.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QaC QfR Qat QT Qdw QAx Qb4i QaE Qm4 QQ QN QaT Qcu Qt4 Qab QjZ.
Open Scope N_scope.
Theorem payment_undo_work {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in mapped en ->Yaw en ->YbV bs tx log bo arr floor ->YsM en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->Qb5.Ybr en(Yh guestFn_state_restore)YIM.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv).
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
refine(live_work en _ M _(remaining_capacity en rn N Cap)).
- intros w Wi;exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,prior.
exact(Yer5 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi).
- destruct Rt as(hp&old&fresh&warm&Ptr&_&Lim&_).
exists 0,hp;exact(conj Ptr(conj(N.le_0_l _)Lim)).
Qed.
End QdLx.
Module QdLy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import QfR Qbgh QbXK Qbgj Qt4 Qat QT Qdw Qcw QAx Qao QQ QJ Qab Q7d QcWt Q5T QcQr QcQv QjZ QN Qa3 Qcu.
Import Parameters.
Import SourceSemantics.
Import QdLx QIy Qd0r Qb5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma live_entry_credit {F}(x y:state 64 F):mapped x ->YjXY x ->Yl y=Yl x ->Ybr y(Yh guestFn_state_restore)YIM.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Geo&Live)Eq.
refine(payment_undo_work y bs pl rows n bo arr tx log buf address msg fence first floor _(Ycb x y Eq Links)Geo(YeXi x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Eq Live)).
change(mapped(Yl y));now rewrite Eq.
Qed.
Lemma parked_entry_credit(x y:T)frames bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->Yaw x ->YbV bs tx log bo arr floor ->YSZ x frames bs pl rows n bo arr tx log buf msg fence first ->Yl y=Yl x ->Ybr y(Yh guestFn_state_restore)YIM.
Proof.
intros M Links Geo((address&Live) &_)Eq;refine(live_entry_credit x y M _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QdLy.
Module QdLz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPR SiteTracker QE7 QeN QEQ Qex Qr6 Qzs Qao Qaq QN QT QJ.
Import QTG QiV Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qeg.
Definition Ykk7 {F}(e u:state 64 F):=Yl u=Yl e \/exists en z exn,Yl en=Yl e/\ evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")exn),z) /\Yl u=Yl z.
Lemma Ykk8 {F}(e u:state 64 F)q args:code e=Yi ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "state_restore")args ->Ykk7 e u.
Proof.
intros C R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
clear P R.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(w&Test&Pa&Ra)];[notsite Here|].
destruct(negb _)in Pa,Ra.
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
adv Pa Ra Here.
destruct(tif _ _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|(ww&T&Pb&Rb)];[notsite Here|].
destruct(negb _)in Pb,Rb.
2:{ destruct(lreach_first _ _ _ _ Rb)as[(_& ->)|(? & ? &Bad&_)];[left;reflexivity|inversion Bad]. }
adv Pb Rb Here.
destruct(lreach_first _ _ _ _ Rb)as[(-> &_)|(p&x&Edge&Rx)];[notsite Here|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ Rx)as[(-> &_)|(p' &x' &Edge' &Rx')];[notsite Here|].
inversion Edge';subst.
- destruct(lreach_first _ _ _ _ Rx')as[(_& ->)|(? & ? &Bad&_)];[|inversion Bad].
right.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(Exception _ _),_) |- _=>destruct En as(vals&_&Look&_);cbn[code set_var set_locals]in Look;rewrite C in Look;lookup_merge_table_body Look(Yh guestFn_create_finish);do 3 eexists;split;[|split;[exact Run|reflexivity]];reflexivity end.
- exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx' Here)as I;vm_compute in I;exact I.
Qed.
End QdLz.
Module QdM0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qbgh QbXK Qbgj Qt4 Qat QT Qdw Qcw Qao QaG QQ QJ Qab Q7d QcWt Q5T QcQr QcQv QeK QjZ QN Qa3 Qcu.
Import Parameters.
Import SourceSemantics.
Import QIy Qb5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QbXJ Qxk Qzw Qt4 Qat QT Qao QaG QQ Qab QjZ QN.
Import Qaq QdLy QdLz SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma caught_any {F}(s en z h:state 64 F)child err:mapped s ->YE s child ->Yl en=Yl s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->Yl h=Yl z ->YOA s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Pre;exact M).
assert(Ae:YE en child)by(change(YE(Yl en)child);rewrite Pre;exact A).
destruct(Ygjh en child z err Me Ae Run)as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals _ _)End)(eq_trans G(f_equal(@globals _ _)Pre))) (conj(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D(f_equal(@memaddrs _ _)Pre))) (conj(eq_trans(f_equal(@be _ _)End)(eq_trans B(f_equal(@be _ _)Pre)))_))).
intros a H;rewrite(f_equal(@memory _ _)End:memory h=memory z),<-(f_equal(@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.
Lemma caught_any_credit(s en z h y:T)child frames err bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YE s child ->Yaw s ->YbV bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->Yl en=Yl s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->Yl h=Yl z ->YSZ s frames bs pl rows n bo arr tx log buf msg fence first ->Yl y=Yl h ->Ybr y(Yh guestFn_state_restore)YIM.
Proof.
intros M Fr Act Links Bounds Reserve Pre Run Caught Park Eq.
destruct Reserve as(owns&Rt&Seg);destruct Park as((address&Live) &Sep).
pose proof(caught_any s en z h child err M Act Pre Run Caught)as Fee.
destruct(YiJA s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
destruct(YiJH s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fr Fee Bounds Live)as(L&MoveSep).
refine(live_entry_credit h y Mh _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj(Lh Links)(conj Bounds L)).
Qed.
Theorem finish_undo_site(s u y:T)q args child frames bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YE s child ->Yaw s ->YbV bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->YSZ s frames bs pl rows n bo arr tx log buf msg fence first ->lreach(Yh guestFn_finish_child)s q u ->YN q(strlit "state_restore")args ->Yl y=Yl u ->Ybr y(Yh guestFn_state_restore)YIM.
Proof.
intros M Fr Act Links Geo Seg Park Path Here Eq.
destruct(Ykk8 s u q args(proj1 M)Path Here)as[Direct|(en&z&exn&Pre&Run&Caught)].
- exact(parked_entry_credit s y frames bs pl rows n bo arr tx log buf msg fence first floor M Links Geo Park(eq_trans Eq Direct)).
- exact(caught_any_credit s en z u y child frames exn bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Links Geo Seg Pre Run Caught Park Eq).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qav QiY Qke QQ QJ QN.
Open Scope N_scope.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qat Qdw QQ QJ QN QcX2 QcF QT Qcu.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import panProps.
Import Qcff QcWz.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Lia.
Import Qd0q.
Import Qcku Qckw Qckx Qckv QcB Qav Qao Qdw Qaq QJ Qab QQ.
Local Abbreviation RS:=(state 64 HostMemory.HostMemory).
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(Yrh restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaG(Yij restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcd QTB QAZ Qckw.
Local Example restore_lexical_scope:List.forallb(YaG Yitp(Ydx YieK))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_restores(s:T)child frames bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YE s child ->Yaw s ->YbV bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->YSZ s frames bs pl rows n bo arr tx log buf msg fence first ->Yb0(Yh guestFn_finish_child)s(Yh guestFn_state_restore)YIM.
Proof.
intros M Fr Act Links Geo Seg Park x r t k Path Mx.
destruct(Ygd _ _ _ unique_restore_decl restore_parents(Yh guestFn_finish_child)s x _(proj1 M)ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&Fn&Here&Call& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:Yitp p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct finish_lexical_scope as(_&C&B).
pose proof(YOy _ _ _ _ _ _ restore_lexical_scope C B(proj1 M)At Mark)as Lex.
exact(finish_undo_site s u(set_locals ls(dec_clock u))p args child frames bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Links Geo Seg Park Lex Here eq_refl r t k).
Qed.
End QdM0.
Module QdM1.
Import QfR Qao.
Import QcZK QcWq QcSW Qgw Qgz QlO Qa5 QaR QhE Qge SiteTracker QaP Qat.
Import Qbr QiH QXe Qt4 Qbgj QdQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qdw Qcw QaG Qcs QQ QaI Qac Qb9 QJ Qab QcWz Q7t Qjg QcF QN Qay Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZU QbR Qa3 QcSW QT QJ QdM0 QIy.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Theorem history_undo_budget start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)) ->forall x a ep en z result child rec parent prev rest,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1<=clock x ->live_history L head x ->L x ->Yl a=Yl x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->Yiem x ->YaI x child rec((parent,prev)::rest) ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->reached driver head Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(result,z) ->lower<=clock z ->Yb0(Yh guestFn_finish_child)en(Yh guestFn_state_restore)YIM.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Yck head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
destruct(YiN0 a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Geo(Ycb x a Same(proj2(proj1 Lx))) (YgL _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same(Storage child rec _ Current))Epi)as(EpLinks&Protected&_).
pose proof(Ycb ep en Entry EpLinks)as Links.
pose proof(Yps x a en(Ynk x a Same) (Yps a ep en Protected(Ynk ep en Entry)))as High.
destruct(Y0n start x ep en Bank Test Entry High)as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
pose proof Current as(A&B&Spill);pose proof Chain as(C&D&Spill0).
rewrite C in A;injection A as<-;rewrite D in B;injection B as<-.
pose proof(Ymq x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(YiXa start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).
destruct Ready as(_&ev&r&p&pr&k&m& (Ev&R&_) & (P0&P8&_) &_&_&_&_&_&_&_&Seg&_).
unfold YE in Act,Ev;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
rewrite(proj1 Link)in P0;injection P0 as<-;rewrite(proj1(proj2 Link))in P8;injection P8 as<-.
exact(finish_restores en kid((parent,prev)::nil)bs pl rows n bo arr tx log buf msg fence first floor Me Fc Act Links Geo Seg Park).
Qed.
End Driver.
End QdM1.
Module QdM2.
Import QT QJ QIy QdM1 Qao.
Import QcZK Q7d QcWq Qgw QlO Qa5 QaR QhE SiteTracker QaP Qat QcM.
Import Qbr QiH Qt4 QcWv Qbgj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qdw Qcw Qcs QaI Qb8 Qac QJ Qab QcWz Q7t Qjg QcF QY QN Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZV QcZT QcZU QbR Qa3.
Import QcZW Qcoq Qcol QcU Qb1L Qa5 QaR Qgc FrameIterationWork QcZS Qai QcM Qbr Qna Qby QG QbV Qcdp Qcfh QV9 Qx1.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,Yj2J bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ YkM head(cut+1)(Yj2I bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Import QaX.
Definition undo_driver_heads(start:T)lower:=forall head x,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1<=clock x ->YbX start x ->Yiem x/\ (forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z ->Yb0 Qcw.finish_body en(Yh guestFn_state_restore)YIM).
Definition undo_driver_dispatch_at(x:T)lower:=(forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z ->Yb0 Qcw.finish_body en(Yh guestFn_state_restore)YIM).
Theorem undo_driver_active_site input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->forall head x,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->cut+1<=clock x ->Yiem x -> (forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut) ->undo_driver_dispatch_at x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(YdG _ _ _ _ _ Route)as Path.
pose proof(Y55 _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)as(bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&owns&Pack&Fuel).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(Yj2U bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)D U P Seeds Pack Fuel)as(Keep&Heads&_).
destruct(Keep x Pre On Tick)as(Hist&Live).
destruct(Heads x Hist On Tick)as(Active&Storage).
pose proof Pack as((Site&Origin&M) & (_&Nib&Sponge&Low&Floor&PL&Bound&Geo&Room) &_&Cover&_).
assert(HeapWords:forall enS,reached driver head Qcw.finish_body enS ->YbC enS log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcw.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcw.finish_body enS ->YbC enS log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut Yrx).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YZz input ctxt s0 k cut Qcw.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcw.finish_body enS ->YbC enS log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:YgM start Qcw.finish_body enS).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YIz input ctxt s0 k cut Qcw.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Yck head x Pre)as Loop.
destruct(Ye8 x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(Yieq _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a&f&_&Same&Epi&Test&End).
assert(Eq:Yl en=Yl f)by(transitivity(Yl(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(history_undo_budget bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq(reached_trans _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.
Theorem undo_driver_from_active input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) -> (forall head x,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->cut+1<=clock x ->YbX start x ->Yiem x/\(forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut)) ->undo_driver_heads start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved&Data).
split;[exact Saved|].
exact(undo_driver_active_site input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.
Import Qao.
Import QcZK Q7d QcWq Qgw QlO Qa5 QaR QhE SiteTracker QaP Qat QcM.
Import Qbr QiH Qt4 QcWv Qbgj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qdw Qcw Qcs QaI Qb8 Qac QJ Qab QcWz Q7t Qjg QcF QY QN Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZV QcZT QcZU QbR Qa3.
Import QcZW Qcoq Qcol QcU Qb1L Qa5 QaR Qgc FrameIterationWork QcZS Qai QcM Qbr Qna Qby QG QbV Qcdp Qcfh QV9 Qx1.
Import Qcor Qkv QkJ Qjx Qwq QuC.
Import Qcoy Qbbk.
Import Qcoz.
Theorem undo_driver_from_saved input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj3X start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.
apply(undo_driver_from_active input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply Yj3W;exact(Saved head x At Pre On Time Bank)|].
exact(Yj3V input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QdM2.
Module QdM3.
Import QT QJ QdM1 QdM2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import QcpC.
Open Scope N_scope.
Theorem undo_driver_from_dispatch input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj4k start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(undo_driver_from_saved input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj3v input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(Yj3w input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open&Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D):mapped start) (reached_trans _ _ _ _ _ _ At(Yck head x Pre)))as Mx.
destruct(YaD YF YR(dec_clock x))as(j&W).
destruct(YlL(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc&u&b&n&Pc&Byte&Call&_&End&_)].
- exact(Yj4j input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
- exact(Disp head x y At Pre On Run Ony Time Old Open Bank pc u b Pc Byte Call End).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qaa Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qcn Qlk QcpF Qb8 QaJ QuL Qwq QZ6 QiH Qgw Qat Qao QbV.
Import QcPX QVO Q6x BBCopy QrY.
Import QaG QcpG.
Open Scope N_scope.
Theorem undo_driver_after_reads input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj4y start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_from_dispatch input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj4u input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(reached_trans _ _ _ _ _ _ H(Qcs.Yck head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ye8 x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YaD YF YR(dec_clock x))as(j&W).
destruct(classic(YbE(dec_clock x)y j))as[Step|Go].
{ exact(Yj4j input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yka _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yay _ _ _ _(Qcs.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof(Yj3U input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(Yj4v b))as[Plain|Other].
- destruct(Yj4w input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(Y5J input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base&n& (G0&ev0&rec0&E&_&Al&_) &Cap).
assert(Pay:YiFf x).
{ split;[exists n;split;[exact G0|unfold Yayt;lia]|].
intros child A;unfold YE in A,E;rewrite E in A;injection A as<-;exact Al. }
destruct(YC6 _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiFg x site Pay eq_refl Ready)as(Copy&Store&_).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64(Ywh start site cut M(Yab _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as((hp&old&fresh&warm&_&_&Max&B&T&F&Msg&EndHeap&Ptr&_) &_).
change(w2n Yy)with scratchStart in Max.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(Yj4x input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qcn Qlk QcpF Qb8 QaJ QuL Qwq QZ6 QiH Qgw Qat Qao QbV.
Import QcpG QgG Qbdi QgA Qaa QaG QcPX QVO Q6x BBCopy QrY QbI.
Import QcpH.
Open Scope N_scope.
Theorem undo_driver_after_memory input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj53 start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_reads input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(Yj52 site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_&_&Buf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(Yj50 input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qcn Qlk QcpF Qb8 QaJ QuL Qwq QZ6 QiH Qgw Qat Qao QbV.
Import QcpG QgG Qbdi QgA Qaa QaG QcPX QVO Q6x BBCopy QrY QbI.
Import QcpH QbSq QbgY Qd5 Qcq Qet QcpI.
Open Scope N_scope.
Theorem undo_driver_after_log input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->saved_log_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_memory input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& ((_&Full) &_) &_).
destruct(Full ev rec tail C)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yad site ev)by exact Bf.
destruct(Yvr site ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybs site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdH site ev)as Al.
destruct(YgCM start site u root stack ev rec tail l(w2n b)_ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank&_).
apply(YGc x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(YgjF start site u root stack ev rec tail l(w2n b)_ _ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(YA9 ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import FrameIterationWork Qa6 QaI Qbr Qcp4 QY Qcs Qa5.
Import QlQ QBF Qaw QaP QcpE Qbbp Qbbu QbR QcpB Qcn Qlk QcpF Qb8 QaJ QuL Qwq QZ6 QiH Qgw Qat QbV.
Import QcpG QgG Qbdi QgA QaG QcPX QVO Q6x BBCopy QrY.
Import QcpH QbSq QbgY Qcq Qet QcpI.
Import QT Qaa QqW QaA Qab SiteTracker Qap QkI.
Import Qgi Qfb Qd5 QDr QaF Qao QbI Qah QyX QfJ QQ QbF Qac QJ QeK QlS QG Qad QcpJ.
Open Scope N_scope.
Theorem undo_driver_after_transient input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj58 start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_log input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as(Rt&_&Before&After&_&_&_&J&Cap).
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(Yj57 input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack C N eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qlk QcpF Qb8 QaJ QuL QZ6 QiH Qgw Qat Qao QbV.
Import QcpG QgG Qbdi QgA Qaa QaG QcPX QVO Q6x BBCopy QrY QbI.
Import QcpH QbSq QbgY Qd5 Qcq Qet QcpJ QcpK QcpL Q15 Qtj QdU Qwq Qcn QcpM.
Open Scope N_scope.
Theorem undo_driver_after_self input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->saved_self_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_transient input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Qcs.Yck head x Pre)))as Mx.
destruct(YaD YF YR(dec_clock x))as(j&Work).
destruct(Yj5C(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(Yj4j input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yay _ _ _ _(Qcs.Yck head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Yj5B input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open(Y5J input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Ix&Target).
pose proof(YfE x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(YfD bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YiAf input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words&_).
apply(YGc x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(Yj5A input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(YA9 ev rec i Fe Gap Choice)) (YK2 site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QJ QG QaF Qai QbF Qbdi QOG QfJ QQ Qah Qac QY QaI Qbr QaR Qa5 FrameIterationWork Qcoz QuL Qab QlQ QcpF BBCopy QaG QcpH Qcp4 QcU Qkv QkJ Qjx QcpM QbR QlL Qd5 QyX QeK Qb3 QlS QbI Qji QcS7 Qaa Qbbp Qfb.
Import QcpN.
Open Scope N_scope.
Theorem undo_driver_after_accounts input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj5F start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_self input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yho start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfN input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya3 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeP(Yl x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yhc site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(YiLc input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YGc x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YA9 ev rec i Fe Gap Choice)as(Unt&Hand).
exact(Yj5E input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr D Acc Site U P ltac:(lia)Floor Order Nest(YcS site ev rec Ex) (conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear) (YK2 site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QJ QG QaF Qai QbF Qbdi QOG QfJ QQ Qah Qac QY QaI Qbr QaR Qa5 FrameIterationWork Qcoz QuL Qab QlQ QcpF BBCopy QaG QcpH Qcp4 QcU Qkv QkJ Qjx QcpM QbR QlL Qd5 QyX QeK Qb3 QlS QbI Qji QcS7 Qaa Qbbp Qfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qgi Qfb Qd5 QaF Qaa QaG QbI Qah QfJ QQ QbF Qac Qai QJ Qab QeK QG.
Import QcpN QcSA QcpP.
Open Scope N_scope.
Theorem undo_driver_after_extcopy input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj5L start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_accounts input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yho start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfN input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya3 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeP(Yl x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yad site ev)by(change(Yad(Yl site)ev);rewrite Eq;exact Bf).
pose proof(Yhc site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YiLe input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YGc x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YA9 ev rec i Fe Gap Choice)as(Unt&Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_&Top&_).
rewrite Yo in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yj5K input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand(YK2 site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaF QlS QJ QT Qab SiteTracker QG Qao Qai QbI BBCopy QlQ QQ Qah QyX Qac Qbdi Qaa Qbbp Qfb QY Qet Qy7 Qbh9 QaI Qbr QaR Qa5 FrameIterationWork Qcoz QuL QcpF QaG QcpH Qcp4 QcU Qkv QkJ Qjx QcpP QbF QbR QlL Qd5 Qgz QcL3.
Import QcpQ.
Open Scope N_scope.
Theorem undo_driver_after_sload input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj5N start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_extcopy input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yho start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(Yi2Y input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site(proj2 L) (proj1 StorageSite))as(Head&_).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QlS SiteTracker QG Qai QbI BBCopy Qah QyX Qac Qbdi Qbbp QY Qet Qy7 Qbh9 QaI Qbr QaR Qcoz QuL QcpF QcpH Qcp4 QcU Qkv QkJ Qjx QcpP QlL Qd5 Qgz QcL3.
Import QcpQ Q1x Qd7 QcpB QcpE QOG Qb3 Qbbk Qgi QlQ Qfb QbR QaG QaP QbF Qb9 Q8S Qcn QJ Qa5 QbRx Qlk Qbb QT Qaa Qao QQ Qap QaA Qa6 QuP QbY QaF Qab.
Import FrameIterationWork.
Import QcpR.
Open Scope N_scope.
Theorem undo_driver_after_short input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->Yj5Q start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_sload input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaD YF YR(dec_clock x))as(j&Work).
destruct(classic(YbE(dec_clock x)y j))as[Step|Go].
{ exact(Yj4j input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yj5P(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(Ye5 site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No(YCu(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(Yyj _ W)as(J&Ji&_).
exfalso;exact(Yi0e b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev&rec&tail&root&stack&Live0&Nest&Spill&_).
pose proof(proj1 Live0)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:YdL site u ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfdw site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YE site ev)in Ev;unfold YE in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg1p site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YGc x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(YA9 ev rec i Fr Gap I)as(A&C).
exact(proj2(Yfdy site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QlS SiteTracker QG Qai QbI BBCopy Qah QyX Qac Qbdi Qbbp QY Qet Qy7 Qbh9 QaI Qbr QaR Qcoz QuL QcpF QcpH Qcp4 QcU Qkv QkJ Qjx QcpP QlL Qd5 Qgz QcL3.
Import QcpQ Q1x Qd7 QcpB QcpE QOG Qb3 Qbbk Qgi QlQ Qfb QbR QaG QaP QbF Qb9 Q8S Qcn QJ Qa5 QbRx Qlk Qbb QT Qaa Qao QQ Qap QaA Qa6 QuP QbY QaF Qab.
Import FrameIterationWork.
Import QcpR QcpS QrF QoW QcpJ Qhy QcpT QcpU.
Open Scope N_scope.
Theorem undo_driver_after_store input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->dispatch_ready 85(YxL cut)start cut ->Yj5a start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(undo_driver_after_short input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(Yyj _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yho start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yl site=Yl x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj5X input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem undo_driver_from_launches input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->dispatch_ready 85(YxL cut)start cut ->dispatch_ready 255 Yva start cut ->Yj5c start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(undo_driver_after_store input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold Yj51 in W;cbn[List.In]in W|-*;intuition lia. }
destruct(Yyj _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj5Z input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia) (Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words&Slots).
exact(YGc x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import SiteTracker QbI BBCopy QyX Qbdi Qbbp Qet Qy7 Qbh9 QuL QcpF QcpH QcpP QlL Qd5 Qgz QcL3.
Import QcpQ Q1x Qd7 QcpE QOG Qb3 Qbbk Qgi QlQ Qfb QbR QaG QbF Qb9 Q8S Qcn QbRx Qlk Qbb QT Qaa Qao Qa6 QuP QbY QcpR QcpS QrF QoW QcpJ QcpU Qqv Qcp3 Qa3 QaP Qjp QlS Qhy QaQ.
Import QG QJ QaI Qbr QaR Qa5 FrameIterationWork Qcoz QaF Qab Qcp4 Qai QcU Qkv QkJ Qjx Qcp5 Qac QY Qcs QQ Qah QaA Qap QcpB.
Import lemmas.
Import QcpC.
Import QQ FrameIterationWork QaF Qab QaA Qap Qaa Qa6 QJ QG QaI Qbr Qcp4 Qah QY Qcs Qac Qa5 QbF.
Import QlQ QBF Qao Qad Qfb Qaw QaP QcpE Qbbp Qbbu QbR Qgi QcpB Qcn Qlk QcpV.
Open Scope N_scope.
Theorem undo_driver_from_publications input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start(cut+1) ->Yq4 start(cut+1) ->YqO start(cut+1) ->YgR start cut ->YgR start(cut+1) ->dispatch_ready 85(YxL cut)start cut ->dispatch_ready 255 Yva start cut ->Y1s start cut ->Yj5f start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(undo_driver_from_launches input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&_).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first(fun z=>exists owns,YZ z bs tx msg fence first owns/\Yjv head msg owns)H(fun _ A=>A))as(_&_&_&Route&_).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(Yj5e start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdM3.
Module QdM4.
Import QT QJ QdM1.
Import QcpY QcTH.
Import Qqv Qd7 Qpk QEb.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QiK Qg1 Qb6 QYQ Qai Qfg QJ QcU QbV Qht QG Qmo QgO Qet Qrq QeD Qd05 Qd07 Qd09 Qq1 Qpk Qq4 QdM2 QdM3.
Open Scope N_scope.
Lemma undo_driver_at_later_cut input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YnE start(lower+1) ->YXb start lower ->Yrk start(lower+1) ->YB1 start(lower+1) ->YAV start(lower+1) ->YiBR start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start U P Hist(Warm&Roll&_)Light Paid Cr Memory.
intro In.
destruct(Ycn _ _ _ U P)as(Up&Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_&_&Meter) &Sites) &_&NextRoll&_).
destruct(Sites In)as((Seeds&_) &_&_&Heads&_).
pose proof Light as(_&_&Destroy&_&_&Writes&Core).
pose proof(YiGI input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(YiOg input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(undo_driver_from_publications input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy(YiUl input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch) (YjSF input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.
Lemma meter_history_undo_driver input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in meter_steps start ->Yot start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start Steps(T&Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core&Se&_) &Sender&Create&Self&Transient&Storage&_&Logs&Destruct&Writes).
pose proof(Y96 start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(Ycn _ _ _ U P)as(Up&Pp).
assert(Paid:YB1 start(lower+1)).
{ exact(YjSH input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(undo_driver_at_later_cut input ctxt s0 k lower D U P HistL(proj2(Full lower U P)) (conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.
Import QEb.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv Qg1 Qai Qfg QJ QcU QgO QiK Qq4 QID Qd1F.
Import QuC Qd0t Qd0q QaR FrameIterationWork Qa5 QaI Qbr.
Import Qd7 Qht QcN Qfe Qdq QtJ Qaw QbV QcH Qb6.
Theorem covered_undo_driver_heads:covered_starts(fun _ _ s0 k=>1<=k ->undo_driver_heads(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YkK8 input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Sites&Steps&Later&Arrays&Merge).
assert(Metered:Qq4.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core&Sender&Create&Self&Transient&Storage&Paid&Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(Ycn _ _ _ U P)as(U1&P1).
apply(YjIO input ctxt s0 k(lower+1+1)D U1 P1).
refine(YjSm input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_&_&_&_&_&_&Pay&_).
exact Pay.
}
pose proof(YjSj input ctxt s0 k D Metered)as History.
destruct(YcE input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Sites0&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock k s0)M Bs(Ygc _(proj1 M)Sites0))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
exact(meter_history_undo_driver input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QdM4.
Module QdM5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qxk Qbgj Qzw QbjF Qat Qcw Qaa Qao QaG Qa3 QbjT QY Qbs Qt4 Qlf QvH Qad QHn Qab QZ QT QQ Qac QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import QcQP Qac QZ QT Qcw Qaa Qao QaG QQ QJ QcQZ QcQO QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq Qai QN QT QJ QaN Qc4 QQ QY QaX Qad Qah QG Qaa QgU QaJ Qby QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac QaT QZ.
Import panSem.
Import Qat QT QQ QQb Qac QJ Qab QN QaT Qad QnN Qao QG Qai QcQ Qa7 Qaa Qau QbaB QY Qah.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QZ QT Q73 Qcw Qaa Qao QbR QaG QQ QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qbs Qad QY Qac QjZ Qjx Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos Qcow QbAW Q8Z Qac QaP Qao QQ QRs Q4Y QE7 QeN.
Import SiteTracker Qr6 QZ QT.
Import QaG Qab QJ.
Import QPR QN QiV Qzs Qt4 Qad Qaa.
Import QuL Qjx Qgc QdKo QbF Qkm Qcs Qa5 QaR QaI Qbr QwA Qwx QqS QyT Qvx QgZ Qfb Qjy Qai Qby FrameIterationWork QbR Qb8.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Import QdKs QdLa QdLX QcpA QbO QD2.
Import QdLb QdM2 QIy.
Theorem finish_undo input ctxt s0 k(fin:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start 1 ->undo_driver_heads start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykhd start ->Ykhe start ->reached QG.entry_call start Qcw.finish_body fin ->2<=clock fin ->Yb0 Qcw.finish_body fin(Yh guestFn_state_restore)YIM.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdCd start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Ye8 pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yay _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiEP input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydxt _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ydxe _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YmV head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj2G input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yo by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YE fin child)by(unfold YE;rewrite Ke;exact Ev).
destruct(YZZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg6i pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaI pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcw.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya7 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact Ready.
Qed.
End QdM5.
Module QdM6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 Qbs Qt4 Qlf QvH QHn Qab QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QT Qcw Qao QJ QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QaX Qaw QgU QaJ QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qat QT QQb QJ Qab QN QaT QnN Qao QcQ Qa7 Qau QbaB Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWq QN Qa3 Qbs QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import QsT QdKs QcO Qdq Qfe Qgr QuL QN QT QJ Qcs QbJ QcH Qaw QdKq Qb6 Qfg Qi6 QuC QbV SiteTracker FrameIterationWork.
Import QdLW QbO QdM4 QIy QdM5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_finish:YmA Qcw.finish_body(Yh guestFn_state_restore)YIM.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Ybn _ _ _(Yae _ _ covered_undo_driver_heads(Yae _ _ Ygi(Yae _ _ YkhH(Yae _ _ YcE YeR))))).
intros input ctxt s0 k(Price&D&Open&Facts&Meter&_) (result&last&Top&_&Ztime)fin LF.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock k s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQc start(0+1))by(intros q Late R;exact(YHZ input ctxt s0 k(0+1)D(Yiv _ _ Setters) (proj1(YmU start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YQc start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj3O input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3F input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Ykhd start).
{ intros head pre Hd Px On Late Op.
pose proof(Yay _ _ _ _(Qcs.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykhe start).
{ intros head pre Hd Px On Late Dn;exact(Yj3M input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(evaluate(Qcw.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(Yay _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
exact(finish_undo input ctxt s0 k fin D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late).
Qed.
End QdM6.
Module QdM7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qxk Qbgj Qbsb Qzw QbjF Qat Qcw Qao QaG Qa3 QjQ Qbs Qt4 Qlf QvH QHn Qab QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QG QaT.
Import words alignment.
Import QjQ QcQP QT Qcw Qao QaG QJ QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq Qai QN QT QJ QaN Qc4 QaX QG Qaw QgU QaJ QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qat QT QQb QJ Qab QN QaT QnN Qao QG Qai QcQ Qa7 Qau QbaB Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QaG QJ Qab QcWq QN QG Qa3 Qbs QjZ Qjx Qcou Qcos.
Import SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 QaG Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import QcN QcO Qdq Qfe Qgr QuL Qjx QN QT QJ Qcs Qai QbJ QcH Qaw QdKq Qb6 Qfg Qi6 QuC QbV SiteTracker FrameIterationWork.
Import QbO Qcov Qd11 Qly Qkm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ykk9(start:state 64 HostMemory.HostMemory):=forall head pre child,reached QG.entry_call start driver head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->2<=clock pre ->YE(dec_clock pre)child ->~Y0B(dec_clock pre) ->Y5B(dec_clock pre)child.
Theorem YkkA:covered_starts(fun _ _ s0 k=>Ykk9(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YkhH(Yae _ _ YcE YeR)))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)head pre child At Pre On Time Ev Need.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock k s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQc start(0+1))by(intros q Late R;exact(YHZ input ctxt s0 k(0+1)D(Yiv _ _ Setters) (proj1(YmU start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
pose proof(Yay _ _ _ _(Qcs.Yck head pre Pre))as Bd.
change(clock pre<=clock head)in Bd.
destruct(classic(YmV head))as[Done|Live].
- destruct(Yj3M input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 At Done Pre On ltac:(lia))as(Root& ->).
change(2<=clock head)in Time.
set(cut:=clock head-2).
assert(Bound:cut<=clock start)by(unfold cut;pose proof(Yay _ _ _ _ At);lia).
assert(Higher:YC QG.entry_call start(cut+1) /\YB QG.entry_call start(cut+1)).
{ split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia)A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia)X Y). }
exact(proj2(YjYO input ctxt s0 k cut D Meter Bound(proj1 Higher)(proj2 Higher))head child At ltac:(unfold cut;lia)Done Root Ev Need).
- destruct(Yj3L start head pre 2(Open head At ltac:(lia)Live)Pre On Time)as(_&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&frames&floor&J&Bounds&St&_).
exact(Yj32 _ bs pl rows n bo arr tx log buf msg fence first frames floor child J Bounds St Ev).
Qed.
End QdM7.
Module QdM8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qfx QaI QJ Qa5 FrameIterationWork Qap QaA QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao QbU FrameIterationWork QaB.
Import Parameters.
Import QbG Qbr.
Import QdQ QcX QbU.
Import QaX QdR Qcw.
Definition YkkB:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_first].
Example epi_route:unique_route YkkB(invokes_name(strlit "frame_epilogue"))YR QdQ.epilogue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YkkC {F}(iter site:state 64 F):code iter=Yi ->follows_route YkkB YR iter QdQ.epilogue_call site ->Yl site=Yl iter.
Proof.
intros Code(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&_& ->).
assert(S1:s1=YaX iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad&_)|(_&Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Eq:site=mid)by(inversion E5;reflexivity).
assert(NotZero:~Ya mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w),Eq:(if _ then _ else _)=_|- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as<-;discriminate Eq end. }
destruct(YaD YF Ye2(YaX iter))as(j&W).
destruct(YahR _ _ j Step W)as[(_&Same&_)|(pc&u&n&_&Call&N&Last&_)].
- rewrite Eq;exact Same.
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahW(Ybg(YaX iter)pc)u n Code Call N);unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcU,Ya;cbn[set_var set_locals locals res_var];repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QdM8.
Module QdM9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qbgh QbXK Qbgj Qt4 Qat QT QU Qcw Qao QaG Qm4 QQ QJ Qab Q7d QcWt QcQr QcQv QjZ QN Qa3.
Import Parameters.
Import SourceSemantics.
Import QIy Qb5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QbXJ Qxk Qzw Qt4 Qat QT QU Qao QaG Qm4 QQ Qab QjZ QN.
Import QdLy SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQ QT QiY Qke QQ QJ QN QG.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qat QQ QJ QN QG QcX2 QcF QU QT.
Import SourceSemantics Parameters.
Import panProps.
Import Qcff QcWz.
Import HostMemory.
Import Lia.
Import Qd0q Qcku Qckx Qckv Qao QJ Qab QQ QAZ QaG Qam Qaz8 QdM7 Qbr Qa5 Q2J QdLr Qm4 Qly QaI QaR QIy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma unmodified_credit(s:T)w:mapped s ->Ya s(strlit "snap")w ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->Ybr s(Yh guestFn_state_restore)YIM.
Proof.
intros M Snap J r t k E N W.
pose proof(restore_work s t r k M E N W)as L.
assert(Zero:YES s=0).
{ unfold YES,Ya in*;rewrite J,Snap;cbn[ValWord];lia. }
rewrite Zero,N.mul_0_r in L;eapply N.le_trans;[exact L|unfold YIM,Ykjw;lia].
Qed.
Lemma choose_epilogue(start head pre en y:T)flag w:Ykk9 start ->reached QG.entry_call start driver head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->2<=clock pre ->mapped en ->Yl en=Yl(dec_clock pre) ->Yl y=Yl en ->eval en(Ybb(strlit "ev")160)=Some(ValWord flag) ->flag<>n2w 0 ->eval en YeXd=Some(ValWord w) ->Ya y(strlit "snap")w ->Ybr y(Yh guestFn_state_restore)YIM.
Proof.
intros Dirty At Prefix On Late M Eq Entry Flag NZ Snap Hw.
assert(My:mapped y)by(change(mapped(Yl y));rewrite Entry;exact M).
destruct(classic(FLOOKUP(globals y)journal_key=Some(ValWord w)))as[Same|Diff].
{ exact(unmodified_credit y w My Hw Same). }
change(eval(Yl en)(Ybb(strlit "ev")160)=Some(ValWord flag))in Flag.
change(eval(Yl en)YeXd=Some(ValWord w))in Snap.
rewrite Eq in Flag,Snap.
assert(Child:exists child,YE(dec_clock pre)child).
{ unfold YE. change(eval pre(Ybb(strlit "ev")160)=Some(ValWord flag))in Flag.
unfold Ybb,YfK in Flag;cbn[eval extra.OPT_MMAP]in Flag.
change(globals(dec_clock pre))with(globals pre).
destruct(FLOOKUP(globals pre)(strlit "ev"))as[[[child]| |]|];try(exists child;reflexivity);try discriminate Flag.
}
destruct Child as(child&Ev).
assert(Need:~Y0B(dec_clock pre)).
{ intros[No|(v&SnapshotRead&J)].
- change(eval(Yl(dec_clock pre))(Ybb(strlit "ev")160)=Some(ValWord(n2w 0)))in No;rewrite Flag in No;injection No as H;exact(NZ H).
- change(eval(Yl(dec_clock pre))YeXd=Some(ValWord v))in SnapshotRead.
rewrite Snap in SnapshotRead;injection SnapshotRead as<-;apply Diff;rewrite(f_equal(@globals _ _)(eq_trans Entry Eq):globals y=globals(dec_clock pre));exact J. }
destruct(Dirty head pre child At Prefix On Late Ev Need)as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Geo&Live&_).
refine(live_entry_credit(dec_clock pre)y _ _(eq_trans Entry Eq)).
- change(mapped(Yl(dec_clock pre)));rewrite<-Eq;exact M.
- exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QdM9.
Module QdMA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qbgh QbXK Qbgj Qt4 Qat QT Qcw Qao QQ QJ Qab Q7d QcWt QcQr QcQv QjZ QN Qa3.
Import Parameters.
Import SourceSemantics.
Import QIy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QbXJ Qxk Qzw Qt4 Qat QT Qao QQ Qab QjZ QN.
Import Qaq QdLy SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQ QT Qav QiY Qke QQ QJ QN QG.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qat QQ QJ QN QG QcX2 QcF QT.
Import SourceSemantics Parameters.
Import panProps.
Import Qcff QcWz.
Import HostMemory.
Import Lia.
Import Qd0q Qcku Qckx Qckv QcB Qav Qao Qaq QJ Qab QQ Qcd QTB QAZ Qckw Qaz8 QdM7 Qbr Qa5 QaI QaR QIy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qk5 QdM9.
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(Yrh restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaG(Yij restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcd QTB QAZ Qckw.
Local Definition epi_members:=Eval vm_compute in grow_preparation 24(source_callees(Yh guestFn_frame_epilogue)).
Local Example epi_scope:List.forallb(YaG Yitp(Ydx epi_members))(functions guestAst)=true/\ List.forallb(YaG(fun _=>false)(Ydx epi_members))(functions guestAst)=true/\ excludes_site(fun _=>false)(Ydx epi_members)(Yh guestFn_frame_epilogue)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem epilogue_restores(start head pre en:T):Ykk9 start ->reached QG.entry_call start driver head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->2<=clock pre ->mapped en ->Yl en=Yl(dec_clock pre) ->Yb0(Yh guestFn_frame_epilogue)en(Yh guestFn_state_restore)YIM.
Proof.
intros Dirty Begin Prefix On Late M Eq x r t k Path Mx.
destruct(Ygd _ _ _ unique_restore_decl restore_parents(Yh guestFn_frame_epilogue)en x _(proj1 M)ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&Fn&Here&Call& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:Yitp p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct epi_scope as(A&C&B).
pose proof(YOy _ _ _ _ _ _ A C B(proj1 M)At Mark)as Lex.
destruct(YeXg en u p _ args Lex Here)as(-> &_& -> &flag&Ev&Nz).
destruct(YeXh en _ ls rt(proj1 M)Call)as(w&Snap&_&Hw&Entry).
exact(choose_epilogue start head pre en _ flag w Dirty Begin Prefix On Late M Eq Entry Ev Nz Snap Hw r t k).
Qed.
End QdMA.
Module QdMB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import QcB QaV Qc7 Qbr Qaq Qav QaX QdR Qcw Qor QdQ QdM8.
Definition YkkD(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual _ _) (Call _ f _)_)_=>bool_decide(f=strlit "state_restore")|_=>false end.
Example concrete_epi_calls:YAK YkkD Ymm(YbRn(strlit "frame_epilogue")) /\ excludes_site(Yij YkkD Ymm)(fun _=>true)QG.entry_call=true/\YUw(strlit "frame_epilogue")=[QdQ.epilogue_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YkkE {F}(start fin:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn_frame_epilogue)fin ->exists head pre site,reached QG.entry_call start driver head/\driver_prefix head pre/\Yan Yaq pre=true/\ follows_route YkkB YR(dec_clock pre)QdQ.epilogue_call site/\child_run QdQ.epilogue_call site(Yh guestFn_frame_epilogue)fin/\Yl fin=Yl site.
Proof.
intros C At;destruct concrete_epi_calls as((D&P) &Initial&Only).
destruct(Ygd _ _ _ D P QG.entry_call start fin _ C Initial eq_refl At eq_refl)as(p&site&Visit&Edge& [Bad|(fn&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRn in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "frame_epilogue")p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc3(invokes_name(strlit "frame_epilogue"))QG.entry_call start site p C Visit Marked)as Member.
change(List.In p(YUw(strlit "frame_epilogue")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(YeO _ _ _ _ start site epi_route C Visit)as(iter&Hit&Follow).
destruct(YtI start iter C Hit)as(head&pre&Begin&Prefix&On& ->).
exists head,pre,site;auto 9.
Qed.
End QdMB.
Module QMZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT Qac QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP Qac QaJ QdLs QdM6 QT Qcw Qao QJ QY QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QY QaX QgU QaJ Qby QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac QaT Qaf.
Import panSem.
Import Qat QT QQb Qac QJ Qab QN QaT Qao QcQ Qa7 Qau QbaB QY.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWq QN Qa3 Qbs QY Qac QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import QsT QcO Qdq Qgr QN QT QJ Qcs Qaf QY QbJ Qfg QuC SiteTracker FrameIterationWork.
Import QdLW QbO QIy QdMA QdM7 QdMB QdM8 Qby Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_epi:YmA(Yh guestFn_frame_epilogue) (Yh guestFn_state_restore)YIM.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Ybn _ _ _(Yae _ _ YkkA YcE)).
intros input ctxt s0 k(Dirty&Facts) (result&last&Top&_&Ztime)en Here.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
set(start:=set_clock k s0)in*.
pose proof(proj1 M:code start=Yi)as C.
destruct(YkkE start en C Here)as(head&pre&site&Begin&Prefix&On&Follow&Edge&Eq).
pose proof(YdG _ _ _ _ _ Follow)as V.
assert(Ci:code(dec_clock pre)=Yi).
{ pose proof(YJ _ _ C _ _ Begin)as Ch.
exact(YJ _ _ Ch _ _(Qcs.Yck head pre Prefix)). }
pose proof(YkkC _ _ Ci Follow)as Frame.
destruct(evaluate(Yh guestFn_frame_epilogue,en))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Top E)as End.
pose proof(Yay _ _ _ _ V)as Hi.
pose proof(YBs _ _ _ _ Edge)as Hi2.
assert(Late:2<=clock pre)by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in Hi;lia).
exact(epilogue_restores start head pre en Dirty Begin Prefix On Late(path_mapped _ _ _ _ M Here) (eq_trans Eq Frame)).
Qed.
Theorem undo_inside_rounds:YmA YR(Yh guestFn_state_restore)YIM.
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _ undo_inside_finish undo_inside_epi))).
intros input ctxt s0 k(Facts&F&E)s At en r t j Inside.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Ykjy s en(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(b&u& [-> | -> ] &Hit&Call).
- exact(F u(reached_trans _ _ _ _ _ _ At Hit)en r t j Call).
- exact(E u(reached_trans _ _ _ _ _ _ At Hit)en r t j Call).
Qed.
End QMZ.
Module QM0.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QiX QcL QdKy.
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
Import Qbb QT Qao Qa6 QuP QbY Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork Qbe.
Import QiX QcL Qf5 Qu4 QMN QIy.
Open Scope N_scope.
Definition restore_given:=List.app new_given[(strlit "state_restore",YIM)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Yb8 restore_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:Yei(exit_cost(Yb8 restore_given))revert_exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using Yb8 YaN Ybq walk known Yfb.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya9 root start)restore_given ->YbF round_rate root start Ybq revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok round_rate _ Yfb _ root start(Yi1 _ _ _ G) (YjR root start)_ 200%nat _[]_ s(YeG _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ynw;[exact(Yi1 _ _ _ G)|apply YjR|constructor].
- intros x a v A;discriminate A.
Qed.
End QM0.
Module QdMC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbY Qap QT QN QQ.
Open Scope N_scope.
Import Qb5 Qbe QJ QqT Qa6g QTe Qa6h Qa2u QaN QbQ Qa6f Qa6o Qa6p QU QHK QdW Qfc QdJb.
Local Opaque evaluate Yi source_work.
  Definition few_pairs:renv:=[(strlit "n_pairs",(0,Yb3t))].
Definition few_check_price:N:=705731245180577.
Lemma few_computed:match body_price fast_table fast_rows 6000 Yb3z few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Ydp F(YaN m) ->List.Forall(row_fine F)T ->match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->Ybr s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite<-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque fast_table fast_rows body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=Yb3t ->Ybr s Yb3z few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(YdD x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known fast_table fast_rows 6000 Yb3z few_pairs few_check_price s YkWh YkWj few_computed M K).
Qed.
Definition few_wrapper_price:N:=YMD+YF Yxz+few_check_price+Yb58.
Theorem few_wrapper_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->Yb59 s ->Ybr s YmG few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YF Yxz+(few_check_price+Yb58)).
assert(Suffix:forall u,caller_path Y9j Yxz u YmG s ->mapped u ->Ybr u Yxz suffix).
{ intros u Path Mu.
pose proof(YPy _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybr u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3w YJW) (YF Yxz+(few_check_price+Yb58))).
apply(Yb56 _ _ _ _ _ few_check_price Yb58 _ Mu).
- intros body ls rt Entry.
destruct(Yb3y _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@YeF F _ Y2i _ _ post_price). }
pose proof(Yb3c _ _ _ _ YMD suffix s r t k checker_cut(@YeF F _ Y2i _ _ prefix_price)ltac:(unfold suffix,Yb58;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in*;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->frame_values s ->Ybr s YmG few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(Yb5E s M V)). Qed.
End QdMC.
Module QdMD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW Qmg.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma shift_decl:Yj1(strlit "nlz32") [(strlit "x",One)] (Yh guestFn_nlz32)One.
Proof. look_up. Qed.
Lemma big_decl:Yj1(strlit "bn_divmnu") [(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "un",One);(strlit "vn",One)] (Yh guestFn_bn_divmnu)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition down_state(E:env)x c top(l:env) (_:world) (a:N):Prop:=exists i,i<=512/\l=upd x(ValWord(n2w i))E/\a+c*i<=top.
Definition down_with(E:env)x y c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=513/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*i<=top.
Definition up_state(E:env)x m c top(l:env) (_:world) (a:N):Prop:=exists i,i<=m/\l=upd x(ValWord(n2w i))E/\a+c*(m-i)<=top.
Lemma more_left i:i<wrap ->(if word_cmp Lower(n2w 0) (n2w i:word 64)then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<i.
Proof. intros B G;destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]. Qed.
Lemma more_up i m:i<wrap ->m<wrap ->(if word_cmp Lower(n2w i:word 64) (n2w m)then n2w 1 else n2w 0:word 64)<>n2w 0 ->i<m.
Proof. intros A B G;apply Yt2 in G;cbn[word_cmp]in G;rewrite Yqv,!small_word in G by assumption;apply N.ltb_lt;exact G. Qed.
Definition up_with(E:env)x y m c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=m/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*(m-i)<=top.
Definition trial_state(E:env)top(l:env) (_:world) (a:N):Prop:=exists q r g,w2n q<2^32/\l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\a+60*(w2n q+(if g then 1 else 0))<=top.
Lemma trial_down(q x y:word 64):(if word_cmp Lower x(q*y)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<w2n q.
Proof.
intro G;apply Yt2 in G;destruct(N.eq_dec(w2n q)0)as[Z|];[|lia].
assert(q=n2w 0)as ->by(apply word_eq_w2n;exact Z);cbn[word_cmp]in G.
replace(n2w 0*y)%w with(n2w 0:word 64)in G by(rewrite<-(n2w_w2n y),word_mul_n2w,N.mul_0_l;reflexivity).
rewrite Yqv in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;lia.
Qed.
Lemma one_less(q:word 64):0<w2n q ->w2n(q-n2w 1)%w=w2n q-1.
Proof. intro H;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac parts:=match goal with H:YkQp ?v|- _=>destruct H as(? & ? & -> & ?)end.
Ltac open_tracked:=match goal with|- tracked _ _ _ _ _ _ _=>refine(conj _(conj _ _));cbv beta;[try exact I| |]end.
Definition big_round:N:=257698200000.   Section Size.
Variable width:N.
Hypothesis bound_width:width<=512.
Definition big_price:N:=(width+1)*big_round+250000.
Ltac fin Hx:=try(apply Hx;unfold after,big_price,big_round in*;lia).
Ltac fields:=progress(repeat match goal with|-context[EL ?i(?x::?l)]=>let v:=eval lazy in(EL i(x::l))in change(EL i(x::l))with v end);cbv iota beta.
Section Steps.
Variables(T:specs) (d:nat).
Definition kept p e w a kx kb kn kr:Prop:=vc T(goes T d)p e w a kx kb kn kr.
Lemma kept_goes p e w a kx kb kn kr:match p with While _ _=>False|_=>True end ->kept p e w a kx kb kn kr ->goes T(Datatypes.S d)p e w a kx kb kn kr.
Proof. intros N0 H;destruct p;try contradiction N0;exact H. Qed.
Lemma kept_seq p q e w a kx kb kn kr:kept p e w(after a(pcost(Seq p q)))kx kb(fun l w a=>kept q l w a kx kb kn kr)kr ->kept(Seq p q)e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_dec x sh t q e w a kx kb kn kr:kx(after a(pcost(Dec x sh t q))) ->ev e w t(fun v=>kept q((x,v)::e)w(after a(pcost(Dec x sh t q)))kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr) ->kept(Dec x sh t q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_if t p q e w a kx kb kn kr:kx(after a(pcost(If t p q))) ->ev e w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept p e w(after a(pcost(If t p q)))kx kb kn kr) /\(c=n2w 0 ->kept q e w(after a(pcost(If t p q)))kx kb kn kr))) ->kept(If t p q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_open p e w a kx kb kn kr:vc T(goes T d)p e w a kx kb kn kr ->kept p e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_turn t q I l w a(kx:N ->Prop) (kn:env ->world ->N ->Prop)kr:kx(after a(pcost(While t q))) ->ev l w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept q l w(after a(pcost(While t q)))kx kn I kr) /\(c=n2w 0 ->kn l w(after a(pcost(While t q)))))) ->turn T(goes T d)t q I l w a kx kn kr.
Proof. exact(fun A B=>conj A B). Qed.
End Steps.
Global Opaque kept.
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,big_round in*;lia|reduce;split;intro G].
Ltac one_step:=lazymatch goal with| |- goes _ _(While _ _)_ _ _ _ _ _ _=>fail| |- goes _ _ _ _ _ _ _ _ _ _=>apply kept_goes;[exact I|] | |- kept _ _(While _ _)_ _ _ _ _ _ _=>apply kept_open;cbn[vc] | |- kept _ _ ?p _ _ _ _ _ _ _=>first[apply kept_seq|apply kept_dec|apply kept_if|apply kept_open];reduce end.
Ltac downs:=match goal with|-context[(n2w ?i-n2w 1)%w]=>rewrite(YkQs i)by(unfold wrap;lia)end.
Ltac lwalk:=repeat first[exact I|parts|downs|progress intros|progress values|shifts|fields|open_tracked|unknown|one_step|match goal with|- _/\ _=>split end].
Lemma span_word m n:n<=m ->m<=512 ->(n2w m-n2w n+n2w 1:word 64)%w=n2w(m-n+1).
Proof. intros A B;apply word_eq_w2n;rewrite sum_value;rewrite ?sub_value;rewrite ?small_word;unfold wrap;try lia;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Definition big_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _)]=>0<w2n n/\w2n n<=w2n m/\w2n m<=width|_=>False end.
Definition big_table:specs:=[(strlit "div64by32",tracked three_words 4000(fun _ _ v _=>YkQp v));(strlit "nlz32",Yfq 200)].
Lemma fixed_low F f n m ps body sh:Yj1 f ps body sh ->YamT f=Some m ->m<=n ->@spec_ok F f(Yfq n).
Proof.
intros D P Le;refine(YuY F f ps body sh n D _);intros s r t k M E Nt W;pose proof(@YamU F _ _ _ _ _ D P s r t k M E Nt W);lia.
Qed.
Lemma big_table_ok F:@specs_ok F big_table.
Proof. apply specs_cons;[apply YkQu|apply specs_cons;[|apply specs_nil]]. apply(fixed_low F _ 200 79 _ _ _ shift_decl);[vm_compute;reflexivity|vm_compute;discriminate]. Qed.
Lemma plus_one i:(n2w i+n2w 1:word 64)%w=n2w(i+1).
Proof. apply word_add_n2w. Qed.
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]end.
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r/\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Theorem big_spec F:@spec_ok F(strlit "bn_divmnu") (tracked big_args big_price(fun _ _ _ _=>True)).
Proof.
apply(body_ok F big_table 40 _ _ _ _ _(big_table_ok F)big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(q&v1& -> &S1);destruct(next_word _ _ S1)as(r&v2& -> &S2);destruct(next_word _ _ S2)as(u&v3& -> &S3);destruct(next_word _ _ S3)as(m&v4& -> &S4);destruct(next_word _ _ S4)as(v&v5& -> &S5);destruct(next_word _ _ S5)as(n&v6& -> &S6);destruct(next_word _ _ S6)as(un&v7& -> &S7);destruct(next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as(N1&NM&Mx).
assert(Hr':forall v w' k,k<=big_price ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,big_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
- lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(down_state l(strlit "i")100 60000))end.
{ exists(n-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u1 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(down_state l(strlit "i")100 120000))end.
{ exists(m-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear i Le a Pay;intros l u2 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(down_with l(strlit "j") (strlit "i")big_round((width+1)*big_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+big_round<=(width+1)*big_round+130000)by(unfold big_round in*;lia).
assert(Hx':forall k,k<=a+big_round ->kx k)by(intros;apply Hx;unfold big_price,big_round in*;lia).
lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(trial_state l(a+257698043000)))end.
1,3:do 2 eexists;exists true;split;[|split;[reflexivity|]];[first[assumption|reflexivity]|];cbv iota;unfold after;first[change(w2n(n2w 4294967295:word 64))with 4294967295;lia|match goal with H:w2n ?x<2^32|-context[w2n ?x]=>change(2^32)with 4294967296 in H;lia end].
all:intros l u4 b(qh&rh&g&Small& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try match goal with|L:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- trial_state _ _ _ _ _=>apply trial_down in L;pose proof(one_less x L)as Q1;do 2 eexists;exists true;split;[|split;[reflexivity|]];rewrite Q1;[|unfold after];change(2^32)with 4294967296 in*;cbv iota in*;lia| |- trial_state _ _ _ _ _=>do 2 eexists;exists false;split;[|split;[reflexivity|]];[assumption|unfold after;cbv iota in*;lia]end.
  all:assert(Cost':b<=a+257698043000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(up_with l(strlit "i") (strlit "k")n 100(a+257698100000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_up i1).
  all:assert(Cost1':c<=a+257698100000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(up_with l(strlit "i") (strlit "k")n 100(a+257698160000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+257698160000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(up_state l(strlit "j")513 60((width+1)*big_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye0(up_state l(strlit "i")n 100((width+1)*big_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
Qed.
End Size.
End QdMD.
Module QdME.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QbQ Qa5U Qfc QdJL Qii QdJd QdJe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLE YaN length_state.
Import QdMD.
Section Narrow.
Variable width:N.
Hypothesis small_width:width<=512.
Definition YkkF:state2:=take trial_text(YLE,[]) (Row 600 "digits_len" [top;(0,width)]).
Definition YkkG:=22*width+7.
Hypothesis table_len:snd YkkF=[(strlit "digits_len",([top;(0,width)],(YkkG,(0,width))))].
Lemma YkkH F:good F YkkF.
Proof. unfold YkkF;apply take_good;[apply trial_text_ok|apply YkX1]. Qed.
Definition mod_table:specs:=[(strlit "digits_len",row_spec[top;(0,width)]YkkG(0,width));(strlit "memcpy",Yfq copy_price);(strlit "memzero",Yfq clear_price); (strlit "bn_divmnu",tracked(big_args width) (big_price width) (fun _ _ _ _=>True))].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[apply big_spec;exact small_width|apply specs_nil]]]].
- pose proof(proj2(YkkH F))as R;rewrite table_len in R;exact(YkWz F _ _ _ _(List.Forall_inv R)).
- refine(YuY F _ _ _ _ _ copy_decl _);exact(@YarW F _ _ _ _ _ copy_decl(f_equal fst leaves_checked)).
- refine(YuY F _ _ _ _ _ clear_decl _);exact(@YarW F _ _ _ _ _ clear_decl(f_equal snd leaves_checked)).
Qed.
Definition mod_price:N:=(big_price width)+copy_price+clear_price+YkkG+1000.
Definition mod_args:list rng:=[top;(0,width);top;(1,512);top;top;top;top].
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r/\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Lemma next_range a A x(r:list(panSem.v 64)):List.Forall2 ranged(a::A) (panSem.Val(Word x)::r) ->inside a(w2n x) /\List.Forall2 ranged A r.
Proof. intro H;inversion H as[|? ? ? ? P Q];split;[exact P|exact Q]. Qed.
Theorem bn_mod_spec F:@spec_ok F(strlit "bn_mod") (row_spec mod_args mod_price top).
Proof.
apply(body_ok F mod_table 40 _ _ _ _ _(mod_table_ok F)YkX4 eq_refl).
intros vs w kx kr Sh(A&Hx&Hr);unfold mod_args in A.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(u&v1& -> &S1);destruct(next_word _ _ S1)as(m&v2& -> &S2);destruct(next_word _ _ S2)as(v&v3& -> &S3);destruct(next_word _ _ S3)as(n&v4& -> &S4);destruct(next_word _ _ S4)as(r&v5& -> &S5);destruct(next_word _ _ S5)as(q&v6& -> &S6);destruct(next_word _ _ S6)as(un&v7& -> &S7);destruct(next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
(destruct(next_range _ _ _ _ A)as[_ A1];destruct(next_range _ _ _ _ A1)as[M1 A2];destruct(next_range _ _ _ _ A2)as[_ A3];destruct(next_range _ _ _ _ A3)as[N1 _];clear A A1 A2 A3).
(apply YkX5 in M1;[|lia];apply YkX5 in N1;[|lia]).
assert(Hr':forall v w' k,k<=mod_price ->kr v w' k)by(intros;apply Hr;[assumption|apply top_all]);clear Hr;rename Hr' into Hr.
unfold guestFn_bn_mod,mod_table;cbn[Yh body].
Ltac guards:=match goal with|- List.Forall2 ranged _ _=>constructor;[apply top_all|constructor;[apply inside_of;cbn[fst snd];lia|constructor]]end.
Ltac pay Hx Hr:=solve[apply Hx;unfold after,mod_price in*;lia|apply Hr;unfold after,mod_price in*;lia].
Ltac value:=match goal with|- shape_of ?v=One ->_=>destruct v as[[?]|?|? ?];intro;[|discriminate|discriminate] |H:ranged(0,width) (panSem.Val(Word _)) |- _=>apply YkX5 in H;[|lia]end.
(repeat first[pay Hx Hr|guards|value|progress unfold row_spec|progress lwalk]).
  match goal with L:(if word_cmp Lower ?x n then _ else _)=n2w 0|- big_args _ _ _=>apply YAo in L;cbn[word_cmp]in L;rewrite Yqv in L;apply N.ltb_ge in L end.
unfold big_args;lia.
Qed.
Definition mod_row:row:=(strlit "bn_mod",(mod_args,(mod_price,top))).
Lemma mod_row_fine F:row_fine F mod_row.
Proof. exact(YkX0 F _ _ _ _(bn_mod_spec F)). Qed.
End Narrow.
Print mod_row_fine.
Eval vm_compute in snd(YkkF 16).
End QdME.
Module QdMF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QDW QbQ Qa5U Qfc QdJL Qii QdJd QdJe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLE YaN length_state.
Import QdJf QdME.
Definition limits:=[4;8;16;32;64;128;256].
Definition lengths:=List.map(fun d=>snd(YkkF d))limits.
Example length_table:lengths=List.map(fun d=>[(strlit "digits_len",([top;(0,d)],(YkkG d,(0,d))))])limits.
Proof. vm_compute;reflexivity. Qed.
Definition YkkI(d:N):list step:=[Row 600 "digits_len" [top;(0,d/2)];Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,d*2);top]].
Definition YkkJ:list step:=List.app QdJf.sharp_plan(List.flat_map YkkI(List.rev limits)).
Definition YkkK:=List.app(List.map QdME.mod_row limits)[QdJf.mod_row].
Definition slim:state2:=List.fold_left(take trial_text)YkkJ(YLE,YkkK).
Lemma YkkL F:List.Forall(row_fine F)YkkK.
Proof.
unfold YkkK,limits;cbn[List.map List.app].
constructor;[refine(mod_row_fine 4 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 0%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 8 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 1%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 16 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 2%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 32 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 3%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 64 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 4%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 128 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 5%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 256 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 6%nat xs[])length_table)|].
constructor;[exact(QdJf.mod_row_fine F)|constructor].
Qed.
Lemma slim_ok F:good F slim.
Proof.
unfold slim;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@Qa5U.YarW F)|apply YkkL].
Qed.
End QdMF.
Module QdMG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 QDP Ql7.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition widths:list rng:=[(0,8);(9,16);(17,32);(33,64);(65,128);(129,256);(257,512);(513,18446744073709551615)].
Lemma YkkM {F}(en:state 64 F)x l:knows en l ->exists a,List.In a widths/\knows en((x,a)::l).
Proof.
intro K;destruct(YkiC en x widths eq_refl)as(a&I&R);exists a;split;[exact I|].
intros y b u;cbn[rassoc];destruct(YeA y x)eqn:E.
- intros B U;apply(R y b u);[cbn[rassoc];rewrite E;exact B|exact U].
- exact(K y b u).
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(Yzi T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
  Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint tier fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YF p)) (tier fuel(setr x(range l e)l)q) |Seq a b=>plus(Some 1) (plus(flat_at l a) (tier fuel(behind a l)b)) |DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YF p)) (plus(call_part f args l) (if YeA x(strlit "mlen")then most_of(fun i=>grow C T X fuel((x,i)::rdrop x l)q)widths else match args with[e]=>if andb(YeA f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else tier fuel(rdrop x l)q|_=>tier fuel(rdrop x l)q end))else None|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->Yw6 root start f args out.
Hypothesis Xs:YCW root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(YkV1 p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact R.
- destruct(YkV2 a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(YdD x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem YkkN fuel:forall p l n(s:state 64 F),tier fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yeh C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yeh C s q m).
{ intros q m Qm Rq;destruct(YPl T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YBm C s q m Ok M H B). }
destruct p;cbn[tier]in Q;try exact(Fl _ _ Q Re).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YI _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yeh C s(DecCall y sh f args ?q)_=>assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body a); [intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;exact(proj1(YGJ root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];assert(Pl:tier fuel(rdrop y l)q=Some b ->Yeh C s(DecCall y sh f args q) (YF(DecCall y sh f args q)+(a+b))); [intro Qp;apply YkUz;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with(if YeA ?y _ then _ else _)=_=>destruct(YeA y(strlit "mlen"))eqn:Sp end.
{ apply YkUz;[exact M|exact H|exact Cal|exact Fo|].
intros en Step Me He Oth.
match type of Oth with forall z,z<>?y ->_=>destruct(YkkM en y _(other_locals l y s en K Oth))as(i&I&R)end.
destruct(YDW _ _ _ _ Qb I)as(c&Qc&Le).
intros r t k E Nt W.
destruct(grow_ok C T X root start Ts Xs fuel _ _ _ en Qc(reached_child _ _ _ _ _ _ Re Step)Me He R r t k E Nt W)as[B A].
split;[lia|exact A]. }
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with YeA ?f _=_=>destruct(YdD f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply(at_grow C(fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less(fst(flat(range l e)))s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(YPl T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YBm C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QdMG.
Module QdMH.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX Qln QdW QDA Qf5 QcL.
Import words.
Import QDP Qq0 QdMC QdJW Qii QdJL Qa6g Qa6p QdMF QdMG.
  Definition lean_rate:N:=16000000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->Yw6 root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YCW root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yb8 Yfe)sharp_rows.
Definition curves:rows_fun:=known YFQ YG4.
Definition digits:rows_fun:=least base_rows(known(fst slim) (snd slim)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yeh lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YkkN lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yeh lean_rate s p n) ->Ycq lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycq lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbU:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yei(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:Yei(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:Yei(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:Yei(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:Yei(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:Yei(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:Yei(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:Yei(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=735866798490317.
Lemma new_computed:Yei(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yi1 root start Yfe Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YFQ YG4 YQ7 YSk)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F slim).
{ exact(slim_ok F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Ycq lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YeG _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YeG _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YeG _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(YeG _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(YeG _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(YeG _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(YeG _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YeG _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycq lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->YbF lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
  Definition pairs_funded:Prop:=forall s,reached root start YmG s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->YbF lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (YeG _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdMH.
Module QGX.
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
Import Qbb Qao Qa6 QuP Qab QbU Qrh QaA QbY Qbd QgM Qlk Qcn QaF QaR QfC Qap QN QT QQ.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI Qln Qny Qwv QkB Qgr.
Open Scope N_scope.
Import Qrh QAz QQ Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Open Scope N_scope.
Import Ql7.
Definition Yeu n:YbU:=(strlit "run_precompile",([top],n)).
Definition YkkO C m R:=Yff C(known m sharp_rows)Yfb 200 YOw R.
Definition YiY R C P skip rs:option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))YkeF then let m:=Yb8 P in option_map(N.add 139) (Yyg C m(YkkO C m R)rs)else None.
Local Opaque evaluate source_work Yi Yqd sharp_rows Yfb walk Yb8 YkV3 known.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem YkkP R C P skip rs n:List.Forall(Ya9 root start)P ->List.Forall(Ycq C root start)R ->YiY R C P skip rs=Some n ->forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->has_heap t/\room t<=room s/\ (k+C*room t<=n+C*room s \/(exists b j,List.In(w2n b)skip/\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Proof.
intros G Valid Q s t k At M Heap Run W;unfold YiY in Q.
destruct(YeC _ s t None YLt M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
destruct(List.forallb _ YkeF)eqn:All;[|discriminate Q];cbv zeta in Q.
destruct(Yyg _ _ _ rs)as[m|]eqn:Most;[|discriminate Q];assert(En:n=139+m)by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>0 end)Q));clear Q;subst n.
destruct(classic(YbE s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybg(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(YgS at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\resumes r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YDm YF 3 _ _ YI6(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YeC _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YNq Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (YkeG b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
destruct(YDW _ _ _ a Most Ia)as(x&X&L).
pose proof(Yka root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yix root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YdD y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(YRt a _ Ha). }
unfold YJk in X.
destruct(walk_ok C _ Yfb _ root start(Yi1 _ _ P G) (YjR _ _) (Ynw root start C _ _ 200 YOw(Yi1 _ _ P G) (YjR _ _)R Valid)200%nat dispatcher _ x entry X There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J)as[Paid Hz].
specialize(Low(Hz Rs));unfold owed in Paid;rewrite Rs in Paid;change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ C Low);lia.
Qed.
End Round.
End QGX.
Module QdMI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QaO QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Open Scope N_scope.
Import QiX.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma at_grow s key sh f args q a b:mapped s ->has_heap s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+1<=room s) ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yeh C en q b) ->Yeh C s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+(b-C))).
Proof.
intros M H P Ok Less Q r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeC _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd)as Lt.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);clear -X X2 Lt;assert(C*room z+C<=C*room s)by nia;lia|exact Y2].
Qed.
End Rules.
Definition alloc_name:mlstring:=strlit "alloc".
Lemma alloc_decl:FLOOKUP Yi alloc_name=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_less {F} (s:state 64 F)e n body ls rt v z:mapped s ->has_heap s ->eval s e=Some(ValWord n) ->1<=w2n n ->QJ.entry_call s alloc_name[e]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+1<=room s.
Proof.
intros M H Ev Pos(vs&Args&L&Ck)E;cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
refine((fun Q=>_)(QdJo.alloc_takes _ z n v(M:mapped(set_locals _(dec_clock s)))H _ E)).
- destruct Q as[Q _];match type of Q with _<=room ?x=>change(room x)with(room s)in Q end;lia.
- unfold Ya;cbn;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(Yzi T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
  Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint grow fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YF p)) (grow fuel(setr x(range l e)l)q) |Seq a b=>plus(Some 1) (plus(flat_at l a) (grow fuel(behind a l)b)) |DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YF p)) (plus(call_part f args l) (match args with[e]=>if andb(YeA f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C) (flat_at(rdrop x l)q)else grow fuel(rdrop x l)q|_=>grow fuel(rdrop x l)q end))else None|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->Yw6 root start f args out.
Hypothesis Xs:YCW root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(YkV1 p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact R.
- destruct(YkV2 a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(YdD x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem grow_ok fuel:forall p l n(s:state 64 F),grow fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yeh C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yeh C s q m).
{ intros q m Qm Rq;destruct(YPl T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YBm C s q m Ok M H B). }
destruct p;cbn[grow]in Q;try exact(Fl _ _ Q Re).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YI _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yeh C s(DecCall y sh f args ?q)_=>assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))body a); [intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;exact(proj1(YGJ root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];assert(Pl:grow fuel(rdrop y l)q=Some b ->Yeh C s(DecCall y sh f args q) (YF(DecCall y sh f args q)+(a+b))); [intro Qp;apply YkUz;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with YeA ?f _=_=>destruct(YdD f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply at_grow;[exact M|exact H|exact Cal|exact Fo| |].
+intros body ls rt v z En E;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as<-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w& ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less s e w body ls rt v z M H Ex _ En E);lia.
+intros en Step Me He Oth;destruct(YPl T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YBm C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QdMI.
Module QJl.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU Qyh QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX Qln QdW QDA Qf5 QcL.
Import words.
Import QDP QdMI QdMC QdJW Qii QdJL Qa6g Qa6p.
  Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->Yw6 root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YCW root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yb8 Yfe)sharp_rows.
Definition curves:rows_fun:=known YFQ YG4.
Definition digits:rows_fun:=least base_rows(known(fst QdJf.sharp_state) (snd QdJf.sharp_state)).
Local Abbreviation grown T p:=(grow round_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yeh round_rate s p n.
Proof.
intros H Q s Re M Hp;exact(grow_ok round_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yeh round_rate s p n) ->Ycq round_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycq round_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479911.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbU:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yei(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_sha:Yei(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_ripemd:Yei(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_p256:Yei(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_g1:Yei(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_g2:Yei(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_pairs:Yei(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_modexp:Yei(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_cast_no_check(eq_refl true). Qed.
  Definition pre_new:N:=735866798490318.
Lemma new_computed:Yei(walk round_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque grow walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yi1 root start Yfe Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YFQ YG4 YQ7 YSk)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F QdJf.sharp_state).
{ unfold QdJf.sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarW F)|constructor;[exact(QdJf.mod_row_fine F)|constructor]]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Ycq round_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YeG _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YeG _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YeG _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(YeG _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(YeG _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(YeG _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(YeG _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YeG _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycq round_rate root start)R ->walk round_rate base_rows no_loops R 200[]run_body=Some n ->YbF round_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok round_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
  Definition pairs_funded:Prop:=forall s,reached root start YmG s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->YbF round_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (YeG _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm round_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QJl.
Module QLh.
Import Qww QpX QZQ QbIP.
Import QDr FirstDirectRows QcJr QcNk QcNa QcJq QcK8 QcJn Q15.
Import QTt QcPU QcPj QcYn QFX Qp5 QP5 Qzs QnV QcW QK1 QIs QCE QO2 QPC Qof QBm Qr6 QUU QEN QuM Qjf Qe7 QSX Qvv QyQ QfC Qf1 Qva Qke QBE Qsu Qy8 QBf QBF QCt QjF QbJ QrT.
Import QlW MessageFields QGW.
Import QIH QJd QuP QbY QiY Q8S QiV QAm Qun QJQ Qkc.
Import GasLimit.
Import pan_commonProps.
Import rich_list.
Import Qxk QAD QdP QJC QJD QIO QJE QJr QH6 QAZ QBo QyY QH0 QbtA QbtE QcYo QcYq Qbrp Qn2 Qj1 QcYp QcYr QtF Qbfy QVb QZm QcYz QcZ0 Qht Qbth Qbtc Qbg6 QcO5 Qgq QcYy Qbu9 QcYs QcYt QcYx QoM QiH QcU QbSE QiK QcOk Qri QcN2 Qsd QjP QCO QoW QhE.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import lemmas.
Import asm.
Import alignment.
Import Qji.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjv QnS Qhr QmF QgG Qkn.
Import BBCopy.
Import SourceSemantics.
Import BBPc QrF.
Import Qg8 QT1 QW0 Qco3 QsR Qbsy QBJ QZZ QbuN Qbuk Qbuq QRU QbFC QcLz QcM8 QbEz Qcm Q4F QcZ4 QcZ6 QcVi Qbc7 QbcA Qbc6 Qbug QbgH Qbu5 Q4Z QcZ9 Qbuf QbcB QcNF QcLl Q74 QcNC QbcE QbuQ QHE Qqf QVL QJb QcLi QcNB QcNK Qtj QcZF QbfA QbuT QbuW QbuU QLI QFk QE8 QLA QbO QbfR QbuY QcZ2 QY8 Qbub QJO QzQ QbuV Qbuc QJP QA3 Qbud QbgR Qbg8 Qat QAB QcZA QcZC QcZD QcZE QcZG QcZH QcZI QcZ3 QcZJ QcZ8 Qc1 QbR Qot Qjb QiA QfE Qk8 QuZ QyI Qg3 Q4Q QF7 Qe5 Qb9 QgD QbSZ Qmj Qh0 QeD Qy7 QcM Qet Qlk QVO QaP Qbs QbK Qcn QDw Qj5 QPa Qkh Qcs QRx QvN Qdu QkI QfJ Qwf Qa6 Qhv QtQ QbZ Qea Qa3 Qarf Qg1 Qmo Qpc Qfx QaI Qa5 Qb8 Qap QaA QaR Qao.
Import FrameIterationWork QjO Qbd.
Import Qbr Qp3 Qcw QbU Qeg QZ6 QbCW QbCa QbCZ Q8R QbCR QdY QbCg QbL Qom QAk Qc4 QaS.
Import ProtectedGlobal.
Import QaX QaT Qaw Qam Qaj QgU QaJ Qas QbX Qau Qfq Qa7 Qbb Qgi QfS QbZ4 QbsG Qbvf Qbvd QbZ3 Qbl7 QbYL QbiB QbiD QdU QZ QT Qan QaF QaG QbI QaN QQ QbF Qac Qai QJ.
Import Qab QY QN SiteTracker QcLA QyX QbF0.
Import Qah QG Qaa QzG Q5r QxS QxY QxG Qh3 Qer QbTC QuE QgA Q50 Qd0E Qbrt Qbru Qco4 QcZ7 QFG QD7 QG0 QG6 QG7 QHb QG5 QG8 QIE QKb Qsk.
Import Qsk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition deep_round {F}(x y:state 64 F)n:=(Ykfm(dec_clock x)y/\exists m,YeY y m/\m+98<=n) \/ (exists m l,frames x l/\frames y(Datatypes.S l) /\YeY y m/\m+196<=n) \/YLM x.
Definition from_deep {F}(s:state 64 F)ev:=N.min 196(Ybk s ev 64).
Definition less196 {F}(s:state 64 F)ev:=set_memory(fun a=>if w2n a=?w2n(ev+n2w 64)%w then panSem.Word(n2w(Ybk s ev 64-from_deep s ev))else if w2n a=?w2n(ev+n2w 192)%w then panSem.Word(n2w(Ybk s ev 192-(196-from_deep s ev)))else memory s a)s.
Lemma YkkQ {F}(s:state 64 F)ev:YH ev ->196<=spendable s ev ->spendable(less196 s ev)ev+196=spendable s ev.
Proof.
intros Fr Pos.
pose proof(Ykfq s ev 64)as B1;pose proof(Ykfq s ev 192)as B2.
assert(A:Ybk(less196 s ev)ev 64=Ybk s ev 64-from_deep s ev).
{ unfold Ybk at 1,Yj,less196;cbn[memory set_memory];rewrite N.eqb_refl,w2n_n2w;apply N.mod_small;lia. }
assert(B:Ybk(less196 s ev)ev 192=Ybk s ev 192-(196-from_deep s ev)).
{ unfold Ybk at 1,Yj,less196;cbn[memory set_memory].
rewrite(proj2(N.eqb_neq _ _)(slot_apart ev 192 64 Fr ltac:(lia)ltac:(lia)ltac:(lia))),N.eqb_refl,w2n_n2w;apply N.mod_small;lia. }
unfold spendable in*;rewrite A,B;unfold from_deep in*;lia.
Qed.
Lemma YkkR {F}(s x:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (Yd9(less196 s ev)x ev rec<->Yd9 s x ev rec).
Proof.
intros Fr Gap.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall a,YOo ev rec a ->memory(less196 s ev)a=memory s a).
{ intros a(Hit&_);unfold less196;cbn[memory set_memory].
assert(Ne:forall i,i=64 \/i=192 ->a<>(ev+n2w i)%w)by(intros i I;apply YUD;[exact(Ydyg ev rec a Gap Hit)|exact Top|destruct I as[->| ->];lia]).
destruct(w2n a=?w2n(ev+n2w 64)%w)eqn:Q;[apply N.eqb_eq in Q;exfalso;apply(Ne 64(or_introl eq_refl));apply(proj1(w2n_11 _ _));exact Q|].
destruct(w2n a=?w2n(ev+n2w 192)%w)eqn:R;[apply N.eqb_eq in R;exfalso;apply(Ne 192(or_intror eq_refl));apply(proj1(w2n_11 _ _));exact R|reflexivity]. }
split;intros H a Hit;[rewrite<-(Same a Hit)|rewrite(Same a Hit)];exact(H a Hit).
Qed.
Definition deep_launch {F}(a:state 64 F)ev rec z:=196<=spendable a ev/\Yml(less196 a ev)z ev rec.
Definition deep_result {F}(s t:state 64 F)ev rec:Prop:=Yd9 s t ev rec/\YdH t ev/\ ((YE t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev+100<=spendable s ev) \/exists child fresh kind msg,YE t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yjd t fresh ev rec kind msg/\YdH t child/\ spendable t ev+spendable t child+198<=spendable s ev).
Theorem deep_launch_credit {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:nested_frames origin stack((ev,rec)::tail) ->YaI s ev rec tail ->YE t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->YH child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->kind<>n2w 0 ->Yjd t fresh ev rec kind msg ->YdH t ev ->YdH t child ->Yd9 s t ev rec ->Ygn s ev rec=1 ->spendable t ev+spendable t child+198<=spendable s ev ->YDr s base n ->YCa t base/\(exists next,YeY t next/\next+196<=n) /\exists l,frames s l/\frames t(Datatypes.S l).
Proof.
intros Nest(Es&Rs&Spill)Et Rt Frame Room Below NZ Link Parent Child Obs On Drop(Input&e&r&A&C&Al&Ch&Kind).
unfold YE in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as<-;rewrite Rs in C;injection C as<-.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- destruct(YgB4 s t base ev rec Gap Ch Kind Obs)as(Old&Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _(proj1(proj2 Link))Parent Old).
unfold Yj;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:YWv tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaM _ _ _ Old)as(G&_);exact(YbTz parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:YgY t tail=YgY s tail).
{ apply(Y6z s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yqp s t ev rec _ _ Spill(proj1(YqF _ _ _ _ _ Nest))Obs)as End.
assert(N:n=YgY s((ev,rec)::tail)).
{ apply(YEp s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
split.
+exists(YgY t((child,fresh)::(ev,rec)::tail));split;[exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8|].
rewrite N.
change(spendable t child+1+Ygn t child fresh+ (spendable t ev+1+Ygn t ev rec+YgY t tail)+196<=spendable s ev+1+Ygn s ev rec+YgY s tail).
assert(Bit:forall f q,Ygn t f q<=1)by(intros;unfold Ygn;destruct(_&&_)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
+exists(List.length((ev,rec)::tail));split.
*exists ev,rec,((ev,rec)::tail);auto 8.
*exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
Qed.
Lemma YkkS {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->196<=spendable s ev ->Yml(less196 s ev)t ev rec ->deep_result s t ev rec.
Proof.
intros Fr Gap Pos(Obs&Len&Cases);pose proof(YkkQ s ev Fr Pos)as Eq.
split;[exact(proj1(YkkR s t ev rec Fr Gap)Obs)|split;[exact Len|]].
destruct Cases as[(A&B&C)|(child&fresh&kind&msg&A&B&C&D&E&G&H&I&J)].
- left;split;[exact A|split;[exact B|lia]].
- right;exists child,fresh,kind,msg.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H(conj I _))))))));lia.
Qed.
Theorem deep_launch_level input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX(dec_clock x))pc in eval en Yar=Some(ValWord(w2w byte)) ->YbX start x ->Y7 x ->Yli x ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->YeY x credit ->source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j -> (forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaB x ev rec ->Yh4 en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev -> (forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->deep_launch en ev rec z) /\ (forall z exn,evaluate(dispatcher,YaY en(w2w byte))=(Some(Exception(strlit "EvmErr")exn),z) ->YjUJ en u ev rec)) ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->deep_round x y credit.
Proof.
intros D start NR Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e Event _ _ _.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(proj1(YZ9 _ _)Pot)as(d&Input).
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Yka _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yka _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya7 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yh4 en ev rec).
{ refine(Ysb x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YE in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(N.lt_ge_cases(spendable x ev)100)as[Poor|Rich].
{ right;right;exists ev,rec;split;[exact Aligned|split;[exact Fr|split;[exact Gap|exact Poor]]]. }
assert(Em:empty_word x)by exact(YeQ input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yed x en ev eq_refl Buf)Fr Gap)as(Success&Failure).
destruct(YC6(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Chain:YaI(dec_clock x)ev rec tail)by exact(conj E(conj R(Qh3.YhJ x(dec_clock x)ev rec _ eq_refl Spill))).
assert(Stay:YjUJ en(Yl y)ev rec ->spendable y ev+100<=spendable(dec_clock x)ev ->deep_round x y credit).
{ intros(Obs&_&Et&Rt&_)Debit;left;split.
2:{ assert(Bit:Ygn y ev rec<=1)by(unfold Ygn;destruct(_&&_)%bool;lia).
destruct(YkfJ(dec_clock x)y ev rec tail origin stack credit 100 Nest Chain Et Rt Obs ltac:(change(spendable y ev+1+Ygn y ev rec+100<=spendable(dec_clock x)ev+1+Ygn(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia) (YKV x(dec_clock x)credit eq_refl eq_refl Pot))as(m&Pm&Le);exists m;split;[exact Pm|lia]. }
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
exact(conj Et(conj Rt Obs)). }
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YCe(dec_clock x)y j q(proj1 Mx)Run W Event).
- pose proof Event as(p1&z&rv&P1&F1&_&Body&Ez).
pose proof(YgI(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
destruct(Success z rv Body)as(Rich2&Res);change(Yml(less196 en ev)(Yl z)ev rec)in Res;rewrite<-Ez in Res.
destruct(YkkS en(Yl y)ev rec Fr Gap Rich2 Res)as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
+apply Stay;[refine(conj Obs(conj Len(conj Et(conj Rt _))));change(spendable(Yl y)ev<=spendable en ev);lia|exact Pay].
+right;left;destruct Meter as(base&c&Mt&_).
assert(c=credit)as ->by(exact(YEp x c credit(proj1 Mt)Pot)).
destruct(proj2(deep_launch_credit x y ev rec tail origin stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Mt))as((m&Pm&Le) &n0&Fx&Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
- pose proof Event as(p1&z&exn&P1&F1&_&Body&_).
pose proof(YgI(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
pose proof(Failure z exn Body)as Put;change(YjUJ en(Yl u)ev rec)in Put.
assert(End':Yl u=Yl y)by(rewrite End;reflexivity);rewrite End' in Put.
destruct Put as(Ob&Al2&Et&Rt&Sp);apply Stay;[exact(conj Ob(conj Al2(conj Et(conj Rt Sp))))|].
destruct(YfSR(dec_clock x)y(opcode_failed byte q h)j ev rec Mx Em Fr Gap Et Rt Run W Event NC)as[Keep0|Burn].
+exfalso;destruct Keep0 as(p2&u2&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfSU(Ybg(YaX(dec_clock x))pc)_ byte(proj1 Mx)Raise)as Revert.
exact(NR Revert).
+rewrite Burn;exact Rich.
Qed.
Definition range_deep_on(start:S)lower(Kind:S->S->N->Prop):=forall head x y,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->YbX start x ->Y7 x ->Yli x ->forall credit,YeY x credit ->forall j,source_work YF YR(dec_clock x)=Some j ->Kind(dec_clock x)y j ->forall e,YsQ(dec_clock x)y e ->YQt e ->YQH e=false ->YQl e=false ->deep_round x y credit.
Definition dispatch_deep {F}(a u:state 64 F)op ev rec:Prop:= (forall z rv,evaluate(dispatcher,YaY a(n2w op))=(Some(panSem.Return rv),z) ->deep_launch a ev rec z) /\ (forall z exn,evaluate(dispatcher,YaY a(n2w op))=(Some(Exception(strlit "EvmErr")exn),z) ->YjUJ a u ev rec).
Lemma deep_dispatch_intro {F}(a u:state 64 F)op ev rec:List.In op[240;241;242;244;245;250] ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->deep_launch a ev rec y) -> (forall h y exn,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->YrT a y ev rec) ->evaluate(Yz,a)=(None,u) ->dispatch_deep a u op ev rec.
Proof.
intros Kind Fe M Fr Gap Good Bad Call;split.
- refine(YjUP op a u _ Kind Fe M _ Good Call).
intros x z Same(Pos&Res);split;[exact Pos|change(Yml(less196 a ev)(Yl z)ev rec);rewrite Same;exact Res].
- exact(YjUO op a u ev rec Kind Fe M Fr Gap Bad Call).
Qed.
Definition deep_ready_at lower byte(a:S)ev rec:=forall u,evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yad a ev ->Y7 a ->YdH a ev ->dispatch_deep a u byte ev rec.
Theorem range_deep_level input ctxt s0 k lower byte:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in byte<>253 ->List.In byte YfP ->dispatch_ready byte(deep_ready_at lower byte)start lower ->range_deep_on start lower(Yv5 byte).
Proof.
intros D start NR Writer Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Loop.
refine(deep_launch_level input ctxt s0 k b x y credit j pc D ltac:(rewrite Byte;exact NR)Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(YUm input ctxt s0 k lower byte _ D Writer Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
rewrite<-Byte in Fields.
exact(Fields u Call ltac:(lia)Buf Arena(proj2 Al)).
Qed.
Theorem deep_creation_outcome input ctxt s0 k lower(s d result h t:S)second r ev rec bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,result) ->lower<=clock result ->YaK(w2n YG)(globals d) ->YaB s ev rec ->Yq1 r ->YH ev ->w2n rec+104<=w2n ev ->YmI s ev rec s -> (second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->YidB(less196 s ev)h t second ev rec r ->evaluate(creation_body second,h)=(r,t) ->forall ret,r=Some(panSem.Return ret) ->deep_launch s ev rec t.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run res0 Er.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Dispatch Via))as M.
destruct(YRe h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target Yjy[] (creation_body second)=Some(YDi second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yg9 _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(YAr _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+discriminate Er.
- destruct(YAr _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YE h ev)by(change(YE(Yl h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(QbuN.creation_charge_site h u second ev M Fr Path Act)as(next&AfterCharge&Early&Visit&V&Pay).
pose proof(YhBh s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w 2701131776).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start _ Yz M0 Base ltac:(vm_compute;reflexivity)Dispatch)as Scratch.
assert(ScratchH:Yb5 h Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:YhBv s h second ev rec).
{ destruct second;[exact(YhBw start s h ev rec M0 AtH Fr Gap)|].
refine(Yid8 start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(YiUf input ctxt s0 k lower d result h o ev rec Yjy(Yh guestFn_op_create)node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix& (Idx&Target) &_).
exact(Yi5W start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret(proj1 M0)AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(YidA start s d h u next pre second ev rec M0 AtH ScratchH(proj1(path_mapped _ _ _ _ M0 Dispatch))Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yl h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Pos:196<=spendable s ev)by lia.
pose proof(YkkQ s ev Fr Pos)as Less.
assert(Budget:spendable pre ev+2<=spendable(less196 s ev)ev)by lia.
split;[exact Pos|].
pose proof(Tail pre u ls rt mid Exec Eq Path Entry At Out(proj2(YkkR s pre ev rec Fr Gap)Seen)Len Budget)as Res.
rewrite Er in Res;exact Res.
Qed.
Lemma range_creation_deep input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->YdH a ev ->YidD a(w2n op)ev rec ->YjT5(less196 a ev)a(w2n op)ev rec ->dispatch_deep a u(w2n op)ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail Strict.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi8t a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Alloc:YaK(w2n YG)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:YcD bs tx msg fence first a ev)by exact(YfD bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Good:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yl e=Yl a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->Yq1 r ->forall ret,r=Some(panSem.Return ret) ->deep_launch a ev rec t).
{ intros e t r Handler Ea Eval Flow ret Er.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfF d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(deep_creation_outcome input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Strict d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval ret Er).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
assert(Bad:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yl e=Yl a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->Yq1 r ->YV9 a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfF d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(YidC input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(deep_dispatch_intro a u(w2n op)ev rec Kind _(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- rewrite Fetch;reflexivity.
- intros h z r Hit H Eval;exact(Good h z _ Hit H Eval(or_introl(ex_intro _ r eq_refl))r eq_refl).
- intros h z r Hit H Eval;exact(Bad h z _ Hit H Eval(or_intror(ex_intro _ r eq_refl))).
Qed.
Theorem range_creation_deeply input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->forall byte,(byte=240 \/byte=245) ->range_deep_on start lower(Yv5 byte).
Proof.
intros D start U P Warm Creates byte Which.
apply(range_deep_level input ctxt s0 k lower byte D ltac:(destruct Which as[->| ->];discriminate)).
{ unfold YfP;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap u' Body' Low Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same in*;rewrite<-E.
refine(range_creation_deep input ctxt s0 k lower D U P Warm Creates head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len _ _).
1:exact(YidH input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Gap(YidL a ev rec Gap(YidN input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YidQ a ev rec Fr Gap(YidU input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YidW input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(YidY a ev rec Gap(YidZ input ctxt s0 k a u lower ev rec D Site U P Body Low Fr Gap)))))))).
exact(YjT7 input ctxt s0 k lower(less196 a ev)a u(w2n op)ev rec D U P Site Body Low Gap(YjTA(less196 a ev)a ev rec Gap(YjTC input ctxt s0 k lower(less196 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTE(less196 a ev)a ev rec Fr Gap(YjTG input ctxt s0 k lower(less196 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTI input ctxt s0 k lower(less196 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTK(less196 a ev)a ev rec Gap(YjTM input ctxt s0 k(less196 a ev)a u lower ev rec D Site U P Body Low Fr Gap)))))))).
Qed.
Theorem created_level input ctxt s0 k cut(x y:S)n pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVa start cut ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<clock y ->YbX start x ->Y7 x ->Yli x ->YeY x n ->forall j,source_work YF YR(dec_clock x)=Some j ->~YbE(dec_clock x)y j -> (w2n b=240 \/w2n b=245) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->deep_round x y n.
Proof.
intros D start(Layout&U&P&Warm&Light&Paid&Made&Clean&Wide&Above&Flags)At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(C:panSem.code(dec_clock x)=Yi)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(YLR start x(proj1 M)At)as(head&Top&Past).
destruct(YaoV(dec_clock x)y j C Run W)as(e&Event&_&_).
assert(In:List.In(w2n b)Yg40)by(rewrite funded_residual_bytes_checked;cbn[List.In];destruct Which as[->| ->];auto 40).
assert(N82:w2n b<>82)by(destruct Which as[->| ->];discriminate).
assert(N83:w2n b<>83)by(destruct Which as[->| ->];discriminate).
assert(NR:w2n b<>253)by(destruct Which as[->| ->];discriminate).
pose proof(YjVd(dec_clock x)y e b pc j C Run W NC Event Pc Fetch)as Kind.
destruct(YjVc b In N82 N83 e Kind)as(Need&Push&Imm).
destruct(classic(Ysw(dec_clock x)b \/Ysj(dec_clock x)b))as[Short|Long].
- assert(Stay:Ykfm(dec_clock x)y)by(apply Ykfn;exact(Ykfa input ctxt s0 k b x y n j pc D In Short Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm)).
assert(Rule:charged_call start x y pc b).
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
assert(Case':Ysw en b \/Ysj en b)by exact Short.
destruct(YgDn en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
exact(YjU0 en z ev rec b rv In Case' Me Fr(proj1(proj1 Al))Body). }
destruct(charged_round input ctxt s0 k b x y n j pc D NR Pc Fetch Bank Meter At On Run Pot W NC Rule)as[(m&Pm&Le)|Poor]; [left;split;[exact Stay|exists m;split;[exact Pm|lia]]|right;right;exact Poor].
- refine(range_creation_deeply input ctxt s0 k(cut+1)D U P Warm Made _ Which head x y Top Past On Run Next Time Bank Arena Meter n Pot j W _ e Event Need Push Imm).
split;[exact NC|exists pc,b;split;[reflexivity|split;[exact Pc|split;[exact Fetch|split;intro H;apply Long;[left;exact H|right;exact H]]]]].
Qed.
End QLh.
Module Qn9.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qaw Qe7 QfA Qwh Qzn Qxd QeI.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 Qam Qah QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QC6 QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qac QyY Qht Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QN QFG QF7 QH0 QIK QxV QfS Qhh QaI Qap QaA.
Import QJ Qbd Qfr QbU FrameIterationWork Qcn Qlk.
Import QIQ QaR Qy7 Qgr QcN QcO Qdq Qfe Qwv Qcj QuZ Qp3 QFE Qas Qa3 QG8 QIE QKb Qki Qaq QHJ Qbf QtI Qdu QfU Qc6 QcL QfM QJ1 QLh QtY QpF Ql7 QsL Qsk Qtw.
Import QsL Qsk Qtw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition plain_calls f:=YtU f||arithmetic_reader 8 f.
Definition create_early:=Eval vm_compute in match before Yp5 100 early_table plain_calls[] (Yh guestFn_op_create)with Some n=>n|None=>0 end.
Definition create2_early:=Eval vm_compute in match before Yp5 100 early_table plain_calls[] (Yh guestFn_op_create2)with Some n=>n|None=>0 end.
Lemma create_early_checked:before Yp5 100 early_table plain_calls[] (Yh guestFn_op_create)=Some create_early.
Proof. vm_compute;reflexivity. Qed.
Lemma create2_early_checked:before Yp5 100 early_table plain_calls[] (Yh guestFn_op_create2)=Some create2_early.
Proof. vm_compute;reflexivity. Qed.
Theorem poor_opening {F} fn(h t:state 64 F)ev rec n r k:mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yh4 h ev rec ->spendable h ev<100 ->before Yp5 100 early_table plain_calls[] (Yh fn)=Some n ->evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YF(Yh fn)h=Some k ->k<=n.
Proof.
intros M Fr Gap Live Poor Quote Run Nt Paid.
assert(Sites:forall o site f args,plain_calls f=true ->YN site f args ->YhQ(Yh fn)h(YHY h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold plain_calls in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- refine(YjTo _ h ev rec M Fr Gap o site f args _ Here).
unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjTp _ h ev rec M o site f args Ch Here). }
refine(YkfD Yp5 100 early_table plain_calls(Yh fn)h ev(YHY h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h) (conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(Y5V h ev rec o x y Eq).
- intros o x W;exact(YjTl h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.QfU.Ydg3(Yh fn)h(YHY h ev rec o)(Y5V h ev rec o)(proj1 M)plain_calls(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
Definition create_cheap:=Eval vm_compute in N.max(YPJ 240+(4+create_early)) (YPJ 245+(4+create2_early)).
Lemma create_route_steps:Yf6(n2w 240:word 64)dispatcher=Some(YPJ 240,Some(Yki(strlit "op_create"))).
Proof. vm_compute;reflexivity. Qed.
Lemma create2_route_steps:Yf6(n2w 245:word 64)dispatcher=Some(YPJ 245,Some(Yki(strlit "op_create2"))).
Proof. vm_compute;reflexivity. Qed.
Lemma create_steps_bound:YPJ 240+(4+create_early)<=create_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma create2_steps_bound:YPJ 245+(4+create2_early)<=create_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_create_round input ctxt s0 k(x y:S)i j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR x ->evaluate(YR,x)=(None,y) ->source_work YF YR x=Some i ->~YbE x y i -> (w2n b=240 \/w2n b=245) ->eval x(Ybb(strlit "ev")0)=Some pc ->let en:=Ybg(YaX x)pc in eval en Yar=Some(ValWord(w2w b)) ->source_work YF dispatcher(YaY en(w2w b))=Some j ->YLM x ->j<=create_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev&rec&Al&Fr&Gap&Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yka _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlL x y i(proj1 Mx)Run W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaoT x y i(proj1 Mx)Run W)as[Clean|(p&b' &z&j2&P1&F1&J2&Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as<-.
pose proof(YgI x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ran:exists r,evaluate(dispatcher,YaY en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv&E&_)|(exn&h&E&_)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r&Ran&Nt).
assert(One:forall v f body n,w2n b=v ->Yf6(n2w v:word 64)dispatcher=Some(YPJ v,Some(Yki f)) ->FLOOKUP Yi f=Some([],(Yh body,One)) ->before Yp5 100 early_table plain_calls[] (Yh body)=Some n ->j<=YPJ v+(4+n)).
{ intros v f body n Byte Route Fn Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in*.
pose proof(YPt _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w v))))in*.
pose proof(Yly _ _ _ Route(YaY en(n2w v))eq_refl)as(_&Eq&Price).
rewrite Eq in Ran.
destruct(YaD YF(Yki f)(YaY en(n2w v)))as(l&L);rewrite L,J in Price.
assert(j=YPJ v+l)by exact(YkeD _ _ Price);subst j.
destruct(YkeH f _ _ z r l(Me:mapped(YaY en(n2w v)))Fn Ran Nt L)as(r' &u' &h' &E' &Nt' &H' &Le).
pose proof(poor_opening body h u' ev rec n r' h' (Me:mapped h)Fr Gap(Ysb x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
destruct In as[H|H].
- refine(N.le_trans _ _ _(One 240 _ _ _ H create_route_steps _ create_early_checked)create_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 245 _ _ _ H create2_route_steps _ create2_early_checked)create2_steps_bound).
vm_compute;reflexivity.
Qed.
  Definition YLQ root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245] /\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Theorem YkkT input ctxt s0 k rate cheap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjVq(set_clock(k+3)s0)1 ->YUF QG.entry_call start ->YLQ QG.entry_call start rate cheap ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->ledger_rounds QG.entry_call start YkgG 98 cheap rate.
Proof.
intros D start Prem Pay Split Cs Cc s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&Pot' &Fs& ->);pose proof(YEp s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y70 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y7Z).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YKM;[exact Run|discriminate]).
assert(On:Yan Yaq x=true)by(apply YLF;[exact Act|lia]).
assert(On':Yan Yaq y=true)by(apply YLF;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb7 x)by(rewrite Up;exact(Y56 3 _ _ _ _ At)).
destruct(YLR _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjVr _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YI7 s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YI7 y t i eq_refl eq_refl)).
destruct(YaD YF YR(dec_clock x))as(j2&W2).
destruct(classic(YbE(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkgI input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YvY x _ _ Fx Fa)as ->.
exists(m+98*N.of_nat l');split;[exists m,l';exact(conj Pm(conj(Back _ Fb)eq_refl))|].
right;lia. }
assert(NC:~YbE(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkgJ 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Arena:Y7 x).
{ destruct Drops as(_&U&P&_).
exact(Yma(set_clock(k+3)s0)x Yb7(1+1)Mu(Qaw.Yab _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YF3;exact Pc|].
rewrite Dx;change(Ybg(YaX(more 3(dec_clock s)))pc)with(more 3(Ybg(YaX(dec_clock s))pc));rewrite YF3;exact Fetch. }
pose proof(YkgF input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',YkgG t p' /\p'<=c+98*N.of_nat l).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+98*N.of_nat l);split;[exists m,l;exact(conj Pm(conj(Back _(Ygx _ x y l Bank Stay Fx))eq_refl))|lia].
- pose proof(YvY x _ _ Fx Fa)as<-.
exists(m2+98*N.of_nat(Datatypes.S l));split;[exists m2,(Datatypes.S l);exact(conj(YiA 3 t m2 Pm2)(conj(Back _ Fb)eq_refl))|lia]. }
assert(Cheap:j<=cheap ->exists p',YkgG t p' /\((p'<=c+98*N.of_nat l/\j+rate*room t<=cheap+rate*room s) \/p'+98<=c+98*N.of_nat l)).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[| |contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[84;85] \/(w2n b=240 \/w2n b=245))by(cbn[List.In]in In|- *;destruct In as[H|[H|[H|[H|[]]]]];symmetry in H;auto 6).
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
destruct Which as[In2|Which].
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+98*N.of_nat l);split;[exists m3,l;exact(conj Pm3(conj(Back _(Ygx _ x y l Bank Stay Fx))eq_refl))|right;lia].
+exfalso;pose proof(YgI(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoj in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yln 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+98*N.of_nat l);split;[exists m3,l;exact(conj(YiA 3 t m3 Pm3)(conj(Back _(Ygx _ x y l Bank Stay Fx))eq_refl))|right;lia].
+pose proof(YvY x _ _ Fx Fa)as<-.
exists(m3+98*N.of_nat(Datatypes.S l));split;[exists m3,(Datatypes.S l);exact(conj(YiA 3 t m3 Pm3)(conj(Back _ Fb)eq_refl))|right;lia].
+apply Cheap.
assert(Poor':YLM(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ysb x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
Qed.
  Theorem YkkU rate cheap dear:139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>YLQ QG.entry_call(set_clock k s0)rate cheap) ->Yjq YR dear ->YAy rate(Yh guestFn_run_frames) (ledger_total 98 cheap dear YCx(YCx+98)).
Proof.
intros Cs Cc Split Dear.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi Split)(Yae _ _(Yae _ _ Dear YkgK) (Yae _ _ YcE(YkfU _ 3(Yae _ _ YcE YeR)))))).
intros input ctxt s0 k((D&Rounds) & (Row&Fund) &Facts&Late&Meter&_).
unfold start_setup in D;unfold Ye7 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkfT input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YkgG 98 cheap dear rate ltac:(lia)Pay(YkkT input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc) (Ys1 rate _ _ YR dear YLt Row)_ _ _ Fund).
intros s t q Me G;exact(YkgH s t q Me G).
Qed.
Theorem YkkV:YjJ Yfe ->covered_starts(fun _ _ s0 k=>YLQ QG.entry_call(set_clock k s0)round_rate Ykf4).
Proof.
intro G;refine(Ybn _ _ _ G);intros input ctxt s0 k H s t j At M Heap E W.
exact(proj2(Ykf6 YR s(H s At)s t j(reached_root _ _)M Heap E W)).
Qed.
Definition YkkW:=Eval vm_compute in ledger_total 98 Ykf4 Ykew YCx(YCx+98).
Theorem YkkX:YjJ Yfe ->YAy round_rate(Yh guestFn_run_frames)YkkW.
Proof.
intro G;change YkkW with(ledger_total 98 Ykf4 Ykew YCx(YCx+98)).
refine(YkkU round_rate Ykf4 Ykew _ _(YkkV G) (YkgS G));vm_compute;discriminate.
Qed.
End Qn9.
Module QtG.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN Qgr QlF QAQ QaR QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QAR QBU QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QBd QB5 QBM QBR.
Import QzC QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw.
Import QiX QdW QDA Qf5 QcL.
Import words.
Import QDP.
Import QGX.
Definition YkkY n:=YiY[Yeu n]round_rate Yfe[84;85;240;245]paid_ranges.
Import QJl QcN.
Local Opaque Yi.
Lemma pre_entry {F} root(start:state 64 F)n:YbF round_rate root start run_body n ->Ycq round_rate root start(Yeu n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)Qxb.run_decl)). subst body.
exact(P s R M H).
Qed.
Local Opaque YiY Yb8 walk.
Definition YkkZ:N:=10941966071885925.
Lemma funded_check:Yei(YkkY pre_new)YkkZ=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition all_pairs:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YR s ->pairs_funded YR s).
End QtG.
Module Qw0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaj Qaf Qaq QT QN QJ QaN Qbp Qcz Qku SiteTracker Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Through.
Context {F:Type}(mark:prog 64->bool)(named allow:funname->bool).
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Local Abbreviation ok:=(excludes_site mark(fun f=>named f||allow f)).
Lemma Ykka(p:prog 64)(s:state 64 F)q u:ok p=true ->lchild p s q u ->ok q=true.
Proof.
intros O L;destruct L;cbn[excludes_site]in O;repeat rewrite andb_true_iff in O;try tauto.
- destruct(negb(bool_decide(w=n2w 0)));tauto.
- cbn[excludes_site];repeat rewrite andb_true_iff;tauto.
Qed.
Theorem Ykq(root:prog 64)(s:state 64 F)q u:code s=Yi ->ok root=true ->reached root s q u ->mark q=true ->exists f c x args b ls rt,named f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u.
Proof.
intros C O R Q.
assert(I:(lreach root s q u/\ok q=true) \/(excludes_site mark allow q=true/\code u=Yi) \/exists f c x args b ls rt,named f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u).
{ clear Q;induction R as[|p v q u R IH Edge];[left;split;[apply lr0|exact O]|].
destruct IH as[(L&K)|[(X&Cv)|(f&c&x&args&b&ls&rt&N&Lc&Here&En&In)]].
- destruct(YdMW _ _ _ _ Edge)as[Down|(f&args&ls&rt&Here&En& ->)].
+left;exact(conj(lrs _ _ _ _ _ _ L Down)(Ykka _ _ _ _ K Down)).
+pose proof(Yda _ _ _ _ C L)as Cv.
assert(A:named f||allow f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site]in K;apply andb_true_iff in K as[_ K].
- destruct o as[[? [[? [? ?]]|]]|];try(apply andb_true_iff in K as[K _]);exact K.
- apply andb_true_iff in K as[K _];exact K. }
destruct(named f)eqn:N.
*right;right;exists f,p,v,args,q,ls,rt;repeat split;try assumption;apply reached_root.
*right;left;split;[exact(YeL mark allow closed v f args q ls rt Cv En A)|exact Cv].
- right;left;split.
+exact(YBS mark allow closed p v q u Cv Edge X).
+exact(YJ _ _ Cv _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
- right;right;exists f,c,x,args,b,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ In Edge). }
destruct I as[(_&K)|[(X&_)|All]];[| |exact All].
- destruct q;cbn[excludes_site]in K;rewrite Q in K;discriminate K.
- destruct q;cbn[excludes_site]in X;rewrite Q in X;discriminate X.
Qed.
End Through.
Section Cut.
Context {F:Type}(site:prog 64->bool)(cut:prog 64->bool).
Hypothesis head_dec:forall k sh e a b,site(Dec k sh e a)=site(Dec k sh e b).
Hypothesis head_seq:forall p a b,site(Seq p a)=site(Seq p b).
Hypothesis head_call:forall k sh f args a b,site(DecCall k sh f args a)=site(DecCall k sh f args b).
Local Abbreviation free:=(excludes_site site(fun _=>true)).
Lemma Y3j(p:prog 64):free p=true ->site p=false.
Proof. destruct p;cbn[excludes_site];rewrite andb_true_iff,negb_true_iff;tauto. Qed.
Lemma Y3k(p:prog 64)(s:state 64 F)q u:free p=true ->lreach p s q u ->free q=true.
Proof.
intros O L;induction L as[|a v q u L IH Down];[exact O|].
destruct Down;cbn[excludes_site]in IH;repeat rewrite andb_true_iff in IH;try tauto.
- destruct(negb(bool_decide(w=n2w 0)));tauto.
- cbn[excludes_site];repeat rewrite andb_true_iff;tauto.
Qed.
Lemma YZs(p:prog 64)(s:state 64 F)q u:lreach p s q u ->(q=p/\u=s) \/exists a v,lchild p s a v/\lreach a v q u.
Proof.
induction 1 as[|a v q u L IH Down];[left;auto|].
destruct IH as[(-> & ->)|(b&w&E&Later)];right.
- exists q,u;split;[exact Down|apply lr0].
- exists b,w;split;[exact E|exact(lrs _ _ _ _ _ _ Later Down)].
Qed.
Theorem Ykkb(p target:prog 64):prefix_target cut[]p=Some target ->free(before_mark cut p)=true ->forall(s:state 64 F)q u,site q=true ->lreach p s q u ->exists v,caller_path cut target v p s/\lreach target v q u.
Proof.
induction p;intros T O st q u Q L;cbn[prefix_target]in T;match type of T with context[if cut ?x then _ else _]=>destruct(cut x)eqn:Cut end;try solve[injection T as<-;exists st;split;[apply at_mark;exact Cut|exact L]];try discriminate T;cbn[before_mark]in O;rewrite Cut in O;cbn[excludes_site]in O;repeat rewrite andb_true_iff in O;rewrite negb_true_iff in O;destruct(YZs _ _ _ _ L)as[(-> &_)|(a&v&E&Later)].
- rewrite(head_dec _ _ _ _ p)in O;destruct O;congruence.
- inversion E;subst;cbn in T.
match goal with H:eval st _=Some _|-_=>pose proof H as Ev end.
destruct(IHp T(proj2 O)_ _ _ Q Later)as(w&Path&In).
exists w;split;[eapply after_dec;eauto|exact In].
- rewrite(head_seq _ _ p2)in O;destruct O as(O&_);congruence.
- destruct(_&&_)%bool in T;[|discriminate T];destruct O as(_&O1&O2).
inversion E;subst.
+exfalso;pose proof(Y3j _(Y3k _ _ _ _ O1 Later));congruence.
+match goal with H:evaluate(_,st)=(None,_) |-_=>pose proof H as Ev end.
destruct(IHp2 T O2 _ _ _ Q Later)as(w&Path&In).
exists w;split;[eapply after_seq;eauto|exact In].
- rewrite(head_call _ _ _ _ _ p)in O;destruct O;congruence.
- inversion E;subst;cbn in T.
destruct(IHp T(proj2(proj2 O))_ _ _ Q Later)as(w&Path&In).
exists w;split;[eapply after_bind;eauto|exact In].
Qed.
  Corollary cut_state(p target:prog 64)(s:state 64 F)q u:prefix_target cut[]p=Some target ->free(before_mark cut p)=true ->site q=true ->lreach p s q u ->exists v pre,lreach target v q u/\caller_path cut target v p s/\reached p s target v/\evaluate(before_mark cut p,s)=(None,pre) /\Yx pre=Yx v.
Proof.
intros T O Q L;destruct(Ykkb p target T O s q u Q L)as(v&Path&In).
destruct(YfM _ _ _ _ _ Path)as(pre&Run&Same).
exists v,pre;exact(conj In(conj Path(conj(cut_path_reaches _ _ _ _ _ Path)(conj Run Same)))).
Qed.
End Cut.
  Definition Yl9(names:list funname)(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>existsb(fun g=>bool_decide(g=f))names|_=>false end.
Lemma YvH names c f args:YN c f args ->existsb(fun g=>bool_decide(g=f))names=true ->Yl9 names c=true.
Proof. intros H N;destruct c;cbn in H;try contradiction;destruct H as[->_];exact N. Qed.
End Qw0.
Module QdMJ.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QBZ Qlm QqG QZ QT QkW Qaw QaF Qaa Qao Qbp Qah Qkt Qqf QQ QfH Qax Qac Qai Qgq Qaq QJ QfU QY QN QkG SiteTracker QG QdY Qox QcLU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykkc {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhQ(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yw5 _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdM8 start a Yz lower site' x args Map(Qaw.Yab _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKv(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSf(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YXU(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
split.
- refine(Yfwo x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia)Cap Gm _(proj1 Ix)).
intros addr A;apply Outside;unfold Yx2;lia.
- apply(Yjm x z ev);[| |exact(proj2 Ix)].
+change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+intros i I;unfold Ynv in I;unfold Yj;apply Outside;unfold Yx2;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdMJ.
Module QdMK.
  Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QKa QBZ Qlm QqG QT QcLU QkW Qaw QaF Qao Qbp Qah QQ QfH Qac Q0p Qai Qgq Qaq QJ Q6w QfU Qps QY QnA QN QkG SiteTracker Qds QG Qox QcRV. Import QdMJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykkd {ow} input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhQ(before_mark mark body)h(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
pose proof(Ykkc input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yw5 _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdM8 start a Yz lower site' x args Map(Qaw.Yab _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKv(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YXU(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSf(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia.
}
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia.
}
destruct(YiJx a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz&Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1(proj1(proj1 Ix))))Idx)_ _ Dom Byte Keep)).
+intros key I;cbn[YmO List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(YiN a x z _ _ _ _ _ _ Pack _).
apply YhNr;[|intros b _ L;exact(Keep b L)].
intros X R;refine(Yjg x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[Yy1 List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdMK.
Module Q0i.
  Import Classical.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Q1B Q2b QUU QEN Qa3D.
Import Base.
Import QSX Qat.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Qf1 QmF.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo Qeg QoA QiQ QeN QqB Qom.
Import list.
Import Qp5.
Import ffi.
Import Qnr Qr6 QhS Qbb Qgv QhC QhK QnV QK1 QaF QO7 QCE QT QjF QbJ Qbd QrT QlW QGW Qab QG Qa6 Qau QJ Qbp QN Qaq Qao QkW QbO QsJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YFd {ow} {F}(a u e x z:state 64 F)mark body site f args p ls rt r lower:reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->reached(before_mark mark body)e site x ->YN site f args ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->lower<=clock z/\reached Yz a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
assert(Rp:reached Yz a p(set_locals ls(dec_clock x)))by exact(reached_child _ _ _ _ _ _ R'(YO5 x site' f args p ls rt H' Enter)).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End Q0i.
Module QdML.
  Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qbw QY8 QgW QxL QKa QdU Qb3 QeB QT QU QkL QcLK QFk QB0 QcLS QcMm Qyq Qan QaF Qao Qbp Qgy Qkt Qtp QsJ QQ QbO QfH Qac Qai Qaq QJ QcNW QcRE Q6w QfU QY QN QkG Qdm SiteTracker QG Qae QcRT. Import Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Ykke {ow} input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Ytf Yc4) ->reached YbT en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YIZ h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhQ root h(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Bank&Quiet&Words&Ix&Pack)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YO5 x site _ args p ls rt Here Enter)).
- exact(proj2(YFd a u h x z Ytf Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)).
}
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route.
}
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8Y h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKV x child bs pl rows n bo arr tx log builder msg fence first(YiAP h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal.
}
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QY8.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjZ(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yeg x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdU.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Ycf x c _ _ _ _ _ _(Qb3.Ya3 x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qkt.qbb o ev rec z).
{ refine(Yi3s input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Yp9 o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))).
}
destruct(Yfo x ev rec(proj1(proj1 Bank)))as(sp&Sp&LowSp&Hi).
destruct(Yi3Z input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post&High).
destruct(YiJx a e o x z ev rec Fr Gap Bank Bz(fun q H=>High q ltac:(lia)ltac:(lia))Quiet Words)as(Q&W).
pose proof(proj1(YX1 input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit(proj1 Tc)J))as Order.
refine(conj Bz(conj Q(conj W(conj(YiK5 z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(YiN a x z _ _ _ _ _ _ Pack _).
refine(YiN x c z _ _ _ _ _ _(Yph x c _ _ _ _ _ _ eq_refl)_).
exact(YiK7 input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End QdML.
Module QdMM.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QjC QT Qao QbFD Qbp QS7 QQ Qbd Q9s Qdc Qac Qai Qaf Qaq QJ Qab QN QkG QG QaT Qak QT5 QsJ Qkt QaF SiteTracker QfU QcLR QcLg QcLh Qbca QfH Qfn QbO QgS QY QnN Qan QaL QU Qtp QcLi. Import Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykkf {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->YU3(before_mark mark body)h(strlit "account_deployable")deploy_seed ->YhQ(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YFd a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4T input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yp9 o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QdMM.
Module QdMN.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbcE QVL QT QcLu QkL QcLi QcLj QcLR QcLv QcLm Q74 QaF Qbp QQ QbO Qac Qai Qkz QJ QjZ QY QN SiteTracker QG QcLw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Ykkg {ow} input ctxt s0 k lower(a u s:S)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->Yi4h s ev ->YU3(before_mark gc_m2 Yhq)s(strlit "account_deployable")deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgXz,YgY3 in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(Yi5E input ctxt s0 k lower w z b l ty val D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M) (Yi4j s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in*.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &_&_&_&_&_&child&_&Active).
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5J child q x site args Mq Active Rest Here)as(G&Names& ->).
apply Yi4Y.
exact(Yi4k x(strlit "account_deployable")p ls rt(Yh guestFn_account_deployable)Mx(Yi5F q x child Post Active G Names)ltac:(vm_compute;reflexivity)Enter).
Qed.
End QdMN.
Module QdMO.
  Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qbw QbcE QVL QgW QKa Qb3 QT QU QkL QcLi QcMl QcLw QcLv QcLm QcMd QcLl Q74 Qla Qcq QaF Qao Qbp QaG QaU Qtj QsJ QQ QbO QfH Qac Qai Qbn Qkz Qaq QJ Qab QcRO QcRP QcRR Q6w Qbv QfU QjZ QY QN QkG SiteTracker QG QcRS. Import QdMM QdMN Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Ykkh {ow} input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)s(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi4h s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F.
}
pose proof(Ykkf input ctxt s0 k lower a u s o ev rec gc_m2 Yhq site args D U P Site R DRun Low M Fr Gap Here(Ykkg input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YFd a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgXz,YgY3 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YE w ev).
{ destruct(Yi4c s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YE;rewrite(f_equal globals Exit:globals w=globals endw), (YYd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKP input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5J ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKQ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf x en bs tx msg fence first ca(Ya3 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(YiKS(fun _ _=>True)input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass&High).
destruct(Yi8X input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_&Post&_).
destruct(YiJx a e o x z ev rec Fr Gap Ix0 Iz(fun h H=>High h ltac:(lia))Quiet Words)as(Q&WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(YiN a x z _ _ _ _ _ _ Pack _).
exact(YiN x en z _ _ _ _ _ _(Yph x en _ _ _ _ _ _ eq_refl)Pass).
Qed.
End QdMO.
Module QdMP.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw QY8 QbgH QdU Qb3 Qku QZ QT QkL QcM2 QcMb QcMc Q74 QaF Qaa Qao QaG Qtj QQ QbO Qac QyU QVb QT5 Q0p Qai QJ Qab QY QN QG Qa6.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QSf Qlf QbeB QcM0 QgW QcLm Qla QcMd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ykki {ow} input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->Y73 h ev bs tx msg fence first ->reached YbT h Yhq w ->Yi4e w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->Yi8B w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHl true x tx addr).
{ destruct(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygl x bs tx addr(proj2(proj2 Ix))(Yi5L x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res.
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ymg bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya3 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)).
}
destruct(Yi5r input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(YfE z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi4f w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Ykv w msg 152).
{ apply(Y6F z w msg Frame);apply Linked;apply(Y6F x c msg eq_refl).
refine(Yi5Z h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia.
}
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(YtR c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YE x ev);unfold YE;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi87 Yi89 warming_closed YbT warming_spine h w Yhq(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YejA(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Ycf z w bs tx msg fence first ca(Ya3 z w _ _ _ _ _ Frame) (Ycf c z bs tx msg fence first ca Move(Ycf x c bs tx msg fence first ca(Ya3 x c _ _ _ _ _ eq_refl) (YTI h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMm c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|split].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymg bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya3 z w _ _ _ _ _ Frame X(Move X R)).
}
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
}
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YJZ input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
End QdMP.
Module QdMQ.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT Qoo QaF Qao Qbp Qkt Qtp QQ QbO Qbd Qac Qai Qaq QJ QY QN QkG QG Qak QT5 QfU SiteTracker QcLR.
Import alignment.
Import QcLj. Import Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Ykkj {ow} input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->YU3(before_mark mark body)h(strlit "is_account_alive")Y8p ->YhQ(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YFd a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yp9 o x _ ev rec eq_refl Ix).
destruct(Yfo _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4V input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QdMQ.
Module QdMR.
  Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qbw QVL QgW QKa Qb3 QT QU QcLe QkL Q7s QcLj QcLm QcMd QcLl Q74 Qoo Qla QaF Qao Qbp QaU Qtj QsJ QQ Qac Qai Qkz Qaq QJ Qab QcRG Q6w QcRI QcRN QfU QjZ QY QN QkG SiteTracker QG QcRO. Import QdMQ Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Ykkk {ow} input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->YhQ(before_mark gc_m2 Yhq)s(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi4h s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F.
}
pose proof(Ykkj input ctxt s0 k lower a u s o ev rec gc_m2 Yhq site args D U P Site R DRun Low M Fr Gap Here(Yi4m s ev M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YFd a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Ygf _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
}
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body).
}
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf w en bs tx msg fence first ca(Ya3 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiK9(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
pose proof(proj1(Yi4P input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia)Index Cx Addr))as Post.
destruct(YiJx a e o w z ev rec Fr Gap Ix0 Iz(fun q H=>High q ltac:(lia))Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiN a w z _ _ _ _ _ _ Pack _).
exact(YiN w en z _ _ _ _ _ _(Yph w en _ _ _ _ _ _ eq_refl)Pass).
Qed.
End QdMR.
Module QdMS.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QjC QT QU Qoo Qao QbFD Qbp QS7 Qtp QQ Qbd Q9s Qdc Qac Qai Qaf Qaq QJ QgS Qab QY QaL QN QkG QG Qak QcLQ QT5 QsJ Qkt QaF SiteTracker QfU QcLR. Import Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykkl {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->YU3(before_mark mark body)h(strlit "get_account")Y8p ->YhQ(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YFd a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yp9 o x _ ev rec eq_refl Ix).
destruct(Yfo _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi3U input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QdMS.
Module QdMT.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw Q9p QY8 QKa QbgH QdU QGb QT QkL QcLR QcM2 QcMb QcMf Qoo Qan QaF QbL Qao Qbp QaG Qgy QfJ Qkt QQ Qa9 Qac QyU QVb QT5 Qai Qaq QJ QcPS QfU QY QN QkG SiteTracker QG Qak.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Q6w. Import QdMS Q0i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykkm {ow} input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YE h ev ->empty_word h ->Yd2 h bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YN site(strlit "get_account")args ->YhQ(before_mark gc_m1 YbT)h(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(Ix0&Quiet&Words&Index&Pack)Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(Ykkl input ctxt s0 k lower a u h o ev rec gc_m1 YbT site args Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
}
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi85 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YFd a u h x z gc_m1 YbT site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
assert(Phase:YHl true x tx addr).
{ destruct(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(Ygl x bs tx addr(proj2(proj2 Index))(Yi5L x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res.
}
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymg bs tx msg fence first h c addr(Yvk h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(Yi5r input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_&Post&_).
destruct(Yfo x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(YJZ input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Sp ltac:(lia)ltac:(lia)U P Body Lz).
}
destruct(YiJx a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiN a x z _ _ _ _ _ _ Pack _).
refine(YiN x c z _ _ _ _ _ _(Yph x c _ _ _ _ _ _ eq_refl)_).
exact(YiFW(fun _ _=>True)input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(Yw7 bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic).
Qed.
End QdMT.
Module QdMU.
  Import Qda QS4 QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw Q9p QY8 QGC QbgH QdU Qat QT QkL Q7s QcMb Qoo Qan QaF QbL Qao Qbp QaG Qah QaE Qgy Qbm QQ Qa9 Qt5 Qod Qac QyU Qai Qaq QJ Qb0 QcOQ QBc Q6w QTr QcPS QfU QnN QY QN SiteTracker QG Qak QlU Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QcTl. Import Q0i QdMT.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykkn {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YE h ev ->empty_word h ->Yd2 h bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YN site(strlit "get_account")args ->YhQ(before_mark gc_m1 YbT)h(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(Ykkm input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&_).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi85 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YFd a u h x z gc_m1 YbT site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymg bs tx msg fence first h c addr(Yvk h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(YQ guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr/\ Yfm c bs addr \/Yfr c tx 8 20 addr/\Yfr c bs 72 20 addr).
{ destruct(Yw7 bs tx msg fence first c addr Kc(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Ygl c bs tx addr(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YpH c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left].
}
destruct(YiQw input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items addr rv ws item kb Decl M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Lz)as(Post&Next).
split.
2:{ exact(Ycg a x z bs tx Snap(Ycg x c z bs tx(Yd3 x x c bs tx eq_refl(Yji x bs tx)) (Y3n input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor(proj1 Ic)addr Mode Addr))).
}
split.
+exact(proj1(YiFW sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(Yw7 bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma Ykko {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->evaluate(before_mark gc_m1 YbT,h)=(r,t) ->YaZ r ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r Y0V(proj1 YiCk)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(Ykkn sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QdMU.
Module QdMV.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdU Qcz QuH QjN QBu QkL Q7s Qao Qbp QaE QaU QDn Qbm QaN QQ Qac Qaq QJ Qab Qaj QBc QcTl QcOP QfU QN QTF Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QcTm. Import QdMU.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Live:=(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Local Lemma creation_registered_stage(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Live y) ->Yjs YLU(YGn arm)yes=true -> (forall u,reached YbT en yes u ->forall site f args,arm f=true ->YN site f args ->YhQ yes u Live site f args) ->reached YbT en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached YbT en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached YbT en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEy _ _ _ Cut _ _ _ _ _ _ Root Run).
}
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity.
}
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaZ v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu.
}
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
End TrackCache.
End QdMV.
Module QdMW.
  Import QcTk Qda QOR QaC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw Qbf QVL QgW Qb3 QbcQ Qat QT QU QkL QcLm QcMd QcLl Q74 Qoo Qan QaF Qao Qbp Qah QaE Qgy Qtj QQ QbO Qac Qai Qkz Qaq QJ Qb0 Qab QcRO QcRG QBc QcTm QcTn QmG QRX QfU QjZ QY QN QkG SiteTracker QG QlU Qkf Qau.
Import Parameters SourceSemantics.
Import extra.
Import QcTo. Import QdMP Q0i QdMR QdMV.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Theorem created_alive_rows_placed input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YlT x bs tx msg fence first target(Ycf en x _ _ _ _ _ _(Ya3 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
destruct(YiRG input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_intror(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgYN input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiQu input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Layout Sponge target(or_intror(conj Kp Kb))eq_refl Cache Place).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Ycg en x _ bs tx(Yd3 en en x bs tx eq_refl(Yji en bs tx))_).
refine(Ycg x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(Yd3 y last st bs tx eq_refl _)end.
refine(Y3u y _ bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data).
}
apply(Y49 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Lemma Ykkp {ow} sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->YhQ(before_mark gc_m2 Yhq)s(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(Ykkk input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YFd a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Ygf _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
}
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body).
}
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf w en bs tx msg fence first ca(Ya3 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiK9(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)ca ws item items D Site Rp U P Lz Floor Before After Work Index Addr Cx(conj Rows Place)Body)as((Next&Post) &Step).
split;[|exact(Ycg a w z bs tx Snap(Ycg w en z bs tx(Yd3 w w en bs tx eq_refl(Yji w bs tx))Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
End TrackCache.
End QdMW.
Module QdMX.
  Import QS4 Qda.
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbw QbcE QbaH QVL QgW Qbca Qb3 Qat QT QU QkL QcLv QcM2 QcLm QcMd QcLl Q74 Qla Qan Qcq QaF Qao QSf Qbp QaG Qah QaE Qgy QaU Qtj QsJ QQ QbO Qa9 QfH Qac Qai Qbn Qkz Qaf Qaq QJ Qb0 Qab QcTj QcRP QcRS QBc QcTo QTr QcPS Qbv QfU Qfn QnN QjZ QY QN QkG SiteTracker QG QdV QcR QP7 QlU Qkf Qau QcTp. Import Q0i QdMO QdMW.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof.
reflexivity.
Qed.
Local Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycf en e bs tx msg fence first target(Ya3 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi5r input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Ycf e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWf mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YMm e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlT e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(YiQv input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items target value ws item kb D Origin Map Sys(reached_trans _ _ _ _ _ _ Sub ReadSite)U P(conj Place Rows)Before After Sponge Work(or_intror(conj Tx Bl))eq_refl Get ltac:(lia))as(Placed&Next).
pose proof(YiFW sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
assert(Px:Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiR7 cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Sys(reached_trans _ _ _ _ _ _ Sub Post)Work Before After U P Tail ltac:(lia)Sx Floor Sponge Key(YoG mid x _ _ _ _ eq_refl Bk)Ixx Px)as(Last&Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(Y3n input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge(proj1 Ie)target(or_intror(conj Tx Bl))eq_refl)as Read.
exact(Yd3 en last z bs tx Frame(Ycg en x last bs tx(Yd3 en mid x bs tx eq_refl(Ycg en e mid bs tx(Yd3 en en e bs tx eq_refl(Yji en bs tx))Read))Snap)).
}
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma Ykkq {ow} sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)s(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(Ykkh input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YFd a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgXz,YgY3 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YE w ev).
{ destruct(Yi4c s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YE;rewrite(f_equal globals Exit:globals w=globals endw), (YYd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKP input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5J ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKQ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf x en bs tx msg fence first ca(Ya3 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first D(fun p u=>Y9D input ctxt s0 k a p u D Site)Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ycg a x z bs tx Snap(Ycg x en z bs tx(Yd3 x x en bs tx eq_refl(Yji x bs tx))Step))).
Qed.
End TrackCache.
End QdMX.
Module QdMY.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbcE QHE QVL QxL QJb QdU QeB QT QkL QcMl QcNC QcN9 QcMh QcMq Qb3d QaF Qao QQ QbO Qbd Qac QyU Q0p Qai QJ QcNW QY QN QG.
Import extra.
Import QcOf.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem Ykkr {ow} msg input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped en ->reached YbT en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbT en Yhq w ->evaluate(Yuy,w)=(None,s) ->YiDN msg a s) ->exists child,YIZ t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8S en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgXz,YgY3 in E,Path.
destruct(Qb3d.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye3X _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiDP msg input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi8g ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiDO msg a q x ev Post Active Gas Names)as X.
unfold YG7 in PathX,Reach.
destruct(Ye3X _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3d.YUh _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiDQ msg input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QdMY.
Module QdMZ.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QjC Qbw QY8 QVL QgW QUl QbeB QbgH QdU Qb3 Qku QZ QT QU QkL QcM2 Q4Z QFk QcNE QcM0 QcMi QcMb QcLl QcMc Q74 Qla Qlf QaF Qaa Qao QSf QaG Qvg Qtj QQ QbO Qac QyU QVb QT5 Q0p Qai QJ Qab Qaj QcNW QcOf QY QN Qdm QG Qae Qbs Qa6 QcOg.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Ykks {ow} input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YKN a h ev bs tx msg fence first ->reached YbT h Yhq w ->Yi4e w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->YiDS msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHl true x tx addr).
{ destruct(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygl x bs tx addr(proj2(proj2 Ix))(Yi5L x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res.
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ymg bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya3 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)).
}
destruct(Yi5r input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(YfE z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi4f w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Ykv w msg 152).
{ apply(Y6F z w msg Frame);apply Linked;apply(Y6F x c msg eq_refl).
refine(Yi5Z h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia.
}
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(YtR c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YE x ev);unfold YE;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi87 Yi89 warming_closed YbT warming_spine h w Yhq(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YejA(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Ycf z w bs tx msg fence first ca(Ya3 z w _ _ _ _ _ Frame) (Ycf c z bs tx msg fence first ca Move(Ycf x c bs tx msg fence first ca(Ya3 x c _ _ _ _ _ eq_refl) (YTI h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMm c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|].
split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymg bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya3 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yn x hp);unfold Yn;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia.
}
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Ysn h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yeg z w _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi3X input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(Y0W input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Contract Floor Body ltac:(lia))).
}
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
}
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YJZ input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
End QdMZ.
Module QdMa.
  Import QcVq Qda.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qbw QY8 QgW QxL QdU Qb3 QeB Qat QT QU QkL Q4Z QB0 QcMm Qyq QcMd Qla QaF Qao Qbp QaE QaU QsJ QQ QbO QfH Qac Qai Qaq QJ Qb0 Qab QcNW QcRT QBc QcTp QcOf QcOg QfU QY QN Qdm SiteTracker QG Qay QlU Qkf Qau QcVr. Import Q0i QdML QdMX QdMY QdMZ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Ykkt {ow} sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Ytf Yc4) ->reached YbT en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YIZ h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhQ root h(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(Ykke input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YO5 x site _ args p ls rt Here Enter)).
- exact(proj2(YFd a u h x z Ytf Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)).
}
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route.
}
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8Y h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKV x child bs pl rows n bo arr tx log builder msg fence first(YiAP h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal.
}
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QY8.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjZ(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yeg x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdU.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Ycf x c _ _ _ _ _ _(Qb3.Ya3 x c _ _ _ _ _ eq_refl)Created)).
destruct(YiV6 cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ycg a x z bs tx Snap(Ycg x c z bs tx(Yd3 x x c bs tx eq_refl(Yji x bs tx))Step))).
Qed.
End TrackCache.
End QdMa.
Module QdMb.
  Import Qda Qtk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QgW QLm Qcz QuH Qat QBZ QjN Qku Qlm QqG QT QU QkL Q7s Q4Z Qyq QcLW QkW Qaw Qla QaF Qao Qbp Qah QaE QaU QDn Qbm QaN QQ QfH Qac Qai Qgq Qaq QJ Qb0 Qab Qaj QcRV QBc QcVr QcOT QmM QfU QY QN QkG SiteTracker QG Qay QTF Qox Qkf Qau QcVs. Import QdMK QdMa.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ytf Yc4).
Lemma Ykku {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhQ(before_mark mark body)h(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(Ykkd input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yw5 _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdM8 start a Yz lower site' x args Map(Qaw.Yab _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKv(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YXU(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSf(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia.
}
split;[|exact(Ycg a x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(YiQ5 cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x(set_locals ls(dec_clock x))z(YC1 x(set_locals ls(dec_clock x))eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.
End TrackCache.
End QdMb.
Module QdMc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QgW QxL QzQ QNu QKf QJb QAB QdU Qb3 QeB QZ QT QU QkL QLI QE8 QB0 QLA QOI Qyq QbZ QaF Qao Qbj QaG Qah QQ QbO Qac QyU Qai QJ Qab QBa QY QnA QN QG Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics SourceAllocation.
Import lemmas.
Import extra.
Import QU7 Qvz Qlm QqG Qox Qax Qbd Qbl QcNW SiteTracker QjZ Qkz Qaq Qjl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma marker_reach(s x:S)k f g q c:code s=Yi ->FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->lreach(DecCall k One f[]q)s c x ->YN c(strlit "start_child")YfxB ->exists v,FLOOKUP(globals s)g=Some v/\lreach q(set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))))c x/\ reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s)))).
Proof.
intros C Fn L Here.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[_ E];discriminate E. }
assert(Step:reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)z)))by exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run];eexists;split;[exact E|split;[exact Tail|exact Step]].
Qed.
Lemma message_reach(x w:S)c ev sp fp ca sender:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->lreach Y7f x c w ->YN c(strlit "start_child")YfxB ->exists m,reached Y7f x c w/\ Ya w(strlit "cm")m/\Ya w(strlit "contract_address")ca/\ Ya w(strlit "child_mark")sp/\Ya w(strlit "child_mem_mark")fp/\ memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\ globals w=globals x|+ (strlit "scratch_ptr",ValWord m) /\ Yj w m 16=panSem.Word sender/\Yj w m 32=panSem.Word ca/\ Yj w m 152=Yj x ev 168/\Yj w m 160=Yj x ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory w a=memory x a).
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark L Here.
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKv(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(Ygg8 x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd3J en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)as(m& -> &Valid&Low&High&A&B).
destruct(YgLF en t fp sp gas bank sender ca(ValWord m) (proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YSf en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YXU en t fp sp gas bank(ValWord m) (proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
assert(w=set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)).
{ destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- inversion In as[|p1 s1 q1 u1 Before Step];subst;[reflexivity|exfalso].
assert(Stop:forall p2 s2,lreach Yio(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t))p2 s2 ->p2=Yio).
{ clear;intros p2 s2 R;induction R as[|p s q u R IH Down];[reflexivity|rewrite IH in Down;inversion Down]. }
rewrite(Stop _ _ Before)in Step;inversion Step.
- exfalso;inversion In as[|p1 s1 q1 u1 Before Step];subst;[contradiction Here|].
assert(Stop:forall p2 s2,lreach(panLang.Return(panLang.Const(n2w 1)))z p2 s2 ->p2=panLang.Return(panLang.Const(n2w 1))).
{ clear;intros p2 s2 R;induction R as[|p s q u R IH Down];[reflexivity|rewrite IH in Down;inversion Down]. }
rewrite(Stop _ _ Before)in Step;inversion Step. }
subst w;exists m;split;[exact Visit|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B _)))))))).
intros a H;apply Outside;unfold Yx2;lia.
Qed.
Theorem site_contract_for msg input ctxt s0 k lower(d s w:S)ev rec c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->late_run lower Yz d ->YIZ s ev msg ->YaB s ev rec ->lreach Yc4 s c w ->YN c(strlit "start_child")YfxB ->Ywk w msg.
Proof.
intros D start U P Root Rd Late I Stack L Here.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq Y1H(nonce_tail false))))s c w)in L.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(v&V&Sh&L1)];[contradiction Here|].
set(x:=set_var(strlit "reservoir")v s)in L1.
assert(X:reached Yc4 s(Seq store(YOn false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact Sh]]. }
assert(G:YgYX ev store)by(apply YgYa;vm_compute;reflexivity).
pose proof(proj1(proj1 Stack))as A.
assert(Lx:Y1j s x).
{ intros k0 I0;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I0 as[->| ->];reflexivity. }
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Write&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(G x y None M A(or_introl eq_refl)Write)as(Gas0&Loc0).
pose proof(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))as Path.
assert(Names:Y1j s y)by(intros k0 I0;exact(eq_trans(Loc0 eq_refl k0 I0)(Lx k0 I0))).
assert(Gas:gas_step s y ev)by exact Gas0.
destruct(YiAP s y ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yew _ _ _ _ _ L2)as[(-> &_)|[Bad|(after&Call&L3)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(Ydi y after None _ _ Call)as(pc&l&sh&rv&fin& (vs&Args&Lookup&Tick) &Nonce&Out&Loc).
assert(Enter:QJ.entry_call y(strlit "increment_nonce")QY8.sender_args pc l sh)by(exists vs;auto).
cbn[QY8.sender_args extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Nonce with evaluate(_,?z)=_=>set(en:=z)in*end.
assert(Site:reached(YOn false)y(Yh guestFn_increment_nonce)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter]. }
assert(Next:reached(YOn false)y(nonce_tail false)after).
{ eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]. }
assert(Init:Yl en=Yl y)by reflexivity.
assert(Arg:Ya en(strlit "addr")sender)by reflexivity.
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(late_reached _ _ _ _ _ Late Visit _ _ Nonce)as Time.
destruct(YoA y en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Ycf y en _ _ _ _ _ _(Ya3 y en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals y);exact J).
destruct(Yi99 input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce Time)as(Tf&Keep).
destruct(YoA fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Ycf en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
pose proof(path_mapped _ _ _ _ M Pa)as Ma.
pose proof Stack as((_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YE in A.
assert(Keys:forall name,List.In name[strlit "ev";strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals after)name=FLOOKUP(globals s)name).
{ pose proof(proj1 Gas)as Gs.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals y),Gs;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi3n en fin sp rv Me Spe Nonce name ltac:(cbn in H|- *;tauto)),(f_equal globals Init:globals en=globals y),Gs;reflexivity. }
assert(Ea:FLOOKUP(globals after)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact A).
assert(Sa:FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
assert(Cla:Ya after(strlit "contract_address")ca)by(unfold Ya;rewrite Loc;exact Ca).
assert(Sna:Ya after(strlit "sender_address")sender)by(unfold Ya;rewrite Loc;exact Addr).
assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je. }
assert(Ra:Ycv bs tx msg fence first after sender).
{ destruct Read as[Sep|R];[now left|right].
exact(Ycf fin after _ _ _ _ _ _(Ya3 fin after _ _ _ _ _ Out) (Ycf en fin _ _ _ _ _ _ Keep R)). }
rewrite creation_tail_shape in L3.
destruct(marker_reach after w(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c(proj1 Ma)ltac:(vm_compute;reflexivity)L3 Here)as(v1&Read1&L4&R4).
rewrite Sa in Read1;injection Read1 as<-.
lazymatch type of L4 with lreach _ ?z _ _=>set(a1:=z)in*end.
assert(M1:mapped a1)by exact Ma.
destruct(marker_reach a1 w(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c(proj1 M1)ltac:(vm_compute;reflexivity)L4 Here)as(v2&Read2&L5&R5).
change(FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some v2)in Read2;rewrite Fa in Read2;injection Read2 as<-.
lazymatch type of L5 with lreach _ ?z _ _=>set(a2:=z)in*end.
assert(M2:mapped a2)by exact Ma.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(message_reach a2 w c ev sp fp ca sender M2 Ea Sa Fa Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(unfold a2,a1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cla)ltac:(unfold a2,a1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Sna)ltac:(unfold a2,a1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold a2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)L5 Here)as(m&Visit2&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&B1&B2&Outside).
assert(NextW:reached(nonce_tail false)after c w)by exact(reached_trans _ _ _ _ _ _ R4(reached_trans _ _ _ _ _ _ R5 Visit2)).
change(globals w=globals after|+ (strlit "scratch_ptr",ValWord m))in Gl.
change(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory w a=memory after a)in Outside.
assert(KeepW:Ycc after w bs tx msg fence first).
{ intros owns R.
refine(Yjg after w bs tx msg fence first owns R(YbJ _ _ _ _ NextW) (reached_byte_order _ _ _ _ NextW)_ _).
- intros k0 In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(YggD after w _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp NextW Ta Gl Low Outside) (conj _(conj Floor(conj Cm(conj To(conj(Ycf after w _ _ _ _ _ _ KeepW Ka)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact Ja. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Ra as[Sep|R];[now left|right;exact(Ycf after w _ _ _ _ _ _ KeepW R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
End QdMc.
Module QdMd.
Import QcVq Qtk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import HostMemory.
Import extra.
Import Qbw QY8 QgW QxL QdU Qb3 QeB Qat QT QkL Q4Z QcMm Qyq QcMd QaF Qao Qbp QaE QsJ QQ QbO Qac Qai Qaq QJ Qb0 Qab QcNW QcTe QcRT QBc QcTp QcOf QmM QcOg QY QN Qdm SiteTracker QG Qay.
Import QlU Qkf Qau.
Import SourceSemantics.
Import QcVr Q0i QdLQ QhM Qjl QdLM.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma one_local f name(vs:list(panSem.v 64))pc ls sh expected rt:FLOOKUP Yi f=Some([(name,One)],(expected,rt)) ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->forall k,k<>name ->FLOOKUP ls k=None.
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:A;[|discriminate].
intros[= <- <- <-]k Other;apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct vs as[|v[|v' vs]];try discriminate A.
- inversion Shape.
- change(FLOOKUP(FEMPTY|+ (name,v))k=None);rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
- inversion Shape as[|x y xs ys E Tail];subst x y xs ys;inversion Tail.
Qed.
  Theorem sender_nonce_destroys {ow} sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Ytf Yc4) ->reached YbT en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YIZ h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->forall x p ls rt,lreach root h site x ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x ->QJ.entry_call x(strlit "increment_nonce")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt Route(Live&Bundle&Snap)Enter.
destruct(evaluate(p,set_locals ls(dec_clock x)))as[r z]eqn:Body.
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YO5 x site _ args p ls rt Here Enter)).
- exact(proj2(YFd a u h x z Ytf Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
assert(Late:late_run lower p(set_locals ls(dec_clock x))).
{ intros r0 t0 Run;pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Run)as Bound;lia. }
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8Y h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKV x child bs pl rows n bo arr tx log builder msg fence first(YiAP h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);pose proof(one_local _ _ _ _ _ _ _ _ Fn Lookup)as Only;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QY8.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yeg x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Kc:QdU.Ycv bs tx msg fence first c sender).
{ destruct Key as[Sep|Created];[now left|right].
exact(Ycf x c _ _ _ _ _ _(Qb3.Ya3 x c _ _ _ _ _ eq_refl)Created). }
assert(Shaped:amount_shaped c).
{ split;[|split];intros v V.
- pose proof(Only(strlit "amount")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "amount")=Some v)in V;congruence.
- pose proof(Only(strlit "h")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "h")=Some v)in V;congruence.
- exact(code_hash_word input ctxt s0 k _ c D(reached_trans _ _ _ _ _ _ Site Visit)v V). }
exact(nonce_pinned_destroys cacheTag sel ws kb input ctxt s0 k a c sender lower bs pl rows n bo arr tx log buf msg fence first D Work High Site Visit U P Mx Shaped Tc Addr Kc J Floor Late(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle)).
Qed.
End TrackCache.
End QdMd.
Module QdMe.
Import Qtk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QLm Qat QT QkL Q7s Q4Z Qyq QcLW Qao Qbp QaN Qgq Qaq QJ Qab QcRV QBc QcVr QcOT QmM QN SiteTracker Qkf Qau QcVs.
Import Ast HostMemory.
Import QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn QmG.
Import QcVq QY8 QdU Qat QT QkL QcMm Qao QbO Qaq QJ Qab QcRT QcTp QcOf QN QlU Qau QcVr.
Import QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QBu QcOP Q7s QcLW Qyq Qkf Qbp QBc QcTo QcOT QcOg QcNW QcMd Q4Z QAB QjZ Qkz SiteTracker Qav Qw0 QdMc QdMd Qjl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Fixpoint always_ends(p:prog 64):bool:=match p with|panLang.Return _|Raise _ _=>true|Seq _ b=>always_ends b|Dec _ _ _ b|DecCall _ _ _ _ b=>always_ends b|If _ a b=>always_ends a&&always_ends b|_=>false end.
Lemma always_ends_sound p:always_ends p=true ->forall(s t:S),evaluate(p,s)<>(None,t).
Proof.
induction p;intros K st t Run;cbn[always_ends]in K;try discriminate K;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- destruct(eval st _)in Run;[|discriminate Run];destruct(bool_decide _)in Run;[|discriminate Run].
match type of Run with context[evaluate(p,?z)]=>destruct(evaluate(p,z))as[r z1]eqn:B end;injection Run as ->_;exact(IHp K _ _ B).
- destruct(evaluate(p1,st))as[[r|]z];[discriminate Run|exact(IHp2 K _ _ Run)].
- apply andb_true_iff in K as[K1 K2];destruct(eval st _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(IHp1 K1 _ _ Run)|exact(IHp2 K2 _ _ Run)].
- destruct(OPT_MMAP _ _)in Run;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[lx qx]]|]in Run;[|discriminate Run].
destruct(clock st=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[[| | | |v| |]|]z]in Run;try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
match type of Run with context[evaluate(p,?z)]=>destruct(evaluate(p,z))as[r z1]eqn:B end;injection Run as ->_;exact(IHp K _ _ B).
- repeat match type of Run with context[match ?c with _=>_ end]=>destruct c end;discriminate Run.
- destruct(eval st _)in Run;[|discriminate Run];repeat(match type of Run with context[if ?c then _ else _]=>destruct c|context[match ?c with _=>_ end]=>destruct c end;try discriminate Run).
Qed.
Lemma passed_skip c a(s t:S):always_ends a=true ->evaluate(If c a panLang.Skip,s)=(None,t) ->t=s.
Proof.
intros K Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s c)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exfalso;exact(always_ends_sound a K _ _ Run)|rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity].
Qed.
Local Abbreviation creation_calls:=(Yl9[strlit "increment_nonce";strlit "start_child"]).
Local Abbreviation nonce_only:=(Yl9[strlit "increment_nonce"]).
Local Abbreviation child_only:=(Yl9[strlit "start_child"]).
Local Abbreviation free m:=(excludes_site m(fun _=>true)).
Definition nonce_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "increment_nonce")|_=>false end.
Example generic_shape:free creation_calls(before_mark gc_m1 YbT)=true/\free creation_calls YfXf=true/\ free creation_calls(before_mark gc_m2 Yhq)=true/\free child_only gc_col=true/\free nonce_only(nonce_tail true)=true/\free nonce_only(nonce_tail false)=true/\ free child_only(before_mark Ytf Yc4)=true/\free nonce_only(before_mark nonce_cut Yc4)=true/\ always_ends YfXf=true/\always_ends gc_col=true/\ prefix_target nonce_cut[]Yc4=Some(YOn false) /\gc_col=YOn true/\ Yjs YLU(YGn(fun _=>false))(before_mark nonce_cut Yc4)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma free_site(m:prog 64->bool)p(s:S)q x:free m p=true ->lreach p s q x ->m q=true ->False.
Proof. intros O L Q;pose proof(Y3j m m q(Y3k m m p s q x O L));congruence. Qed.
Lemma lone_call o f a(s:S)q x:match o with Some(_,Some _)=>False|_=>True end ->lreach(panLang.Call o f a)s q x ->q=panLang.Call o f a/\x=s.
Proof.
intros Plain L;induction L as[|p v q u L IH Down];[auto|exfalso].
destruct(IH)as[-> ->];inversion Down;subst;exact Plain.
Qed.
Lemma nonce_first hit(s:S)c x args:lreach(YOn hit)s c x ->YN c(strlit "increment_nonce")args ->c=Y1H/\x=s.
Proof.
intros L Here;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- refine(lone_call _ _ _ _ _ _ _ In);exact Logic.I.
- exfalso;refine(free_site nonce_only _ _ _ _ _ In(YvH[strlit "increment_nonce"]_ _ _ Here eq_refl)).
destruct generic_shape as(_&_&_&_&A&B&_);destruct hit;[exact A|exact B].
Qed.
End QdMe.
Module QOc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qam QbfR QlR Qhg QT QU QE8 QcLc QcOX QDp QAI QJ Qab Qbl QN QcN6 QdU.
Import lemmas.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QZ QT QU Qc1 QQ QAI Qab QN.
Import QaH QaM Qam Qbl SiteTracker QjZ Qav Qkz Qaq QlR QDp Qnb Qhg Qa2 Qne QJ Qa5v Qa6 Qw0 QdMe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation root:=(Yh guestFn_start_child).
Definition start_calls:=Yl9(List.map strlit["destroy_storage";"increment_nonce";"frame_start"]).
Example start_shape:root=Dec(strlit "csnap")One(panLang.Const(n2w 0))(Seq YgJ(Seq(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)(Seq panLang.Skip Yfw))) /\ excludes_site start_calls(fun _=>true)(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)=true/\ Yfw=Seq(panLang.Call(Some(None,None))(strlit "frame_open")Y5I)Ynp.
Proof. split;[|split];[reflexivity|vm_compute;reflexivity|reflexivity]. Qed.
Lemma guard_passed {F}(s t:state 64 F):evaluate(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end,s)=(None,t) ->t=s.
Proof.
intros Run;cbn[Yh guestFn_start_child body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?c]=>destruct(eval s c)as[[[w]| |]|]in Run;try discriminate Run end.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;repeat match type of Run with context[match ?c with _=>_ end]=>destruct c end;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity.
Qed.
Lemma skipped {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity. Qed.
Theorem start_walk {F}(e x:state 64 F)c:lreach root e c x ->start_calls c=true -> (lreach YgJ(Yi0 e)c x/\reached root e YgJ(Yi0 e)) \/exists z,evaluate(YgJ,Yi0 e)=(None,z) /\reached root e YgJ(Yi0 e) /\reached root e Yfw z/\lreach Yfw z c x.
Proof.
intros L Want;destruct start_shape as(Shape&Guard&_).
assert(P:reached root e YgJ(Yi0 e)).
{ rewrite Shape at 1;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(B:reached root e(Seq YgJ(Seq(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)(Seq panLang.Skip Yfw)))(Yi0 e)).
{ rewrite Shape at 1;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
rewrite Shape in L at 1.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(v&V&_&L1)];[discriminate Want|].
injection V as<-;change(set_var(strlit "csnap")(ValWord(n2w 0))e)with(Yi0 e)in L1.
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[In|(z&Run&L2)]];[discriminate Want|left;exact(conj In P)|right].
pose proof(reached_child _ _ _ _ _ _ B(seq_right_run _ _ _ _ Run))as R2.
exists z;split;[exact Run|split;[exact P|]].
destruct(Yew _ _ _ _ _ L2)as[(-> &_)|[Bad|(z1&Run1&L3)]];[discriminate Want| |].
{ exfalso;pose proof(Y3j start_calls start_calls c(Y3k start_calls start_calls _ _ c x Guard Bad));congruence. }
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run1))as R3.
pose proof(guard_passed _ _ Run1)as ->.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[Bad|(z2&Run2&L4)]];[discriminate Want| |].
{ exfalso;pose proof(Y3j start_calls start_calls c(Y3k start_calls start_calls panLang.Skip _ c x eq_refl Bad));congruence. }
pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ _ _ Run2))as R4.
pose proof(skipped _ _ Run2)as ->.
exact(conj R4 L4).
Qed.
Lemma plain_call {F} o f a(s:state 64 F)q x:match o with Some(_,Some _)=>False|_=>True end ->lreach(panLang.Call o f a)s q x ->q=panLang.Call o f a/\x=s.
Proof.
intros Plain L;induction L as[|p v q u L IH Down];[auto|exfalso].
destruct(IH)as[-> ->];inversion Down;subst;exact Plain.
Qed.
Lemma fill_walk {F} fields:forall(s x:state 64 F)c args rec,mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) -> (forall off key,List.In(off,key)fields ->off<104/\exists w,Ya s key w) ->lreach(fill_resume fields)s c x ->YN c(strlit "frame_start")args ->mapped x/\globals x=globals s/\args=[] /\(forall a,~YJ4 rec a ->memory x a=memory s a) /\ Yawv fields s x rec.
Proof.
induction fields as[|[off key]rest IH];intros s x c args rec M Rec Keys L Here.
- change(lreach(Seq(Call(Some(None,None))(strlit "frame_start")[])(panLang.Return(panLang.Const(n2w 0))))s c x)in L.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl)].
assert(E:c=Call(Some(None,None))(strlit "frame_start")[] /\x=s)by(refine(plain_call _ _ _ _ _ _ _ In);exact Logic.I).
destruct E as(-> & ->);destruct Here as[_ Ar];split;[exact M|split;[reflexivity|split;[exact(eq_sym Ar)|split;[reflexivity|intros slot H;reflexivity]]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
change(lreach(Seq(Store(YfK(strlit "cur_cont")off)(Var Local key))(fill_resume rest))s c x)in L.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[Bad|(u&Put&Tail)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl)|].
destruct(YbS s u _(Var Local key)_ w(YdJ _ _ _ _ Rec)W Put)as(_&Cell&Other).
destruct(Ybl _ _ _ _ Put)as(Lu&Gu).
destruct(IH u x c args rec(YI _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))as(Mx&Gx&Ar&Upper&Fields).
+intros i k H;destruct(Keys i k(or_intror H))as(Rb&y&X);split;[exact Rb|exists y;unfold Ya;rewrite Lu;exact X].
+exact Tail.
+exact Here.
+split;[exact Mx|split;[exact(eq_trans Gx Gu)|split;[exact Ar|split]]].
*intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
*intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
-- intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
-- destruct(N.eqb_spec off slot)as[->|Diff].
++intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as<-;exact Cell.
++rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(Ydy rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence.
Qed.
  Theorem resume_walk {F}(s x:state 64 F)c args rec:mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiX s(strlit "csnap"::YfT) ->lreach Ynp s c x ->YN c(strlit "frame_start")args ->mapped x/\globals x=globals s/\args=[] /\(forall a,~YJ4 rec a ->memory x a=memory s a) /\ (forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yj x rec k=Yj s rec k).
Proof.
intros Map Rec Keys L Here;pose proof(proj1 Map)as C.
change(lreach(Seq panLang.Skip(Seq panLang.Skip Yawu))s c x)in L.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[Bad|(s1&Run1&L1)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl)|].
pose proof(skipped _ _ Run1)as ->.
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[Bad|(s2&Run2&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl)|].
pose proof(skipped _ _ Run2)as ->.
change(lreach(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](fill_resume YJ3))s c x)in L2.
destruct(Yf9 _ _ _ _ _ _ _ _ L2)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E _];discriminate E. }
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:J in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
destruct v0 as[[w]|fs|ty fs];try discriminate Ty.
lazymatch type of Tail with lreach _ ?y _ _=>set(u:=y)in*end.
assert(Ks:forall off key,List.In(off,key)YJ3 ->off<104/\exists y,Ya u key y).
{ intros off key In;cbn[YJ3 List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfT List.map List.In];clear;repeat(first[left;reflexivity|right])))as(y&X);exists y end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(fill_walk YJ3 u x c args rec Map Rec Ks Tail Here)as(Mx&Gx&Ar&Upper&Fields).
refine(conj Mx(conj Gx(conj Ar(conj Upper _)))).
intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
  Theorem open_walk {F}(z x:state 64 F)m kd ev rec c args:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->lreach Yfw z c x ->YN c(strlit "frame_start")args ->exists en opened child cr,reached Yfw z(Yh guestFn_frame_open)en/\Yl en=Yl z/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")kd/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ mapped x/\globals x=globals opened/\args=[] /\ FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\Yjd x cr ev rec kd m/\(forall a,~YJ4 cr a ->memory x a=memory opened a).
Proof.
intros M Cm Kind Sc Ev Cur L Here.
rewrite(proj2(proj2 start_shape))in L|-*.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[Bad|(ready&Run&Rest)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl)|].
destruct(Ydi z ready None _ _ Run)as(p&ls&sh&frame&opened&Enter&Open&B&Lr).
change(locals ready=locals z)in Lr.
assert(Path:reached(Seq(panLang.Call(Some(None,None))(strlit "frame_open")Y5I)Ynp)z p(set_locals ls(dec_clock z)))by exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter)).
destruct Enter as(vs&Args&Look&_).
cbn[Y5I extra.OPT_MMAP eval]in Args;rewrite Cm,Kind in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yadk in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Open with evaluate(_,?y)=_=>set(en:=y)in*end.
assert(Me:mapped en)by exact M.
assert(Msg:Ya en(strlit "msg")m)by reflexivity.
assert(Tag:Ya en(strlit "kind")kd)by reflexivity.
destruct(Y5h en opened ev rec kd m frame(proj1 Me)Ev Cur Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbPh en opened ev kd m _ Me Ev(ex_intro _ rec Cur)Tag Msg Open)as(c1&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YI _ _ _ _ Open Me)).
assert(Sr:YiX ready(strlit "csnap"::YfT))by(unfold YiX,Ya;rewrite Lr;exact Sc).
destruct(resume_walk ready x c args cr Mr ltac:(rewrite G;exact C)Sr Rest Here)as(Mx&Gx&Ar&Upper&Links).
rewrite G in Gx.
exists en,opened,child,cr.
refine(conj Path(conj eq_refl(conj Msg(conj Tag(conj Open(conj Mx(conj Gx(conj Ar _)))))))).
rewrite Gx;refine(conj Act(conj C(conj Gap(conj _ _)))).
- unfold Yjd.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yj x cr j=Yj opened cr j).
{ intros j J;rewrite(Links j J);unfold Yj;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto.
- intros a H;rewrite(Upper a H);now rewrite W.
Qed.
Lemma prologue_walk {F}(s x:state 64 F)c args:lreach(Yh guestFn_frame_start)s c x ->YN c(strlit "frame_prologue")args ->Yl x=Yl s/\args=[].
Proof.
intros L Here;cbn[Yh guestFn_frame_start body]in L.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(v&_&_&L1)];[contradiction Here|].
destruct(YmB _ _ _ _ _ _ _ L1)as[(-> &_)|(v1&_&_&L2)];[contradiction Here|].
destruct(Yew _ _ _ _ _ L2)as[(-> &_)|[In|(z&_&Bad)]];[contradiction Here| |exfalso;exact(Ygf _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(YZs _ _ _ _ In)as[(-> & ->)|(a&y&Down&Later)].
- split;[reflexivity|exact(eq_sym(proj2 Here))].
- exfalso;inversion Down;subst;exact(Ygf _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)).
Qed.
End QOc.
Module QOu.
Import lemmas.
Import asm.
Import HostMemory.
Import QdU QmG QFC.
Import SiteTracker Qab QrB QpX Qdu Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QBK QKx Qb3 QFw Qgf QeB Qat QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QQ QbO Qa9 Qac Qai Qbn Qdh QdD Qzj Qaf QsM QJ Qb0 QHx QY QN Qar Qdm QG Qay Qbx QlU Qkf Qau Qtk Ql9 Qjz QJJ Qra QIx QhM QCK QIX Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
    Definition prologue_users:list funname:=[strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "clear_account_preserving_balance";strlit "create_ether";strlit "create_finish";strlit "depth0_prepare";strlit "destroy_account";strlit "destroy_storage";strlit "execute_block";strlit "frame_start";strlit "generic_call";strlit "generic_create";strlit "increment_nonce";strlit "main";strlit "modify_state_commit";strlit "process_checked_system_transaction";strlit "process_create_message";strlit "process_general_purpose_requests";strlit "process_message";strlit "process_message_call";strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals";strlit "run_attempt";strlit "set_account_balance";strlit "set_code";strlit "set_delegation";strlit "start_child";strlit "verify_stateless_new_payload"].
Definition prologue_family:=Eval vm_compute in Yob prologue.
Definition prologue_reach f:=in_list prologue_family f&&negb(in_list prologue_users f).
Example prologue_destroy_table:forallb(YtM[strlit "move_ether"]Yll prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_destroy_root:Qav.excludes_site Yll prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_destroys {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiO en msg ->cheap_destroys prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(cheap_through[strlit "move_ether"]prologue_reach prologue en prologue_destroy_table prologue_destroy_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(Yhqw en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
  Theorem prologue_destroys buf ws X kb input ctxt s0 k lower en ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Ydh cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya5 start ws ->Step en ->late_run lower prologue en ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yh9 en bs tx anchor fence first sender) -> (YcL bs recipient \/Yh9 en bs tx anchor fence first recipient) ->cheap_destroys prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good QdE.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(cheap_through[strlit "move_ether"]prologue_reach prologue en prologue_destroy_table prologue_destroy_root(YJ _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QKx.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y33 en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycm en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeg en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(Yuh en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycc en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcL block key \/Yh9 en block tx anchor fence first key ->YcL block key \/Yh9 m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YoM en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:Ydh cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(Yvv cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YsA j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(transfer_destroys_any input ctxt s0 k ws item inner m lower buf address(Yrz tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End QOu.
Module QCL.
Import byte.
Import QIh Qaj QmG QFC QrB Qsx QpX Qdu Qav QdD QlU Qkf Qau QCK Qcq Qc1 Qjq QgE QpT Qjm Qk6 Qxp Qjt Qx2 QMf Qps Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat QcP Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL Qa0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qaa Qao Qbj QaG Qah Qvg QQ Qac QyU Qai QJ Qab QBa QY QnA QN Qdm QG Qae Qba Qra QHl QIx QN2 QMD Qag Qch QcK QxH Qb3 QEF Qaf Qhg QAI Qnb Qa2 Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI Qas Qjz QbO.
Import Qw0 QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Definition more_users(l:list funname):list funname:=List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)).
  Definition storage_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "destroy_storage"].
Definition safe f:=negb(in_list storage_users f).
Example safe_closed:forallb(YaG Yll safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cheap_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site Yll(fun f=>named names f||safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys root s.
Proof.
intros C O All e At.
destruct(Ykq Yll(named names)safe safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma open_geometry(s opened entry:S)m K ev rec child cr:mapped s ->Y7 s ->empty_word s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ya s(strlit "msg")m ->Ya s(strlit "kind")K ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) -> (forall a,~YJ4 cr a ->memory entry a=memory opened a) ->YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\ Yj entry child 112=panSem.Word m/\ (forall a,w2n m<=w2n a ->memory entry a=memory s a) /\ (forall a,w2n a<scratchStart ->memory entry a=memory s a) /\ (forall hp,Yn s hp ->Yn entry hp) /\ Yek(w2n cr)(globals entry) /\Yhu entry child(cr+n2w 103)%w.
Proof.
intros M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Em Fr Ev Prev Ptr Room Before Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaH s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:Yq0 s)by(exists rec;exact Prev).
pose proof(YHr s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybs s m 120)Open)as CodeRoom.
destruct(Y7x s opened ev fp m _(proj1 M)Ev Fp Ptr Floor Low Before Fr Open)as(c& [= <-] &Child&_).
pose proof(YHW s opened _ M(ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord))))Open Logic.I)as Post.
destruct(YVx s opened ev K m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybs s m 120)CodeRoom Open Post)as(cc&rc& [= <-] &_&Cur&Bottom&Gap&_).
rewrite G,Cur in C;injection C as<-.
destruct(YVa s opened ev K m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybs s m 120)CodeRoom(Ybs s m 40)(Ybs s m 48)Open)as(ch&Preserve& [= <-] &_&Cut&Cell&_).
destruct(YWT s opened ev K m hp fp m _ M Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ev Cont Kind Msg Open)as(Ho&Heap&_).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yo in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj High(conj _ _))))))).
- unfold Yj;rewrite Above;[exact Cell|rewrite Yo by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i&I& ->);rewrite Yo in A by lia;lia].
- split.
2:{ split.
- destruct(YbV4 s opened ev K m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybs s m 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite G;exists fp0,sp0;auto.
- destruct(YfR5 s opened ev K m fp m(ValWord child)M Ev Cont Kind Msg Fp Ptr Floor Low ltac:(destruct Ord as(_&_&_&_&Ceiling&_);exact Ceiling)Open)as(ch&cr0& [= <-] &_&C0&_&_&Fresh).
rewrite Cur in C0;injection C0 as<-.
apply(Yuq opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i&I& ->);rewrite !Yo in Later by lia;lia. }
intros q H;unfold Yn in*;rewrite Hp in H;injection H as<-;rewrite G;exact Ho.
Qed.
Lemma entry_tables(pre opened entry:S)child bs pl rows n bo arr tx log builder msg fence first:mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->evaluate(Yh guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened -> (forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->Ybw pre bs pl rows n bo arr tx log builder msg fence first ->YnX pre entry bs tx msg fence first/\ Ybw entry bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low(R&Ix&Fld&Links).
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C Check].
rewrite G,(Yap key _ C(Yh guestFn_frame_open,pre) (proj1 M)Check _ _ Open);reflexivity. }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a)by(intros;apply Low;lia).
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yn;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(Ysn pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yjg pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[Qa0.tx_rows List.In];tauto.
- split;[exact Tables|].
+assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite G,(YbP _ _(YbL _ 10)_ Check pre opened _(proj1 M)Open);reflexivity.
Qed.
Lemma frame_start_cheap(entry:S):code entry=Yi -> (forall p,reached Yia entry prologue p ->Yl p=Yl entry ->cheap_destroys prologue p) ->cheap_destroys Yia entry.
Proof.
intros C All.
refine(cheap_lexical[strlit "frame_prologue"]Yia entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qch.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
  Definition open_facts(z x:S)m child:=mapped x/\YE x child/\YH child/\Yj x child 112=panSem.Word m/\ (forall a,w2n m<=w2n a ->memory x a=memory z a) /\(forall a,w2n a<scratchStart ->memory x a=memory z a) /\ (forall hp,Yn z hp ->Yn x hp) /\ exists op opened,Yl op=Yl z/\mapped op/\evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) /\globals x=globals opened.
Theorem open_cheap(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfw z prologue p ->open_facts z p m child ->cheap_destroys prologue p) ->cheap_destroys Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(cheap_lexical[strlit "frame_start"]Yfw z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yia)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_cheap;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YE;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Lemma quad_same(D:word 64->Prop)(f g:word 64->word_lab 64)a st1 st2:(forall j,j<4 ->g(a+n2w(8*j))%w=f(a+n2w(8*j))%w) ->mem_load(Comb[One;One;One;One])a D g st1=mem_load(Comb[One;One;One;One])a D f st2.
Proof.
intros H.
assert(E0:g a=f a)by(pose proof(H 0 ltac:(lia))as Z;change(8*0)with 0 in Z;rewrite !(proj1 WORD_ADD_0)in Z;exact Z).
pose proof(H 1 ltac:(lia))as E1;pose proof(H 2 ltac:(lia))as E2;pose proof(H 3 ltac:(lia))as E3.
change(8*1)with 8 in E1;change(8*2)with 16 in E2;change(8*3)with 24 in E3.
assert(A2:(a+n2w 8+n2w 8)%w=(a+n2w 16)%w)by(rewrite<-WORD_ADD_ASSOC;reflexivity).
assert(A3:(a+n2w 16+n2w 8)%w=(a+n2w 24)%w)by(rewrite<-WORD_ADD_ASSOC;reflexivity).
assert(Quad:forall st h,mem_load(Comb[One;One;One;One])a D h st=if classical_dec(pred_set.IN a D)then if classical_dec(pred_set.IN(a+n2w 8)%w D)then if classical_dec(pred_set.IN(a+n2w 16)%w D)then if classical_dec(pred_set.IN(a+n2w 24)%w D)then Some(RStruct[Val(h a);Val(h(a+n2w 8)%w);Val(h(a+n2w 16)%w);Val(h(a+n2w 24)%w)])else None else None else None else None).
{ intros st h;unfold mem_load.
assert(B:(bytes_in_word*n2w 1)%w=(n2w 8:word 64))by reflexivity.
destruct(List.length st);cbn[mem_load_f size_of_sh_with_ctxt];rewrite ?B,?A2,?A3;repeat destruct(classical_dec _);reflexivity. }
now rewrite !Quad,E0,E1,E2,E3.
Qed.
  Theorem open_quiet_cheap(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiO z m ->cheap_destroys Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_cheap z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
refine(quiet_prologue_destroys p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(YfzB p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yj in*;rewrite Upper;[exact Flag|rewrite Yo by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
  Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_cheap ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yfw z ->late_run lower Yfw z ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->cheap_destroys Yfw z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_cheap z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybw op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeg z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycc z p bs tx msg fence first).
{ exact(Yfa z op p _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydh cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YJu cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
exact(prologue_destroys cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To) (YHm _ _ _ _ _ _ _(YgU z p _ _ _ _ _ sender Pass Sender)) (YHm _ _ _ _ _ _ _(YgU z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End QCL.
Module QWb.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import Qaf Qaq SiteTracker Qpv Qud QA3 QDI.
Import QOu Qjl QqG QMp.
Import Quc QaN MessageFields Qax Qa6.
Import Qam QaY.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QLI QE8 QLA QOI QbO QyU QJ Qab QBa QY.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa QOc Qpa QmO Qld QaO Qlm Qvz Qox Qkz QjZ QuB Qsp QsO QMx Qqr Qjz QCL.
Import QuB Qsp QsO QMx Qqr Qjz QCL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Quc.child_msg_site.
  Lemma lexical_marker(s x:S)k f g q c a h:code s=Yi ->FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->f<>h ->lreach(DecCall k One f[]q)s c x ->YN c h a ->exists v z,FLOOKUP(globals s)g=Some v/\z=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\lreach q z c x/\reached(DecCall k One f[]q)s q z.
Proof.
intros C Fn Ne L Here.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E _];congruence. }
assert(Step:reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)z)))by exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
eexists _,_;split;[exact E|split;[reflexivity|split;[exact Tail|exact Step]]].
Qed.
Definition message_tail:prog 64:=match snd Yyt with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition data_exp:exp 64:=match snd Yyt with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example message_shape:snd Yyt=Dec(strlit "call_data")One data_exp message_tail/\ message_tail=DecCall(strlit "child_mark")One(strlit "scratch_mark")[](DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]message_site) /\ hasc(strlit "start_child")YWG=false/\hasc(strlit "start_child")YFT=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem generic_walk(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybm s c x ->YN c(strlit "start_child")a ->exists v,reached Ybm s message_site v/\lreach message_site v c x/\YB0 YgLH s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YFT(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yaoa)))s)in Root.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMv y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmB _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YS4 _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWG(snd Yyt))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N1)|].
destruct(Yap2 _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yyt)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmB _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YJ _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YFT=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YFT Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Lemma message_slot(m:word 64)i:ordinaryDomain m ->w2n m+176<=2965299200 ->i<176 ->i mod 8=0 ->ordinaryDomain(m+n2w i)%w.
Proof.
intros Dm Hi Fit Mod;pose proof(YKR m Dm)as Al;apply aligned_iff in Al;change(w2n m mod 8=0)in Al.
assert(Low:2701131776<=w2n m).
{ apply pan_globalsProof.in_addresses in Dm as(j&E&B);change(j<3888119741)in B;change(m=(n2w sourceBase+n2w j*n2w 8)%w)in E.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(2701131776<=(2701131776+j*8)mod 18446744073709551616);rewrite N.mod_small by lia;lia. }
pose proof(Yo m i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
apply pan_globalsProof.in_addresses;exists((w2n m+i-sourceBase)/8);split.
- change((m+n2w i)%w=(n2w sourceBase+n2w((w2n m+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(m+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n m+i-2701131776)/8<3888119741);lia.
Qed.
Theorem message_walk(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->exists m,reached message_site v c x/\c=panLang.Call(Some(None,None))(strlit "start_child")a/\ a=[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)] /\ Ya x(strlit "cm")m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals x=globals v|+ (strlit "scratch_ptr",ValWord m) /\ transfer_arguments v x m/\(Ymy v ->YiO x m) /\(memaddrs x m/\memaddrs x(m+n2w 136)%w) /\ (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory x q=memory v q).
Proof.
intros M E Sp Fp Ord Side Fr L Here.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold Quc.child_msg_site,Ybm in L;rewrite Yap0 in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKv(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSf en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
destruct(YXU en t fp sp gas bank(ValWord m) (proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
destruct(Yd3J en t ev fp sp gas bank(ValWord m) (proj1 M)E Sp Fp Ord Side ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m1& [= <-] &Valid&_).
pose proof(YgLG v t vs ls rt fp sp gas bank m(proj1 M)Args Fn Sp Fp Ord Typed Body)as Addr.
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(Ygf(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
destruct Here as[_<-].
exists m;split;[exact Visit|split;[reflexivity|split;[reflexivity|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
refine(conj Low(conj High(conj Globals(conj Addr(conj _(conj _ _)))))).
- intro Q;exact(YdDE v t vs ls rt fp sp gas bank m(proj1 M)Q Args Fn Sp Fp Ord Typed Body).
- assert(Dt:memaddrs t=ordinaryDomain).
{ destruct(evaluate_invariants _ _ _ _ Body)as(Dx&_);rewrite Dx;exact(proj2 M). }
split;[change(memaddrs t m);rewrite Dt,<-(proj2 M);exact Valid|].
change(memaddrs t(m+n2w 136)%w);rewrite Dt;apply message_slot;[rewrite<-(proj2 M);exact Valid|lia|lia|reflexivity].
- intros q H;apply Outside;unfold Yx2;lia.
Qed.
End QWb.
Module QdMf.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QjC Qez Qbw QaD QT QU Qoo QaF Qao QSf QbFD QFv Qbp Qah QbO4 QS7 Qkt Qtp Qqf QsJ QQ QbO Qbd Q9s QQb Qdc Qac Qai Qaf Qaq QRe QJ QbD QgS Qab Qbl QhD QnN QY QaL QN QkG Qte QqV QG QaT Qak Qaiy QajX QT5. Import Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Ykkv {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8p(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\Y8p(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YFd a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))).
}
pose proof(Yi3V input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(Yg9H input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yg9F Yg9G Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QdMf.
Module QdMg.
  Import Qda QS4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qlt QBJ QGC QdU Qat QZ QT QcLz QcLy QcM4 QcM8 Qoo Qan QaF Qaa Qao Qah QaE Qgy Q4F Qqf QQ Qa9 Qt5 Qod Qac QT5 Q0p Qai Qaq QJ QbD Qb0 QcVt QTr QcPS QnN QY QN QkG QG Qak QlU Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import QcVu. Import Q0i QdMf.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykkw {ow} sel q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YcQ(creation_prefix false)e(YiVB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Seed&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Ykkv input ctxt s0 k lower a u e x ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5W start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter').
}
destruct(YFd a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi5w start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi5V start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YJZ input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time).
}
assert(Empty:Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key/\ Yfm c bs key \/Yfr c tx 8 20 key/\Yfr c bs 72 20 key).
{ destruct(Yw7 bs tx msg fence first c key Key(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Ygl c bs tx key(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YpH c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left].
}
destruct(YiQw input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items key rv ws item kb D M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Time)as(Post&Next).
split.
2:{ exact(Ycg e x z bs tx Snap(Ycg x c z bs tx(Yd3 x x c bs tx eq_refl(Yji x bs tx)) (Y3n input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor(proj1 Ic)key Mode Addr))).
}
split.
+exact(proj1(YiFW sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(Yw7 bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End QdMg.
Module QdMh.
  Import Qtk Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 QBJ Qbbt Qbcs QdU QQh Qat QcM8 QkW Qaw Qd3 Qd5 Qan QaF Qao QbI Qah QaE QaU QfJ QbEz Qcm Q4F Qbm Qtj Qqe Qqf QQ Qa9 QbF Qac Qai Qaq QJ Qb0 Qab Qaj Q1S QcR8 QcVu QcVt QAC QcR7 QY QN QG Qri Qas Qa6 QlU Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import QcVv. Import QdMg.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma expand_create_bundle sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec q ->YiVB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiVB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiJn start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiJp start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(YiUp x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:Yfk x x bs tx msg fence first).
{ intros own R;exists own;split;auto.
}
destruct(YiUv cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r Cs Root Here Mx Fr Gap Enter Body Fl Before After(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as((((_&Stored&_) &_) &_) &Step).
assert(Empty:Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
exact(conj(conj(conj(conj Empty Cz)(conj Stored(Ycg e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.
Lemma Ykkx {ow} sel ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->forall q,YeN ev rec q ->Ye3 ev rec q ->cellP e ev rec q(memory e q) ->YiVB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot e x bs tx).
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap);split.
- exact(Yvv cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- destruct D0 as((_&Dom&Byte&Below) &_).
exact(Ycg e x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)).
}
refine(YgZa e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiVC cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(Ykkw cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfk e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(Yji e bs tx)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma Ykky {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Ydh cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target pre r Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity.
}
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))).
}
destruct(YkJ e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydy in Alias;change(dimword 64)with 18446744073709551616 in*;lia.
}
destruct(Ykkx sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)as(((_&Stored&Snap) &_) &_).
exact(conj Stored(Ycg a e pre bs tx(Yd3 a a e bs tx Ea(Yji a bs tx))Snap)).
Qed.
End TrackCache.
End QdMh.
Module QdMi.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QBJ QKa QdU QZ QT QcLz QcM2 QcM4 QcM8 Qoo Qan QaF Qaa Qao Qgy Q4F Qqf QQ Qa9 Qac QT5 Qai Qaq QJ QbD QcR6 QcPS QY QN QkG QG Qak.
Import SourceSemantics Parameters.
Import extra.
Import QcR9. Import Q0i QdMf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykkz {ow} sel q input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YcQ(creation_prefix false)e(YiJl e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Index&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Ykkv input ctxt s0 k lower a u e x ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5W start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter').
}
destruct(YFd a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi5w start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yi5r input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YJZ input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time).
}
assert(Empty:Yfk e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- refine(YiN e x z _ _ _ _ _ sel Pack _).
refine(YiN x c z _ _ _ _ _ sel(Yph x c _ _ _ _ _ sel eq_refl)_).
exact(YiFW sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(Yw7 bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QdMi.
Module QdMj.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 QBJ QbZ0 Qc1w Qbbt QKa Qbcs QGb QLm QQh QcM8 QkW Qd3 Qan QaF Qao Qgy QfJ Qcm Q4F Qbm QQ Qa9 Qac Qai QJ QcR8 QcR9 QcR6 Q8r QY QN QG Qri Qa6.
Import SourceSemantics Parameters.
Import extra.
Import QcRA. Import QdMi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl0 {ow} sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->forall q,YeN ev rec q ->Ye3 ev rec q ->cellP e ev rec q(memory e q) ->YiJl e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ YlM e x bs tx msg fence first sel).
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0(Ix&Lx);split.
- exact(YgRZ x z _ _ _ _ _ _ _ _ _ _ _ _(proj1 D0)Ix).
- exact(YiN e x z _ _ _ _ _ sel Lx(YhNz x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))).
}
refine(YgZa e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiJm e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(YiJq sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(Ykkz sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfk e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
exact(conj(conj(conj(conj Empty Cell)(conj Ix(Yph e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma Ykl1 {ow} sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->YPD e pre ev/\record_words e pre rec/\ Yd2 pre bs pl rows n bo arr tx log builder msg fence first/\ YlM e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(Ykl0 sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(YkJ e ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydy in Alias;change(dimword 64)with 18446744073709551616 in*;lia.
}
destruct(Watch _ Cls Hand Cell)as(((_&Result) &_) &Words).
exact(conj Words Result).
Qed.
End QdMj.
Module QdMk.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QKa QdU QGb QcM8 Qaw Qd5 Qan QaF QbI Qah Qgy QbEz Qcm Qbm Qtj Qqe Qqf QQ QbF Qac Qai QJ Qab Qaj QcR4 QfJ Q8r QcRA QcR2 QeK QY QN QG Qri Qas.
Import SourceSemantics Parameters.
Import extra.
Import QcRB. Import QdMj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl2 {ow} root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Y1r a pre ev rec tail/\YPD a pre ev/\record_words e pre rec/\ Yd2 pre bs pl rows n bo arr tx log builder msg fence first/\ YlM a pre bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Chain pre r Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity.
}
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))).
}
destruct(Ykl1(fun _ _=>True)input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells&Words&Index&Pack).
assert(Q:YPD a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
rewrite<-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _(f_equal(@Yx HostMemory.HostMemory)Ea)Cell).
}
pose proof(YiN a e pre _ _ _ _ _ _(Yph a e _ _ _ _ _ _ Ea)Pack)as Pass.
exact(conj(YiJi a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass) (conj Q(conj Words(conj Index Pass)))).
Qed.
End QdMk.
Module QdMl.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QdU QZ QT QcLz QcM2 QcM3 QcM4 QcM8 Qoo Qan QaF Qaa Qao Q4F Qqf QQ Qa9 Qac QT5 Qai Qaq QJ QbD QY QN QkG QG Qak QcM0.
Import SourceSemantics Parameters.
Import extra.
Import QcM9. Import Q0i QdMf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl3 {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcQ(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Here x p ls rt r z At(Ix&Live)Enter Body Fl.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(Ykkv input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5W start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter').
}
split;[exact Iz|].
destruct(YFd a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi5w start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
destruct Live as(Live&Slot&Msg&Links).
destruct(Yi5t ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic&Tc).
destruct(Yi5r input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(YJZ input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time).
}
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(Y6F x c msg eq_refl(Links H))))).
unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
split;[exact Post|].
refine(Yggx bs tx msg fence first c z ev _(conj(Cells 32 ltac:(lia))_)_ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdMl.
Module QdMm.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QT QcM4 QcM8 Qoo Qan QaF Qao Q4F QQ Qa9 Qac Qai Qaq QJ QbD QY QN QG Qak.
Import SourceSemantics Parameters.
Import extra.
Import QcM9 QcNH Qdm QUl QFk QcNI. Import QdMl Q0i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl4 {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcQ(creation_prefix false)e(Yi9f e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(Ix&Live&Tables)Enter Body Fl.
pose proof(Ykl3 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(conj Ix Live)Enter Body Fl)as(Iz&Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YFd a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi5w start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yeg x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(Yi3X input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(Y0W input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Created Floor Body Time)).
Qed.
End QdMm.
Module QdMn.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QkL Qab QcMY QcM8 Qan QaF Qao Qcm QQ Qa9 Qai QJ Qaj QY QN QG Qri.
Import SourceSemantics Parameters.
Import extra.
Import QdS QkR Qa0 Qgy QcNH QcNI Qdm QcNJ. Import QdMm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl5 {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yb6 e tx -> (forall spec,List.In spec tx_rows ->Ygq e tx spec) ->forall en,reached(YfF d)e YbT en ->Yb6 en tx/\ forall spec,List.In spec tx_rows ->Ygq en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(YZv d e en(proj1 M)At)as(pre&Run&Frame).
pose proof(proj1(proj2 Seed))as(Ix&_).
assert(Initial:Yi9f e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))).
}
assert(Post:Yi9f e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(Yi9i e ev rec bs pl rows n bo arr tx log msg fence first builder start d false C Root M Floor Fr Gap Scratch _ e None pre(reached_root _ _)Initial Run Logic.I).
intros ->site args Here.
exact(Ykl4 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here).
}
exact(proj2(proj2(Yeg pre en bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End QdMn.
Module QdMo.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QT QcLz QkL QcM9 QU QgW Qbcs QcMa QkG QZ Qab QcMY QcMe QcM3 QcMf QcM8 Qan QaF Qao Qcm Q4F Qqf QQ Qa9 Qai QJ QbD Qaj QY QN QG Qri QcM0.
Import SourceSemantics Parameters.
Import extra.
Import Q4Z QdS QkR Qa0 Qgy QcNG. Import QdMl QdMf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl6 {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall en,reached(YfF d)e YbT en ->Yb6 en tx/\ forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yea(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ forall en,reached(YfF d)e YbT en ->Yi8F en/\ (Yj e ev 168=Yj e msg 152 ->YKN a en ev bs tx msg fence first) /\ Yi5X e en msg/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8E start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Ykkv input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5W start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YZv d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6C e ev rec bs pl rows n bo arr tx log msg fence first builder start d early C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Ykl3 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here).
}
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi5t ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y6F pre en msg Frame(Links H))|].
refine(Yi83 e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))).
}
intros Link.
destruct(Yfo en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F&L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal).
}
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QdMo.
Module QdMp.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Q1B QDw Q2b Qqf Qsu QBm QUU Qa9F QEN Qa3D.
Import Base.
Import QSX Qhl Qat.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import Qadt.
Import extra.
Import Qj0.
Import option.
Import panProps.
Import Qf1 Qva Qlf QmF.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo Qcw Qeg QoA QiQ QeN SiteTracker QqB QbDQ Qom.
Import list.
Import QdP Qp5.
Import ffi.
Import Qnr Qr6 Qbs QhS Qbb Qgv QaP QXi QbD4 Qfp QhK Qdu Qc4 Qak Qac QbX Qfq Qa7 QnV QK1 QbD QIs Q0g QaF QaR Qa5 QO7 QCE QjF QbJ Qbd QrT QlW QGW Qab Qah QG Qa6 Qau Qha ProtectedGlobal QJ QaN Qbp QY Qao.
Import finite_map alist.
Import Qvn Qaq Qqq Qa97 QvB Qke Qav QAr Qof Qbq Qas QN QT QQ QhC QBH QtD Qlv QrZ QsJ Qai QlT Qaw QS7. Import Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Ykl7 {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(rjbL o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(YfxS(before_mark mark body)e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
exact(conj Bz(conj Pz(Yg9H input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)warm_safe Yg9E Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QdMp.
Module QdMq.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT Qoo QaF Qao Qbp Qah QsJ QQ Qac QT5 Qai QcLY Qaq QJ QY QN QkG QG Qak QcNz QcO0.
Import SourceSemantics.
Import QcO3. Import QdMp Q0i QdMf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Ykl8 {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))) ->YiBf(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Ykl7 input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
exact(YiBd _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma Ykl9 {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8p(set_locals ls(dec_clock x))) ->YiBf(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Ykkv input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YJZ input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QdMq.
Module QdMr.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ Qbfz QdU QT QcLz QcLy QcM8 Qan QaF Qao Qcm Q4F Qbm QQ Qa9 Qac QyU QcO3 QVb Q0p Qai QJ QcOM QcOK QSI QcOi QY QN QG Qri.
Import SourceSemantics Parameters.
Import extra.
Import QcOj. Import Q0i QdMq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklA {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->QcM8.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:YhyN e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor).
}
refine(YiCZ msg 32 start e pre e d ev rec r(or_intror(YhyP e msg Msg))C Root M Fr Gap _(YiCX e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(Ykl9 input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5W start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(YFd a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5V start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YCY e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YLY 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymg bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YghI e x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
exact(YiDZ input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QdMr.
Module QdMs.
  Import panLang.
Import ffi.
Import string.
Import mlstring.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QdU QZ QcNJ QcNG QcM0 Qaw QbZ Qla Qan QaF Qao QbI Qah QyX Qgy QbEz QbF0 Qcm Qtj Qqf QQ Qac Qai QJ Qab Qaj QcNW QcOg QY QN Qdm QG QdS QkR Qa0 Qas QBJ QkL Q4Z QgW QU Qbm QcOK Qri QcOk. Import QdMn QdMo QdMr.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YklB {ow} input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y7 a ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->forall d e,reached Yz a(YfF d)e ->Yl e=Yl a -> (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre) /\ (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity.
}
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
pose proof(Yeg a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(YklA input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
}
intros en AtG.
pose proof(Ykl5 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Ykl6 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link.
}
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y6F a e msg Ea Init))))].
Qed.
End QdMs.
Module QdMt.
Import Qtk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Basic.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QgW QLm QuH Qat QT QU QkL Q7s Q4Z Qyq QcLW Qla QaF Qao Qbp QaE QaN QQ Qac Qai Qgq Qaq QJ Qb0 Qab Qaj QcRV QBc QcVr QcOT QmM QfU QY QN SiteTracker QG Qay Qkf Qau QcVs.
Import Ast HostMemory.
Import QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn QmG.
Import QcVq QY8 QgW QdU Qat QT QkL QcMm QaF Qao QaE QbO Qac Qai Qaq QJ Qb0 Qab QcRT QcTp QcOf QfU QY QN QG Qay QlU Qau QcVr.
Import QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY Q7s QcLW Qyq Qkf QU QQ Qla Qbp QBc QcTo QcOQ QcOT QaG QBa QcOg QcNW QcMd Q4Z QAB QjZ Qkz SiteTracker Qw0 QdMc QdMd QhM Qjl.
Import QdMe.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation nonce_only:=(Yl9[strlit "increment_nonce"]).
Local Abbreviation child_only:=(Yl9[strlit "start_child"]).
Local Abbreviation creation_calls:=(Yl9[strlit "increment_nonce";strlit "start_child"]).
Section Round.
Context(sel:word 64->N->Prop)(ws kb:word 64)(ow:option(result 64)) (input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N) (a u en o e:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ca:word 64).
Local Abbreviation start:=(set_clock k s0).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis Work:Ya5 start ws.
Hypothesis High:w2n(YD bs)+64<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Site:reached QG.entry_call start Yz a.
Hypothesis R:reached Yz a YbT en.
Hypothesis DRun:evaluate(Yz,a)=(ow,u).
Hypothesis Low:lower<=clock u.
Hypothesis M:mapped en.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Seed:YKN a en ev bs tx msg fence first.
Hypothesis Arg:Ya en(strlit "contract_address")ca.
Hypothesis Key:Yci en bs tx msg fence first ca.
Hypothesis Link:Ykv en msg 152.
Hypothesis Journal:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Local Abbreviation Q:=(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Hypothesis Init:Q en.
Lemma round_frame:YH ev.
Proof. destruct Seed as(? & ? & ? & ? & ? & ? & ? & ? &Fr&_);exact Fr. Qed.
Lemma round_sender:Y73 en ev bs tx msg fence first.
Proof.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa.
Qed.
Lemma round_move(x z:S):Yx z=Yx x ->reached YbT en YbT z \/mapped z ->mapped x ->be x=be en ->be z=be en ->Q x ->Q z.
Proof.
intros G Mz Mx Bx Bz Qx.
assert(Mz':mapped z)by(destruct Mz as[Rz|Mz];[exact(path_mapped _ _ _ _ M Rz)|exact Mz]).
refine(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x z round_frame Gap G _ _ Qx).
- rewrite(proj2 Mz'),(proj2 Mx);reflexivity.
- rewrite Bx,Bz;reflexivity.
Qed.
Lemma prefix_move p s(pre z:S)target:reached YbT en p s ->evaluate(target,s)=(None,pre) ->Yx pre=Yx z ->reached YbT en p s -> (exists q,reached p s q z) ->Q pre ->Q z.
Proof.
intros Rs Run Same _(q&Rz)Qp.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(round_move pre z(eq_sym Same)(or_intror(path_mapped _ _ _ _ Ms Rz))(YI _ _ _ _ Run Ms)_ _ Qp).
- rewrite Byte;exact(reached_byte_order _ _ _ _ Rs).
- rewrite(reached_byte_order _ _ _ _ Rz);exact(reached_byte_order _ _ _ _ Rs).
Qed.
Lemma round_first c(x:S):lreach YbT en c x ->creation_calls c=true ->exists m,lreach Yhq m c x/\reached YbT en Yhq m/\Q m.
Proof.
intros L Want.
destruct generic_shape as(F1&Rej&_&_&_&_&_&_&End1&_).
destruct gc_cut1 as(C1&S1).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbT gc_t1 en c x C1 F1 Want L)as(v&pre&In&Path&Rv&Run&Same).
pose proof round_sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
assert(Qp:Q pre)by exact(Ykko cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first pre None D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Init Run Logic.I).
assert(Qv:Q v)by exact(prefix_move YbT en pre v _(reached_root _ _)Run Same(reached_root _ _)(ex_intro _ _ Rv)Qp).
rewrite S1 in In,Rv.
destruct(Yew _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
- discriminate Want.
- exfalso;destruct(YZs _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want).
- pose proof(passed_skip _ _ _ _ End1 Test)as ->.
exists v;exact(conj Tail(conj(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))Qv)).
Qed.
Lemma round_reads(m:S):reached YbT en Yhq m ->forall site f args,YPa f=true ->YN site f args ->YhQ(before_mark gc_m2 Yhq)m Q site f args.
Proof.
intros At site f args Name Here.
pose proof round_frame as Fr.
pose proof(proj2(Ykki input ctxt s0 k lower a u en m ev bs tx msg fence first D U P Site R DRun Low M round_sender At)ca Arg Key Link)as Named.
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rm.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Named as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Lk&T&Ag&C&_).
exact(YiRM cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args Before After Mm Fr Gap Lk T Ag C Here).
- apply bool_decide_spec in A;subst f.
exact(Ykkp cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site Rm DRun Low Mm Fr Gap Named Here).
- apply bool_decide_spec in B;subst f.
exact(Ykkq cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site Rm DRun Low Mm Fr Gap Named Here).
Qed.
Lemma round_second c(x:S):lreach YbT en c x ->creation_calls c=true ->exists m,Q m/\((lreach gc_col m c x/\reached YbT en gc_col m) \/(lreach Yc4 m c x/\reached YbT en Yc4 m)).
Proof.
intros L Want;destruct(round_first c x L Want)as(m&Lm&Rm&Qm).
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct generic_shape as(_&_&F2&_&_&_&_&_&_&End2&_).
destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yhq gc_t2 m c x C2 F2 Want Lm)as(v&pre&In&Path&Rv&Run&Same).
assert(Qp:Q pre).
{ refine(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None YPa(proj1(proj2(proj2 YiCk)))Mm round_frame Gap Qm _ Run Logic.I);exact(round_reads m Rm). }
assert(Qv:Q v)by exact(prefix_move Yhq m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)Qp).
rewrite S2 in In,Rv.
pose proof(reached_trans _ _ _ _ _ _ Rm Rv)as Rb.
exists v;split;[exact Qv|].
destruct(Yew _ _ _ _ _ In)as[(-> &_)|[Arm|(z&Test&Tail)]].
- discriminate Want.
- left;destruct(YZs _ _ _ _ Arm)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Rb(seq_left_run _ _ _))(Yur _ _ _ _ Down))as Rw.
inversion Down;subst;destruct(negb _)in Later,Rw;[exact(conj Later Rw)|].
exfalso;exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want).
- right;pose proof(passed_skip _ _ _ _ End2 Test)as ->.
exact(conj Tail(reached_child _ _ _ _ _ _ Rb(seq_right_run _ _ _ _ Test))).
Qed.
Lemma round_contract branch(h:S):reached YbT en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YIZ h child msg.
Proof.
intros At Kind;refine(Ykkr msg input ctxt s0 k lower a u en h branch D U P Site R DRun Low M At Kind _).
intros w s Hit Warm.
refine(YiDT msg a w s ev(path_mapped _ _ _ _ M Hit)_ Warm).
exact(proj2(Ykks input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R DRun Low M Seed Hit)ca Arg Key Link).
Qed.
Lemma nonce_path(m x:S):lreach Yc4 m Y1H x ->Q m ->reached YbT en Yc4 m ->lreach(before_mark Ytf Yc4)m Y1H x/\Q x.
Proof.
intros L Qm Rm.
destruct generic_shape as(_&_&_&_&_&_&_&F3&_&_&Cut&_&Plain).
destruct(cut_state nonce_only nonce_cut ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ m Y1H x Cut F3 eq_refl L)as(v&pre&In&Path&Rv&Run&Same).
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct(nonce_first false v Y1H x _ In(conj eq_refl eq_refl))as(_& ->).
split.
- set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(caller_path nonce_cut(YOn false)v(Dec(strlit "reservoir")One slot(Seq store(YOn false)))m)in Path.
inversion Path as[|k1 sh1 e1 b1 s1 v1 Off1 V1 Sh1 P1| |];subst.
inversion P1 as[Bad| |a2 b2 s2 z2 Off2 Run2 P2|];subst;try discriminate Bad.
inversion P2 as[| |a3 b3 s3 z3 Off3 Run3 P3|];subst;try discriminate Off3.
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq Y1H(before_mark Ytf(nonce_tail false)))))m Y1H z2).
eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|apply l_dec;[exact V1|exact Sh1]]|apply l_seqr;exact Run2]|apply l_seql].
- refine(prefix_move Yc4 m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)_).
refine(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None(fun _=>false)Plain Mm round_frame Gap Qm _ Run Logic.I).
intros site f args Bad;discriminate Bad.
Qed.
Theorem creation_nonce_site c(x:S)args p ls rt:lreach YbT en c x ->YN c(strlit "increment_nonce")args ->QJ.entry_call x(strlit "increment_nonce")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros L Here Enter.
pose proof round_frame as Fr.
pose proof(sender_nonce_destroys cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site R DRun Low M Fr Gap)as Nonce.
destruct(round_second c x L(YvH[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl))as(m&Qm& [(In&Rm)|(In&Rm)]).
- destruct generic_shape as(_&_&_&_&_&_&_&_&_&_&_&Col&_).
pose proof In as In2;rewrite Col in In2.
destruct(nonce_first true m c x args In2 Here)as(-> & ->).
exact(Nonce gc_col m gc_col(or_introl(conj eq_refl eq_refl))Rm Journal(round_contract _ _ Rm(or_introl eq_refl))Y1H args Here m p ls rt In Qm Enter).
- assert(c=Y1H)as ->.
{ destruct generic_shape as(_&_&_&_&_&_&_&F3&_&_&Cut&_).
destruct(cut_state nonce_only nonce_cut ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ m c x Cut F3(YvH[strlit "increment_nonce"]_ _ _ Here eq_refl)In)as(v&pre&Arm&_).
exact(proj1(nonce_first false v c x args Arm Here)). }
destruct(nonce_path m x In Qm Rm)as(Route&Qx).
exact(Nonce Yc4 m _(or_intror(conj eq_refl eq_refl))Rm Journal(round_contract _ _ Rm(or_intror eq_refl))Y1H args Here x p ls rt Route Qx Enter).
Qed.
Theorem creation_child_site c(x:S)args:lreach YbT en c x ->YN c(strlit "start_child")args ->c=Yio/\Q x/\Ywk x msg/\reached YbT en Yio x.
Proof.
intros L Here.
pose proof round_frame as Fr.
pose proof(YvH[strlit "start_child"]_ _ _ Here eq_refl)as Want.
destruct(round_second c x L(YvH[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl))as(m&Qm& [(In&Rm)|(In&Rm)]).
{ exfalso;destruct generic_shape as(_&_&_&Fc&_);exact(free_site child_only _ _ _ _ Fc In Want). }
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct(round_contract _ _ Rm(or_intror eq_refl))as(child&Packet).
assert(Facts:exists child,YIZ m child msg)by(exists child;exact Packet).
pose proof(Ykkt cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site R DRun Low M Fr Gap Yc4 m _(or_intror(conj eq_refl eq_refl))Rm Journal Facts)as Inc.
destruct generic_shape as(_&_&_&_&_&_&F4&_).
destruct(cut_state child_only Ytf ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ m c x sc_cut F4 Want In)as(v&pre&Arm&Path&Rv&Run&Same).
assert(Qp:Q pre).
{ refine(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None YUJ YiCu Mm Fr Gap Qm _ Run Logic.I).
intros site f ar Name Hc;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site ar Hc).
- exact(Ykku cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first Ytf Yc4 site ar D Before After U P Site(reached_trans _ _ _ _ _ _ R Rm)DRun Low Fr Gap Hc). }
assert(Qv:Q v)by exact(prefix_move Yc4 m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)Qp).
assert(Eq:c=Yio/\x=v).
{ destruct(Yew _ _ _ _ _ Arm)as[(-> &_)|[Go|(z&_&Bad)]].
- contradiction Here.
- refine(lone_call _ _ _ _ _ _ _ Go);exact Logic.I.
- exfalso;exact(free_site child_only(panLang.Return(panLang.Const(n2w 1)))_ _ _ eq_refl Bad Want). }
destruct Eq as(-> & ->).
assert(args=YfxB)as ->by exact(eq_sym(proj2 Here)).
split;[reflexivity|split;[exact Qv|split]].
- pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1(proj1(proj1 Qm))))as St.
pose proof(proj1(proj1 St))as Active.
unfold YE in Named,Active;rewrite Active in Named;injection Named as<-.
assert(Late:late_run lower Yz a)by(intros r0 t0 E;rewrite DRun in E;injection E as _<-;exact Low).
exact(site_contract_for msg input ctxt s0 k lower a m v ev rec Yio D U P Site(reached_trans _ _ _ _ _ _ R Rm)Late Packet St In(conj eq_refl eq_refl)).
- exact(reached_trans _ _ _ _ _ _ Rm(Yaa _ _ _ _ In)).
Qed.
End Round.
End TrackCache.
End QdMt.
Module QdMu.
Import QcVq Qtk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import HostMemory.
Import extra.
Import Qbw QY8 QgW QxL QdU QeB Qat QT QU Q4Z QcMm QcMd QaF Qao QsJ QQ QbO Qac Qai Qaq QJ Qb0 Qab QcNW QcTe QcRT QBc QcTp QcOf QmM QcOg QY QN Qdm SiteTracker QG Qay.
Import QlU Qkf Qau.
Import SourceSemantics.
Import QcVr QdLQ QhM Qjl QdLM QcVq QcVy.
Import Parameters SourceSemantics.
Import QgW QxL Qbfa QeB Qat QlR QZ QcLL QE8 QcLT Qan QaF QQ QbO Qac Qai QJ Qb0 QY QN Qdm QG Qay QlU Qkf QcVz.
Import QbfD QbfX QdU SiteTracker QjZ Qkz Qaq QdMe QdMd QdLQ QhM Qjl QdLM QsJ Qaf QDU Qab QU QcLK.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Example YklC:YgJ=If(match YgJ with If g _ _=>g|_=>panLang.Const(n2w 0)end)Ygfk panLang.Skip/\ Ygfk=Seq YggQ(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))YggS).
Proof. split;reflexivity. Qed.
  Theorem new_nonce_path(s x:S)c m ca args:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yj s m 32=panSem.Word ca ->lreach YgJ s c x ->YN c(strlit "increment_nonce")args ->exists a b c0 v,Yl a=Yl s/\Yi3u s ca(Yh guestFn_destroy_storage)a b/\ Yl c0=Yl b/\Yi3u s ca(Yh guestFn_mark_account_created)c0 v/\ Yl x=Yl v/\Ya x(strlit "target")ca/\args=[Var Local(strlit "target")].
Proof.
intros C Cm Kind Cell L Here.
assert(Site:reached YgJ s Ygfk s).
{ eapply reached_child;[apply reached_root|].
unfold YgJ;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>exact(branch_run g a b s(n2w 1)ltac:(cbn[eval];rewrite Kind;reflexivity))end. }
rewrite(proj1 YklC)in L.
destruct(YFn _ _ _ _ _ _ L)as[(-> &_)|(g&_&L1)];[contradiction Here|].
destruct(negb _)in L1;[|exfalso;exact(Ygf _ _ _ _ _ _ L1 Here ltac:(vm_compute;reflexivity))].
rewrite(proj2 YklC)in L1.
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[Bad|(u&Snap&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(YggT _ _ _ C Cm Snap)as(Eq&M).
destruct(YmB _ _ _ _ _ _ _ L2)as[(-> &_)|(v0&Arg&Sh&L3)];[contradiction Here|].
assert(v0=ValWord ca)as ->.
{ destruct(YZJ _ _ _ _(Ybh _ _ _(n2w 32)M)Arg)as(w& -> &Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem;unfold Yj in Cell;congruence. }
set(y0:=set_var(strlit "target")(ValWord ca)u)in L3.
assert(Target:Ya y0(strlit "target")ca)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:reached YgJ s YggS y0).
{ refine(reached_trans _ _ _ _ _ _ Site _);rewrite(proj2 YklC).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Snap))(dec_run _ _ _ _ _ _ Arg Sh)). }
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[Bad|(y&Delete&L4)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
destruct(Yew _ _ _ _ _ L4)as[(-> &_)|[Bad|(w&Mark&L5)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(YggV y0 y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca(YJ _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(YggV y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca(YJ _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c0&d&v' &Q&E&Adr&Mk&F&Tw).
assert(Last:c=YggR(strlit "increment_nonce") /\x=w)by(refine(lone_call _ _ _ _ _ _ _ L5);exact Logic.I).
destruct Last as(-> & ->).
exists a,b,c0,d;split;[exact(eq_trans A Eq)|split;[|split;[exact(eq_trans E B)|split;[|split;[exact F|split;[exact Tw|]]]]]].
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- cbn in Here;destruct Here as[_ H];congruence.
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Theorem new_account_nonce {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s:S)c x args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->lreach YgJ s c x ->YN c(strlit "increment_nonce")args ->QJ.entry_call x(strlit "increment_nonce")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Seed L Here Enter.
destruct(YX1 input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
destruct(new_nonce_path s x c m ca args(proj1 M)Cm Kind Cell L Here)as(a&b&c0&v&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E&Target& ->).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Visit:reached Yz d p(set_locals ls(dec_clock x))).
{ exact(reached_trans _ _ _ _ _ _ Rd(reached_child _ _ _ _ _ _(Yaa _ _ _ _ L)(YO5 x c _ _ p ls rt Here Enter))). }
assert(Late:late_run lower p(set_locals ls(dec_clock x))).
{ intros r0 t0 Run;pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Run)as Bound;lia. }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as Mx.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c0 bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c0 v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c0 v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YiVS cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&_).
destruct(YiVR cacheTag c0 v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark(pinned_frame cacheTag b c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&_).
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(one_local _ _ _ _ _ _ _ _ Fn Lookup)as Only;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Target in Args;injection Args as<-.
set(e:=set_locals ls(dec_clock x))in*.
assert(Ev:Yl e=Yl v)by exact E.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca Ev Tv Kv)as(Te&Ke).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Visit(proj1 journal_globals_fixed))Jd).
assert(Shaped:amount_shaped e).
{ split;[|split];intros v1 V.
- pose proof(Only(strlit "amount")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "amount")=Some v1)in V;congruence.
- pose proof(Only(strlit "h")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "h")=Some v1)in V;congruence.
- exact(code_hash_word input ctxt s0 k _ e D(reached_trans _ _ _ _ _ _ Root Visit)v1 V). }
exact(nonce_pinned_destroys cacheTag sel ws kb input ctxt s0 k d e ca lower bs pl rows n bo arr tx log buf msg fence first D Work HighLog Root Visit U P Mx Shaped Te Arg(or_intror Ke)Je Floor Late(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ev Pv)).
Qed.
End TrackCache.
End QdMu.
Module QdMv.
  Import QcVq QcVy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import SourceSemantics.
Import QgW Qat QlR QZ QU QcLK QE8 QcLT Qan QaF QbO Qac Qai QJ Qb0 QN Qdm QG Qay QcVz.
Import QbfD QbfX SiteTracker QjZ Qkz QAJ QlU Qkf QQ.
Import Qaq Qab QhM.
Open Scope N_scope.
  Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklD(s:S)m c x args:code s=Yi ->Ya s(strlit "cm")m ->lreach YgJ s c x ->YN c(strlit "destroy_storage")args ->Yl x=Yl s.
Proof.
intros C Cm L Here.
assert(In:lreach Ygfk s c x).
{ change YgJ with(If(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))Ygfk panLang.Skip)in L.
destruct(YfPn _ _ _ _ L)as[(-> &_)|(q&y&Dn&More)];[contradiction Here|].
inversion Dn;subst.
match type of More with lreach(if ?t then _ else _)_ _ _=>destruct t end;[exact More|exfalso;exact(Ygf _ _ _ _ _ _ More Here ltac:(vm_compute;reflexivity))]. }
change(Ygfk)with(Seq YggQ(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))YggS))in In.
destruct(Yew _ _ _ _ _ In)as[(-> &_)|[Bad|(u&Snap&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(YggT _ _ _ C Cm Snap)as(Eq&_).
destruct(YmB _ _ _ _ _ _ _ L2)as[(-> &_)|(v&_&_&L3)];[contradiction Here|].
change(lreach(Seq(YggR(strlit "destroy_storage"))(Seq(YggR(strlit "mark_account_created"))(YggR(strlit "increment_nonce"))))(set_var(strlit "target")v u)c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[Now|(z&_&L4)]];[contradiction Here| |exfalso;exact(Ygf _ _ _ _ _ _ L4 Here ltac:(vm_compute;reflexivity))].
destruct(YfPn _ _ _ _ Now)as[(_& ->)|(q&y&Dn&_)];[exact Eq|exfalso;inversion Dn].
Qed.
Theorem YklE {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s:S)c x args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->lreach YgJ s c x ->YN c(strlit "destroy_storage")args ->QJ.entry_call x(strlit "destroy_storage")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Seed L Here En e In.
destruct(YX1 input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
pose proof(YklD s m c x args(proj1 M)Cm L Here)as Fr.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YkhR x args p ls rt(proj1 Mx)En)as(-> &a&A).
destruct(Qra.YjOM(set_locals ls(dec_clock x))_ e(proj1 Mx)In ltac:(vm_compute;reflexivity))as(_& ->).
destruct(QlU.pinned_frame cacheTag s(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Fr Seed)as(_&item&address&inner&_&_&_&_&Rows&_).
assert(My:mapped(set_locals ls(dec_clock x)))by exact Mx.
exact(YkhU(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a My Rows A).
Qed.
End TrackCache.
End QdMv.
Module QdMw.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QgW QxL QMg Qbfa QeB QlR QZ QcLL QcLS QcLT QaF Qao QbO4 Qkt Qtp QQ QbO Qac Qai QJ Qab QY QN QkG QG Qad QcLa QcLZ QE8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YklF {ow} input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->Yi4F s ->qbb o ev rec s ->evaluate(YgJ,s)=(None,z) ->qbb o ev rec z/\Yj z ev 112=Yj s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&T&J&Floor&Cm&Kind&Cell&K)I Pre.
destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&_&High&_).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&_).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:Yi3r e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd)Floor)))).
}
destruct(Yfo s ev rec(proj1(proj1 I)))as(sp&_&Bound&Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n Yy)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia].
}
assert(Ie:qbb o ev rec e).
{ refine(YDn o s e ev rec Fe Gap _ Preserve(proj1 I)(proj2 I)).
+intros key In.
rewrite(f_equal globals E:globals e=globals v), (Ygfp c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (Ygfp a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(YhE o f z ev rec F(Yi3s input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie)).
- rewrite(f_equal(fun state=>Yj state ev 112)F:Yj z ev 112=Yj f ev 112).
refine(Yi4C(Some s)input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie _).
refine(Yi4A(Some s)s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QdMw.
Module QdMx.
  Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QgW QxL Qc2P QKa QE2 Qbfa QeB QlR QZ QU QcLL QE8 QcLT Qan QaF QQ QbO Qac Qai QJ QcRE QY QN Qdm QG QcRF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YklG {ow} bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgJ,s)=(None,z) ->YlM s z bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(YhOg c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(YiK7 input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as Nonce.
refine(YiN s e z _ _ _ _ _ _ _(YiN e f z _ _ _ _ _ _ Nonce(Yph f z _ _ _ _ _ _ F))).
assert(Move:YsK s e bs tx msg fence first).
{ refine(YqW s a e _ _ _ _ _(Ywt s a _ _ _ _ _ A)_).
refine(YqW a b e _ _ _ _ _(proj2 Step)_).
refine(YqW b c e _ _ _ _ _(Ywt b c _ _ _ _ _ B)_).
exact(YqW c v e _ _ _ _ _ Marked(Ywt v e _ _ _ _ _ E)).
}
intros X Rx;destruct(Move X Rx)as(Re' &W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End QdMx.
Module QdMy.
  Import QcVq QcVy Qda.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QgW QxL Qbfa QeB Qat QlR QZ QU QcLL QcLK QE8 QcLT Qan QaF QQ QbO Qac Qai QJ Qb0 QY QN Qdm QG Qay QlU Qkf QcVz.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YklH {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgJ,s)=(None,z) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(YX1 input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
destruct(YiVS cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&Ab).
destruct(YiVR cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&Av).
destruct(YiV6 cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r D Work HighLog Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia) (pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf&Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(Ycg s a b bs tx(Yd3 s s a bs tx A(Yji s bs tx))Ab)as Sb.
pose proof(Ycg s c v bs tx(Yd3 s b c bs tx B Sb)Av)as Sv.
exact(Yd3 s f z bs tx F(Ycg s e f bs tx(Yd3 s v e bs tx E Sv)Af)).
Qed.
End TrackCache.
End QdMy.
Module QdMz.
  Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QgW QxL QMg QdU Qb3 Qbfa QeB QlR QZ QU QcLL QFk QE8 QB0 QcLT QLA Qan QaF Qao QQ QbO QcN6 Qac Qai QJ QcNV QY QN Qdm QG Qad Qar QBa.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YklI {ow} bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgJ,s)=(None,z) -> (forall a,YA msg 176 a ->memory z a=memory s a) /\ Ybw z bs pl rows n bo arr tx log builder msg fence first/\ Yci z bs tx msg fence first ca/\Ycc s z bs tx msg fence first/\ Y0X s z/\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:Y0X s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v), (Ygfp c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (Ygfp a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity.
}
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(Yi98 input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep&Tf&N).
pose proof(proj2(Yi3Z input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(YoA f z bs pl rows n bo arr tx log builder msg fence first ca F Tf(Ycf e f _ _ _ _ _ _ N Ke))as(Tz&Kz).
assert(All:Ycc s z bs tx msg fence first).
{ intros owns R.
apply(Ya3 f z _ _ _ _ _ F),N,(Ya3 v e _ _ _ _ _ E),Keep, (Ya3 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya3 s a _ _ _ _ _ A owns R))).
}
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C), (f_equal memory E:memory e=memory v),(MarkKeep addr C), (f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f), (Yi3n e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yy)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v), (Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End QdMz.
Module QdN0.
  Import Qtk.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QxL Qbfh QKa QeB Qat QZ Qhg QU QcLK QE8 QcLc Qyq QaF Qaa Qao Qah QaE Qtp Qtj QQ QcOY Qac Qai QAI QJ Qb0 Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QBa QY QN QkG QG QIb Qay Qas QlU Qkf Qau QcW0. Import QdMw QdMx QdMy QdMz.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End TrackCache.
End QdN0.
Module QdN1.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QbfR QlR QcOX QDp Qya QcN6.
Import QDI QJO QJP QFp QdU Qb3 QT Qag Qch Qjd QbL Qbj QbO Qaf QmM QNw QNx QNm QNy QfL Qud Qae.
Import Qtk QgW QxL Qbfh QeB Qat QZ Qhg QU QE8 QcLc Qyq QaF Qaa Qao Qah QaE Qtp Qtj QQ QcOY Qac Qai QJ Qb0 Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QBa QY QN QkG QG Qay Qas QlU Qkf Qau QcW0.
Import QbfD QbfE SiteTracker QjZ Qkz Qav QdD Qw0 QdMe QOc QdMu QdMv QOu QdMw QdMx QdMy QdMz QdN0 QhM Qjl Qra QEF QcK QA3 Qpv QMD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
  Local Abbreviation root:=(Yh guestFn_start_child).
Definition body_names:=List.map strlit["destroy_storage";"increment_nonce";"frame_start"].
Definition body_reach:=Eval vm_compute in List.map strlit["state_snapshot";"mark_account_created";"frame_open"]++Yob(Yh guestFn_mark_account_created)++Yob(Yh guestFn_frame_open).
Definition frame_reach:=Eval vm_compute in strlit "frame_exception"::Yob(Yh guestFn_frame_exception).
Example body_closed:forallb(YaG Yll(in_list body_reach))(functions guestAst)=true/\ excludes_site Yll(fun f=>in_list body_names f||in_list body_reach f)root=true.
Proof. vm_compute;split;reflexivity. Qed.
Example frame_closed:forallb(YaG Yll(in_list frame_reach))(functions guestAst)=true/\ excludes_site Yll(fun f=>in_list[strlit "frame_prologue"]f||in_list frame_reach f)(Yh guestFn_frame_start)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma named_one names f:in_list names f=true ->List.In f names.
Proof. unfold in_list;intros H;apply existsb_exists in H as(g&I&E);apply bool_decide_spec in E;now subst f. Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem frame_start_destroys(entry:S):code entry=Yi -> (forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->cheap_destroys prologue en) ->cheap_destroys(Yh guestFn_frame_start)entry.
Proof.
intros C Step d At.
destruct(Ykq Yll(in_list[strlit "frame_prologue"])(in_list frame_reach)(proj1 frame_closed)(Yh guestFn_frame_start)entry _ d C(proj2 frame_closed)At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
destruct(named_one _ _ N)as[<-|[]].
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(b=prologue)as ->.
{ rewrite(Qch.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity. }
exact(Step _ Ry E d In).
Qed.
Theorem start_child_destroys {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->QJ.entry_call w(strlit "start_child")YfxB p ls rt ->cheap_destroys p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yio w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6E w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QbfR.create_args=Some vs)in A.
cbn[QbfR.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=Yi0 en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9B s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YoA w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Ycf w s _ _ _ _ _ _(Ya3 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,Yi0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDB w s msg Frame Seed Launch)as Start.
destruct(YWS s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
intros d To.
destruct(Ykq Yll(in_list body_names)(in_list body_reach)(proj1 body_closed)root en0 _ d(proj1 Men)(proj2 body_closed)To ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls1&rt1&N&Lx&Here&En&In).
assert(Want:start_calls c=true).
{ apply(YvH _ c f args Here);destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
-   pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgJ s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]].
+exact(YklE cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s c x args b ls1 rt1 D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Bs Lp Here En d In).
+exact(new_account_nonce cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s c x args b ls1 rt1 D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Bs Lp Here En d In).
+exfalso;exact(Ygf _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   assert(f=strlit "frame_start")as ->.
{ destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]];[| |reflexivity];exfalso;exact(Ygf _ _ _ _ _ _ Lz Here ltac:(vm_compute;reflexivity)). }
clear N Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgJ s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y9s en0 z).
{ apply Ygfm;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YgJ,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YgJ Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiX z(strlit "csnap"::YfT)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4F s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(YklF input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhE e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YklG bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YklI bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfo s ev rec(proj1(proj1(YhE e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(YklH cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YZj input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Lz))as At.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoA z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Lz)).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yo by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Ycf s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(Yfa z op entry _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydh cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YJu cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(frame_start_destroys entry(proj1 Mx)_ d In).
intros en1 Pro Eq1.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit AtB)Pro)as Vp.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
destruct(YoA entry en1 bs pl rows n bo arr tx log builder msg fence first ca Eq1 Te Ke)as(T1&K1).
refine(prologue_destroys cacheTag buf ws sel kb input ctxt s0 k lower en1 child m bs pl rows n bo arr tx log msg fence first sender ca D U P(reached_trans _ _ _ _ _ _ Root Vp)Work(pinned_frame cacheTag entry en1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq1 Placed)_ _ Fc(eq_trans(Cells1 _ _)Link)T1 ltac:(rewrite G1;exact JournalE)(eq_trans(Cells1 _ _)Sent)(eq_trans(Cells1 _ _)To2) (YHm _ _ _ _ _ _ _(YgU entry en1 _ _ _ _ _ sender(Ya3 entry en1 _ _ _ _ _ Eq1)SenderEntry)) (YHm _ _ _ _ _ _ _(or_intror K1))).
+intros r8 t8 Run;pose proof(Ya7 _ _ _ _ _ _ _ _ Vp Body Run)as Low1;lia.
+change(FLOOKUP(globals en1)(strlit "ev")=Some(ValWord child));rewrite G1;exact Act.
Qed.
End TrackCache.
End QdN1.
Module Qv1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qtk QZZ QgW QzQ QGb QLm QZ QcMY QfJ Qtp Qtj Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r Qkf Qau QrB QoD Qan Qa5 Qao QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QeK QN QG Qri Qas.
Import QdS Qaf QKa QBc Qda QlU QkR Qa0 Qla QcOM QkL Qyq QBa Q4Z Qay Qra Qav SiteTracker QcK QdMh QdMk QdMs Qw0 QdMt QdN1 Qmm QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Definition handler_names:=[strlit "generic_create"].
Definition creation_names:=[strlit "increment_nonce";strlit "start_child"].
Definition skipped_names:=[strlit "generic_create";strlit "increment_nonce";strlit "start_child"].
Fixpoint clean(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|Datatypes.S n=>match todo with[]=>seen|f::rest=>if in_list seen f||in_list skipped_names f then clean n seen rest else clean n(f::seen)(ep_callees(match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end)++rest)end end.
Definition handler_reach:=Eval vm_compute in clean 4000[](ep_callees(YfF true)++ep_callees(YfF false)++ep_callees YbT).
Example handler_closed:forallb(YaG Yll(in_list handler_reach))(functions guestAst)=true/\ excludes_site Yll(fun f=>in_list handler_names f||in_list handler_reach f)(YfF true)=true/\ excludes_site Yll(fun f=>in_list handler_names f||in_list handler_reach f)(YfF false)=true/\ excludes_site Yll(fun f=>in_list creation_names f||in_list handler_reach f)YbT=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_destroys {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->Yl e=Yl a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->cheap_destroys(YfF d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle t To.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ok:excludes_site Yll(fun f=>in_list handler_names f||in_list handler_reach f)(YfF d)=true)by(destruct d;[exact(proj1(proj2 handler_closed))|exact(proj1(proj2(proj2 handler_closed)))]).
destruct(Ykq Yll(in_list handler_names)(in_list handler_reach)(proj1 handler_closed)(YfF d)e _ t(proj1 Me)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&N&L&Here&Enter&In).
destruct(named_one _ _ N)as[<-|[]].
pose proof(Yaa _ _ _ _ L)as Rc.
assert(b=YbT)as ->.
{ rewrite(Qch.entry_body caller _ _ _ _ _(YJ _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbI _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZv d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Ykl2 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YklB input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Ykky cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yd3 a pre en bs tx Eq Spre))].
refine(conj(YhE e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiN a pre en _ _ _ _ _ _ Pass(Yph pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(Ykq Yll(in_list creation_names)(in_list handler_reach)(proj1 handler_closed)YbT en _ t(proj1 Men)(proj2(proj2(proj2 handler_closed)))In ltac:(vm_compute;reflexivity))as(f&c1&x&args1&b&ls1&rt1&N1&L1&Here1&Enter1&In1).
destruct(named_one _ _ N1)as[<-|[<-|[]]].
- exact(creation_nonce_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 b ls1 rt1 L1 Here1 Enter1 t In1).
- destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfxB)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_destroys cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 t In1).
Qed.
End TrackCache.
End Qv1.
Module QzV.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD Qch QcK QxH QEF.
Import Qaq SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu QhM Qjl QMp.
Import Quc QaN MessageFields Qa6.
Import QaY.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU Qb3 QLI QE8 QLA QOI Qbj Qah Qvg QbO Qac QyU Qai QJ Qab QBa QY QnA Qdm QG Qae Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa QOc Qld Qkz QjZ QuB QDp Qya QAI Qhg QlR Qps QMx Qqr Qjz QCL.
Import QuB QDp Qya QAI Qhg QlR Qps QMx Qqr Qjz QCL QWb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Quc.child_msg_site.
  Lemma low_frame cacheTag(x z:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:memaddrs z=memaddrs x ->be z=be x ->(forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals z)key=FLOOKUP(globals x)key) -> (forall a,w2n a<scratchStart ->memory z a=memory x a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybw x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\Ycc x z bs tx msg fence first.
Proof.
intros D B G Low Before After(R&Ix&Fld&Links)Bundle.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yy1 ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;apply G;intro E;subst key;repeat destruct I as[I|I];try contradiction I;discriminate I. }
assert(L:forall a,w2n a+8<=scratchStart ->memory z a=memory x a)by(intros;apply Low;lia).
assert(Hz:Yn z hp)by(unfold Yn;rewrite(K _(or_introl eq_refl));exact Ptr).
assert(Frame:table_heap_frame x z hp hp).
{ constructor.
- exact Ptr.
- exact Hz.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
split;[exact(Ysn x z _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|split].
- refine(YJu cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Hz Al(conj(N.le_refl _)Lim)D B _ Before After _ Bundle).
+intros key I;apply G;intro E;subst key;repeat destruct I as[I|I];try contradiction I;discriminate I.
+intros q _ Bound0;apply Low;lia.
- intros owns Rt;exact(Yjg x z _ _ _ _ _ _ Rt D B K L).
Qed.
  Lemma child_binding_call(x:S)a b ls rt m:mapped x ->Ya x(strlit "cm")m ->a=[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)] ->QJ.entry_call x(strlit "start_child")a b ls rt ->b=child_body/\Ya(set_locals ls(dec_clock x))(strlit "cm")m/\Ya(set_locals ls(dec_clock x))(strlit "kind")(n2w 1) /\YiX(set_locals ls(dec_clock x))YfT.
Proof.
intros M Cm ->Enter.
pose proof Enter as(vs&Args&Look&_).
split;[rewrite(Qch.entry_body x _ _ _ _ _(proj1 M)Enter);reflexivity|].
pose proof(Yb6E x vs b ls rt(proj1 M)Look)as Sc.
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Cm in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yb6D in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Sc]].
Qed.
Lemma prelude_no_call(e x:S)c f a:Ya e(strlit "kind")(n2w 1) ->lreach YgJ(Yi0 e)c x ->YN c f a ->False.
Proof.
intros K L Here.
assert(V:eval(Yi0 e)(Var Local(strlit "kind"))=Some(ValWord(n2w 1))).
{ unfold Yi0;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Q:forall q u,lreach YgJ(Yi0 e)q u ->(q=YgJ \/q=panLang.Skip) /\u=Yi0 e).
{ intros q u R;induction R as[|p v q u R IH Down];[auto|].
destruct IH as[[->| ->] ->];[|inversion Down].
inversion Down;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |-_=>assert(w=n2w 0)as ->by(cbn[eval]in H,V;rewrite V in H;cbn in H;injection H as<-;reflexivity)end.
right;reflexivity. }
destruct(Q c x L)as([-> | ->] &_);contradiction Here.
Qed.
Lemma start_one(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfw(Yi0 e) ->cheap_destroys Yfw(Yi0 e)) ->cheap_destroys child_body e.
Proof.
intros C K All.
refine(cheap_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YvH _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap5 e K))in Run;injection Run as<-.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
  Definition generic_open(g z:S)m ev rec:=mapped z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 1) /\YiX z(strlit "csnap"::YfT) /\ FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ Y7 z/\empty_word z/\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\w2n m+176<=dimword 64/\w2n m<=w2n ev/\ memaddrs z(m+n2w 136)%w/\(Ymy g ->YiO z m) /\transfer_arguments g z m/\ (forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals z)key=FLOOKUP(globals g)key) /\ (forall q,w2n q<scratchStart ->memory z q=memory g q).
Theorem generic_cheap(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybm g Yfw z ->generic_open g z m ev rec ->cheap_destroys Yfw z) ->cheap_destroys Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(cheap_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbI _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yi0 e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yi0 e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yi0 e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YKR;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDD g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLH;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
  Theorem generic_quiet_cheap(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymy g ->cheap_destroys Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_cheap g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_cheap z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
  Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_cheap ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm g ->late_run lower Ybm g ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydh cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->cheap_destroys Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_cheap g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_cheap cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgU g z _ _ _ _ _ sender Pass Sender)(YgU g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End QzV.
Module QU2.
Import byte.
Import QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ Qqr QWb QiY QO7 QaN Qgv Qtk QHo QGQ QfE Qqe QJp QAC QIp Qld.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB Qsx QmG Qtz Qty Qtl QtA Qxf QtF Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP Qao.
Import SiteTracker Qgp QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0 QT Qag Qch Qjd Qjt QoS Qng Qo6 QbK QbO QaI Qac QnL QjS Qob QY Qoj QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 Qav QcK Qmm QcO.
Import Qxc Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QdU Qat.
Import QaF FrameIterationWork Qah QQ QbF Qji Qai.
Import QJ Qab QxE QtP Qgw QfL QqM QN QG QlU Qau QwJ Qkf Qv1 QQ7 QHj QlC QjG Qcl QkG QbZ Qw0 Qkz Qxl Qv0.
Import QCL QzV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition quiet_op(b:bool):N:=if b then 244 else 250.
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
Definition quiet_tail b:prog 64:=match prefix_target YgO[](quiet_body b)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example YklJ b:prefix_target YgO[](quiet_body b)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Ypn(quiet_op b))))(quiet_tail b)) /\ hasc(strlit "generic_call")(quiet_tail b)=false/\ excludes_site(Yl9[strlit "generic_call"])(fun _=>true)(Ydz(quiet_body b))=true/\ excludes_site Yll(fun f=>named[strlit "generic_call"]f||safe f)(quiet_body b)=true/\ keeps_key(strlit "cur_cont")Ynd(Ydz(quiet_body b))=true.
Proof. destruct b;vm_compute;repeat split;reflexivity. Qed.
Theorem quiet_site b(h x:S)c a:lreach(quiet_body b)h c x ->YN c(strlit "generic_call")a ->a=fst(Ylj(Ypn(quiet_op b))) /\exists pre,evaluate(Ydz(quiet_body b),h)=(None,pre) /\Yx pre=Yx x.
Proof.
intros L Here.
destruct(YklJ b)as(Cut&N1&Fr&_).
destruct(cut_state(Yl9[strlit "generic_call"])YgO ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(quiet_body b)_ h c x Cut Fr(YvH[strlit "generic_call"]_ _ _ Here eq_refl)L)as(v&pre&In&_&_&Run&Same).
destruct(Yf9 _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls&rt&val&t&_&_&_&_&Tail)].
- destruct Here as[_ E];split;[first[exact E|exact(eq_sym E)]|exists pre;auto].
- exfalso;exact(Ygf _ _ _ _ _ _ Tail Here N1).
Qed.
Theorem quiet_round b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yl h=Yl s ->cheap_destroys(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(Yey x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfo h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(YklJ b)as(_&_&_&Ok&Kc).
refine(cheap_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybm)as ->.
{ rewrite(Qch.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybm g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybm,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywj input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydz(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymy g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdDf(quiet_op b)y vs Ybm ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_cheap g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(YeQ input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma quiet_covered b f k:bodyof f=quiet_body b ->opcode_cheap f k.
Proof.
intros B;unfold opcode_cheap,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(quiet_round b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem delegatecall_covered:opcode_cheap(strlit "op_delegatecall")244.
Proof. apply(quiet_covered true);vm_compute;reflexivity. Qed.
Theorem staticcall_covered:opcode_cheap(strlit "op_staticcall")250.
Proof. apply(quiet_covered false);vm_compute;reflexivity. Qed.
End QU2.
Module QdN2.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG Qra QHl QIx QMD Qch QcK QxH QEF Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import Qw0 QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QCL Qa6g Qa6p Qa2j QaA3 Qfr QacZ Qbo QbE.
Local Opaque evaluate Yi guestAst.
    Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark YmG=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s YmG e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ykq pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yki name,s)=(None,t) ->False.
Proof.
unfold Yki;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yki name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yki name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yki in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YZs _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Ygf _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(Yew _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YZs _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Ygf _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match YmG with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached YmG s YmG e ->e=s.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct YmG eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaS pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOv s.
Proof.
intros C V;refine(pairs_lexical[check_name]YOv s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=YmG)as ->by(rewrite(Qch.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdN2.
Module QdN3.
Import QcVR Qtk.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qbl1 QdU Qat QT QU QaF QbO QJ Qab QmM Qpv QnN QY QN QG Qxc.
Import Qaq QdLF QwF QbU FrameIterationWork Qa3 QfS.
Open Scope N_scope.
Import QlU Qau QJ QIH QJd QcK.
Import Base Classical.
Import Qav QCK QIx Qjl.
Import SiteTracker Qaq QN Qcw QaG QU Qab.
Import QdLF QdLG.
Import QaF FrameIterationWork QbU.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
  Lemma YklK {F}(a b:prog 64)(s:state 64 F):fst(evaluate(Seq a b,s))=None ->fst(evaluate(a,s))=None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u];[exact E|reflexivity].
Qed.
Theorem YklL {F} f k(h x t:state 64 F)c args b ls rt:evaluate(YR,h)=(None,t) ->round_check f k=true ->code h=Yi ->reached YR h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->exists pc,let s:=Ybg(YaX h)pc in reached YR h Yz s/\fst(evaluate(Yz,s))=None/\eval h stop_test=Some(ValWord(n2w 0)) /\ eval s Yar=Some(ValWord(n2w k)) /\reached Yz s b(set_locals ls(dec_clock x)) /\ Yl(set_locals ls(dec_clock x))=Yl s.
Proof.
intros Run Check C R Here En;unfold round_check in Check;apply andb_true_iff in Check as[Check Nd];apply andb_true_iff in Check as[Check Han];apply andb_true_iff in Check as[Check Fin];apply andb_true_iff in Check as[T Gate].
pose proof(call_marked _ _ _ Here)as Q.
assert(Dead:forall p,(match p with panLang.Assign _ _ _=>true|_=>false end)=true ->excludes_site(invokes f)no_dispatch p=true)by(intros[];try discriminate;reflexivity).
destruct(down_dec(invokes f)_ _ _ _ h c x eq_refl Q R)as(v0&V0&R0&F0&P0).
injection V0 as<-.
pose proof(down_left(invokes f)_ T _ _ _ c x R0 C eq_refl Q Fin)as R1.
pose proof(reached_child _ _ _ _ _ _ P0(seq_left_run _ _ _))as P1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q R1)as(w1&G1&I1&F1&P2).
destruct(bool_decide(w1=n2w 0))eqn:Z1;cbn[negb]in I1,F1,P2;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I1);[exact C|reflexivity]].
apply bool_decide_spec in Z1;subst w1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I1)as(w2&_&I2&F2&P3).
destruct(bool_decide(w2=n2w 0))eqn:Z2;cbn[negb]in I2,F2,P3;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I2);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I2)as(pc&Pc&I3&F3&P4).
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I3)as(w3&_&I4&F4&P5).
destruct(bool_decide(w3=n2w 0))eqn:Z3;cbn[negb]in I4,F4,P5;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I4);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I4)as(er&Er&I5&F5&P6).
injection Er as<-.
exists pc;cbv zeta.
change(reached Yz(Ybg(YaX h)pc)c x)in I5.
set(s:=Ybg(YaX h)pc)in*.
assert(Cs:code s=Yi)by exact C.
pose proof(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2(reached_trans _ _ _ _ _ _ P3(reached_trans _ _ _ _ _ _ P4(reached_trans _ _ _ _ _ _ P5 P6)))))as Site.
assert(Whole:fst(evaluate(Yz,s))=None).
{ change(fst(evaluate(Yz,s)))with(fst(evaluate(Yz,Ybg(YaX h)pc)));refine(eq_trans(eq_sym F5)_);refine(eq_trans(eq_sym F4)_);refine(eq_trans(eq_sym F3)_);refine(eq_trans(eq_sym F2)_);refine(eq_trans(eq_sym F1)_).
refine(YklK _ _ _ _);refine(eq_trans(eq_sym F0)_).
exact(f_equal fst Run). }
split;[exact Site|split;[exact Whole|split;[exact G1|]]].
assert(Nm:invokes f Yz=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0&l0&r0&E0&Hit&P7).
pose proof(Qch.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yar)as[val|]eqn:Fetch;[|discriminate Args];injection Args as<-.
destruct(byte_word _ _ _ Fetch)as(w& ->).
assert(Op:Ya(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk&Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ P7(YbI _ _ _ _ _ _ _ _ _ Hit Here En))|reflexivity]].
Qed.
Lemma YklM {F}(s:state 64 F)ev n:YE s ev ->YeY s n ->spendable s ev<n.
Proof.
intros Active(child&rec&chain&E&C&Spill& ->);unfold YE in Active;rewrite Active in E;injection E as<-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail& ->);unfold spendable;change(Ybk s ev 64+Ybk s ev 192<Ybk s ev 64+Ybk s ev 192+1+Ygn s ev rec+YgY s tail);lia.
Qed.
End QdN3.
Module QdN4.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QeD QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qdq Qfe Qa3 Qtw.
Import QeD QcO Qfe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YklN:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start(Yh guestFn_run_frames)head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->2<=clock x ->Yli x).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head x Hd Pre On Late.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(_&Checked&_).
pose proof(YkfT input ctxt s0 k D Meter Checked)as Prem.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
exact(proj1(Above head Hd x Pre On ltac:(lia))).
Qed.
End QdN4.
Module QAG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import extra.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qjr QbYV QbI3 Qan QSv QRR Qa9.
Import Q45 QtX Qha QaT Q4C QUg QaC Qwf QQJ QdS Qa0.
Import QY9 QxN Q0e QLm QU QDS QS7 Qtp Q1l QOQ Q2F Qqf QEZ QbF Qeq QgS Q1F QmM Q4R Q4S QfL Qay.
Import Qpv Qae QOR QYz QTq Qcq QAC Qa6 Qda QjC QgW QdU Qah Qgy QWy Q1E QVb QmG Q3k QnN QaL Q3r Qat QT QLX QaF Qao QaE Qqe QQ QbO Qac Q1D Qai QJ Qb0 Qab Qaj Q3Z Q3Y QY QN QG Qak QlU Qkf Qau Q3q QFk QUl Qr2 QQx QbYY QbYZ QbYX Qdm Qds.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition YCE {F}(x:state 64 F)tx:=Yb6 x tx/\Ygg x tx.
Lemma YklO {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam x bs pl rows n bo arr tx log builder msg fence first ->YCE x tx -> (forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->memaddrs t=memaddrs x ->be t=be x -> (forall q,w2n q+8<=scratchStart ->memory t q=memory x q) ->YCE t tx.
Proof.
intros R(Order&St&Cr)Keys Dom Byte Keep.
pose proof R as(hp&_&_&_&H&_&Hi&BT&_).
assert(P:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
change(w2n hp<=scratchStart)in Hi.
destruct(YVw x t bs pl rows n bo arr tx log builder msg fence first hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a ltac:(lia)))as(Cells&Transfer).
split.
- apply(Yh7 x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)].
all:cbn[tx_rows List.In];auto 10.
Qed.
Lemma Y4B {F}(x t:state 64 F)tx:YCE x tx ->Yx t=Yx x ->memaddrs t=memaddrs x ->be t=be x ->YCE t tx.
Proof. intros(O&L)A B C;exact(proj2(YgQ6 x x t tx(n2w 0)(conj eq_refl(conj O L))A B C)). Qed.
Lemma YklP {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Ybw x bs pl rows n bo arr tx log builder msg fence first ->YCE x tx.
Proof. intros(_&_&O&L);split;[exact O|split;apply L;cbn[tx_rows List.In];auto 10]. Qed.
Theorem YklQ input ctxt s0 k(ex ef:S)v lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YCE ex tx ->YCE ef tx.
Proof.
intros D start At U P Time Sponge Gap After RM C Idx Order Addr Mode Run(Fields&Links).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YLw true ex en tx target eq_refl A)(YEO ex en bs target eq_refl B)). }
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Yf5 en2 tx(YD bs))by exact(YjB u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
assert(Finish:Yl ef=Yl z2)by(rewrite Ft1,Ft2,Final;reflexivity).
destruct(YgQF input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen)as(_&Paid).
destruct(YgQ6 ex ex en tx msg(conj eq_refl(conj Fields Links))eq_refl eq_refl eq_refl)as(_&Oe&Le).
destruct(YgQ6 en z en2 tx msg(Paid Oe Le)eq_refl eq_refl eq_refl)as(W&O2&L2').
destruct(YgQ7 en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)Gap After Me2 Sk Body2 O2 L2')as(V&Rest).
refine(proj2(YgQ6 ex z2 ef tx msg(conj(eq_trans V W)Rest) (f_equal(@Yx HostMemory.HostMemory)Finish)(f_equal(@memaddrs 64 _)Finish)(f_equal(@be 64 _)Finish))).
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma YLL {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof. intros(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_);exact RM. Qed.
Lemma YklR {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yd2 x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YCE x tx ->Ybw x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros(_&item&address&inner&_&_&_&_&Rows&_)Ix(O&L).
exact(proj1(Y6i x bs pl rows n bo arr tx log buf address msg fence first _ inner Rows Ix O L)).
Qed.
Lemma YklS input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Yjn ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->YLs ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(Yjn,ex)=(Some(panSem.Return v),ef) ->Ydh cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->YCE ex tx ->YCE ef tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed Lk.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Layout:=fun x:state 64 HostMemory.HostMemory=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(proj2(proj2(Y31 ex ef v(fun y=>rjbL ex ev rec y/\Layout y/\(account_snapshot ex y bs tx/\YCE y tx))Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)))).
{ intros x y E Dom B(Bx&Fx&Snap&Tx);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|split;[exact(Ycg ex x y bs tx Snap(Y0s x y bs tx(f_equal fst E)Dom B))|exact(Y4B x y tx Tx E Dom B)]].
refine(YiQ5 cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(refund_memory x y _)Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx&Snap&Tx);split;[exact(Yi39 x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop& [H Ptr Al Bounds _ _ Dom B Keep] &Keys&_).
assert(Fy:Layout y).
{ refine(YJu cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
split;[exact Fy|split].
2:{ exact(proj2(proj2(YgQ9 bs pl rows n bo arr tx log builder msg fence first x y hp(YLL x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx)(YLL y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fy)H Dom B(fun q _=>Keep q)) (proj1 Tx) (proj2 Tx))). }
{ pose proof Fx as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&A&_) &_) &_).
refine(Ycg ex x y bs tx Snap(Y9S x y bs pl rows n bo arr tx log builder msg fence first _ A(fun _ _ W=>W)Dom B _)).
intros h a Ph _ End _ _;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Keep a End). }
}
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached Yjn ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi35 input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(Yp9 ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (YdY ex en _ _ eq_refl Idx)Order eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ destruct(proj2(YiS9 cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X D Sys(reached_trans _ _ _ _ _ _ Visit In)U P ltac:(lia)KeyGap After Work(ex_intro _ target(conj Sponge(conj Order(conj(conj(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (conj(YjB ex en _ _ eq_refl Cache)(YdY ex en _ _ eq_refl Idx))) (conj eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl))))))Body(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz&Wz).
refine(conj Lz(conj(Ycg ex en z bs tx(Yd3 ex ex en bs tx eq_refl(Yji ex bs tx))Wz)_)).
exact(YklQ input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge KeyGap After(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(YjB ex en _ _ eq_refl Cache)(YdY ex en _ _ eq_refl Idx)Order eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl)Body(Y4B ex en tx Lk eq_refl eq_refl eq_refl)). }
exact(conj W(conj Buf(Yg9H input ctxt s0 k lower en z ec _ D U P Re Yi36 Yi37 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End TrackCache.
End QAG.
Module QSi.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qat QT QU QDS Qav Qao Qgy QQ Qaq QJ QN QcLq Qac QY Qab Qaj Qak Qp0 QCE QbFf Qbd6 Qad Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import Qaa QAE QkW QcLG QaF QLi QbZ Qas Qb1 QhX QbO Qqe QLX QsJ Qbd9 Qwd Qzr QfE QWy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklT {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaS _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhs op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3K]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No.
}
destruct Shape as(Mark& ->).
destruct(YgaJ op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YO5 x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity.
}
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi4r input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (YoT en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (YiT x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QSi.
Module QdN5.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qat QT Qao QQ Qaq QJ QN Qbd7 Qab Qaj QcLC Qp0 QCE Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QbS8 QAE QaF QLi QbZ Qas Qb1 QhX Qqe QLX QbS7 QsJ Qwd QfE QcMD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklU {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->forall site x args p ls rt,reached(YeD op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
exact(Yi6a a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba(proj1 Ix)Links W1 W2 J Cb).
Qed.
End QdN5.
Module QdN6.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qat QT Qao QQ Qaq QJ QN Qac QY Qab Qaj Qak Qp0 QCE Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QNl QAE QkW QaF QLi QbZ Qas Qb1 QhX QbO Qqe QLX QsJ Qwd Qzr QfE QcME QRG QNU QcMF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklV {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeD op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:Yi6c site=true).
{ unfold Yi6c;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity.
}
destruct(Yi6n _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
refine(Yi6o _ _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))_ Here0 Entry).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
refine(Yi6P input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _(or_introl eq_refl)Here Enter).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdN6.
Module QdN7.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLP QlT Qbf QT QAr QvB QU Qoo QaF Qao QbFD QFv Qvn Qbp Qah QbO4 QS7 Qkt Qtp Qqf QsJ QQ QbO Qbd Qac Qai Qaq QJ QbD QY Q2Z QaL QN Qb9q QkG QG Qak QcLQ. Import Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YklW {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YFd a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))).
}
pose proof(Yi3k input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(Yg9H input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yi3i Yi3j Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QdN7.
Module QdN8.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qat QT Qao QQ Qaq QJ QN Qbd7 QY Qaf Qab Qaj Qp0 QCE Qad Qtj Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QaL Qaa QBB QbS8 QAE QkW QcLG Qqf QbD QaF QLi QbZ Qas Qb1 QhX Qcd QbO Qqe QLX QbS7 QbS6 QbS5 QsJ ReachKey Q0g Qwd Qzr QfE Qbp QcME QNU QjC Qeq QcLQ Q1D QX4 QS7 QcMH. Import QdN7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklX {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->YcQ(before_mark Yb4(Yh f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YklW input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
End QdN8.
Module QdN9.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qao QS7.
Import SourceSemantics.
Import QsJ QG Qai Qan Qeq Qa9 QU Qgy Qah Qac QY QJ Qjr Qab QgS QjC Qak QbI3 QEZ Q1l Qqf Qbs QDS Qoo QaU Q2F QbD QaF Qbp Qaq QZ QNl. Import Q0i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YklY {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3B(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\Yj z ev 112=Yj x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi34 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)as((Bz&Pz) &Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(Yg9H input ctxt s0 k lower en z ec _ D U P Re Yi36 Yi37 Body Logic.I Lz(proj2(proj2 Ien))))).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3A input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q&Slot).
exact(conj Q Slot).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi38 en z ex C Body).
Qed.
Lemma YklZ {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3B(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(YklY input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End QdN9.
Module QdNA.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qat QT Qao QQ Qaq QJ QN Qbd7 QY QjG Qab Qaj Qp0 QCE Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QaL QNl QcLE QOQ Qaa QaJ QBB QbS8 QAE QkW QcLG Qqf QbD QaF QLi QbZ Qas Qb1 QhX Qcd QbO Qqe QLX QbS7 QbS6 QbS5 QsJ ReachKey Q0g Qbd9 Qwd Qzr QfE Qbp QWy Qbd8 QRG. Import QdN9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykla {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Ydx Yic f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcQ(before_mark Yb4(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
refine(YklZ input ctxt s0 k lower a u e e ev rec Yb4 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
refine(Yi6P input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdNA.
Module QdNB.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcLP Qbf QX4 Qwd QbWm Qbty Qcz Qat Qzr QT Qag Qp0 QkW Qav QIs Qcl Qan QaF Qaa Qao QfE Qgy QT2 Qtj QQ Qa9 Qac QcMS QcMP Q1D Qbe7 QyU QcMJ QcMI Q0p Q0Q Qai Qaq QJ Qab QY QN QG Qak Qad.
Import SourceSemantics Parameters.
Import extra.
Import QcMT. Import Q0i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
End Transit.
Theorem Yklb {ow} input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yga e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->reached(YeD op)e(Yi6q op)z ->Yd2 z bs pl rows n bo arr tx log builder msg fence first ->scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yi6q op)z(Yi6w op)m ->Yi7T z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp&Sp&Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))).
}
destruct(Yi6y op Op)as(_&Spine&_&Check&_).
destruct(YfM _ _ _ _ _(Qbty.sequence_spine_path YrV YhA1 expansion_closed _ Spine z m _(proj1 Mz)Rm eq_refl))as(t&Run&Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Initial:Yi7T z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]].
}
assert(T:Yi7T z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(Yi7Y z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V&I).
destruct(YgZ YrV _ _ _ _ _ _ _ _ At R Here)as(site&Rx&Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Yi6x in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(Yb2 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy&_&By&_).
exact(Yi7W z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yi7Z z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yi7Z z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YYb op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(YFd a u e x y Yb4 _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty&Hit).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(F:Yl x=Yl z).
{ destruct Op as[->| ->].
- destruct(YgZ YrV _ _ _ _ _ _ _ _(reached_root(Yi6q 241)z)R Here)as(w&Q&H).
apply(Yi6t _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YN]in H;try contradiction;destruct H as[->_];reflexivity.
- pose proof(YaS _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp.
}
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(Yi7S input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy&C&Reg).
refine(Yi7U z ev bs pl rows n bo arr tx log builder msg fence first en y(Yi7X z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Y7K en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy].
}
apply(Yi7W z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QT2.reached_byte_order _ _ _ _ Rm).
Qed.
End QdNB.
Module QdNC.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QX4 Qwd Qbd8 QbWm Qbd5 QNU Qzr Qb1 QT Qp0 QkW QLX Qav QbZ QaF Qao QAE QfE QbI Qgy Qqe QOQ Qqf QQ QbO QcMH QcMP Q1D QcMK Qbe7 QRG QcMD QyU QcMR QcML QcMI Q0Q QcMT Qai Qaf Qaq QJ Qab Qaj QY QN QG QdY QLi QhX Qas.
Import SourceSemantics Parameters.
Import extra.
Import QcMU. Import QdMp QdN8 QdNA QdN5 QdNB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklc {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Yad a ev ->reached(YeD op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeD op)e(paid_tail op)z/\lower<=clock z/\ Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ Ymi z x ev msg/\Yfk z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi7b input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site YgRL D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk ltac:(rewrite(Yi6r op Op);reflexivity)ltac:(lia))as(z&Rz&Tail&Scratch&Iz&prior&Rp&Tp&Ip&Cp&Reg).
destruct(YgZy YrV sender_site YgRL sender_closed _ _(proj1(Yi6y op Op))z x site(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as(m&Rm&Rest).
pose proof(Yklb input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im&C1&R1).
pose proof(reached_trans _ _ _ _ _ _ Rz Rm)as Am.
assert(Bank:rjbL e ev rec m).
{
refine(Yi74 op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yx _)En:Yx e=Yx a)as E.
split;[exact(conj(Yey a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yed a e ev E Pb)|exact(proj1(proj1 J))].
}
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Ykl7 input ctxt s0 k lower a u e e ev rec Yb4 _ q av D U Saved Site Rd DRun Low Fe Gap Call(fun y b ls rt R Enter=>YklU input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)).
}
apply orb_true_iff in W as[W|Al].
- exact(Ykla input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+exact(YklX input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+intros y b ls rt r t R;pose proof(YaS _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
split.
- exact(Yi75 op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yi7P op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YCY m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2&R2).
exact(conj(YqY prior z x ev msg Cp(YqY z m x ev msg C1 C2)) (YqH prior z x bs tx msg fence first Reg(YqH z m x bs tx msg fence first R1 R2))).
Qed.
End QdNC.
Module QdND.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt Qbd9 Qwd Qbd8 QbWm Qbd5 Qbd7 QNU Qzr Qb1 QT Qp0 QkW QLX QbZ QaF Qao QAE QfE QbI QaJ Qgy Qqe QOQ QcLE QsJ QQ QbO Qac QcMU QcMP Q1D QcLt QcMN Qai QbFf Qaq QJ Qab Qaj QY QN QG QCE QLi QhX Qas.
Import SourceSemantics Parameters.
Import extra.
Import QcMW. Import QdNC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykld {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Yad a ev ->reached(YeD op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeD op)e(YgaC op)z/\lower<=clock z/\ Yd2 z bs pl rows n bo arr tx log builder msg fence first/\ Ymi z x ev msg/\Yfk z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
destruct(Yklc input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
assert(Call:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi6r op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Yi6r op Op);reflexivity).
destruct(YgZy price_site price_leaf Y30 price_leaf_closed _ _(proj1(YgaD op Op))e mid _(proj1 M)Path Mark)as(s&Price&Tail).
destruct(YgaJ op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live&Is&_) &Orig).
exists s;split;[exact Price|split;[pose proof(Yay _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YIy s mid x ev bs tx msg fence first _ Pass).
refine(Yi7h input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _ D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(YgZ Yb4 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhs op)]Rd Price(conj eq_refl eq_refl))as(q&R&H).
exact(reached_trans _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YO5 s q _ _ _ l ty H Enter))).
Qed.
End QdND.
Module Q4I.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd Qbd6 QNU QbS8 Qb1 QT Qp0 QLX Qav QbZ QaF Qao QAE QfE QbI Qgy Qqe QQ QbS7 QcMN QcMO QyU QcMW Qai Qaq QJ Qab Qaj QN QG QCE QLi QhX Qas.
Import SourceSemantics Parameters.
Import Q1E. Import QdND.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaG m ax)(functions guestAst)=true.
End PriceReach.
Lemma Ykle {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Yad a ev ->reached(YeD op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd2 x bs pl rows n bo arr tx log builder msg fence first/\ Y0o a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
destruct(Ykld input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
apply(YIy a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YIy e mid x ev bs tx msg fence first(Yi7l op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
Qed.
End Q4I.
Module QdNE.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import extra.
Import alist.
Import QT Qoo QaF Qao Qbp Qah Qtp QsJ QQ QbO Qac QT5 Qai Qaq QJ QY QN QkG QG Qak.
Import SourceSemantics.
Import QcVi. Import QdN7 Q0i QdMf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yklf {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->Y82(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YklW input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiUd input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Yp9 o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma Yklg {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8p(set_locals ls(dec_clock x))) ->Y82(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Ykkv input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YJZ input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QdNE.
Module QdNF.
  Import QaU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QDS Qoo QcLX QaF Qao Qbp Qah Q2F QNl Qqf QQ Qac Qai QcLY Qaq QJ QY QN QG Qak.
Import SourceSemantics.
Import QcRh. Import QdN9 Q0i.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yklh {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3B(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YklZ input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi44 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi47 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi38 en z ex C Body).
Qed.
End QdNF.
Module Q5b.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 Qwd QdU QNU Qzr Qb1 QT Qp0 QkW QLX QbZ QaF Qaa Qao Qcd QAE Qbp QaG QfE QbI Qtj Qqe QsJ QQ QbO QjG Q1D QWy QRG QcMD QcMF Q1E QVb Qai Qaf Qaq QJ Qab Qaj QcVi QcRh QcRi QY QaL QN QG QLi QhX Qas Qad.
Import SourceSemantics Parameters.
Import extra.
Import QZm. Import QdMp QSi QdN5 QdN6 Q4I QdNE QdNF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykli {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->Y82(before_mark Yb4(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yklf input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma Yklj {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Ydx Yic f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->Y82(before_mark Yb4(Yh f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
refine(Yklh input ctxt s0 k lower a u e o ev rec Yb4 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
refine(Yi6P input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma Yklk {ow} (o:S)input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev -> (Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->Y82(YeD op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(YklT input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YeD op)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(YklU input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter).
}
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(Ykl7 input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here Seeds x p ls rt r z At Ix Enter Run Fl).
- exact(YiKs _ e o ev rec site args Me Fr Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Run Fl).
}
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yklg input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Ykle input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YLY op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a z addr Reg Key)))) |right No=>Yi5M _(YklV input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)).
}
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(Yklj o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(Ykli o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Q5b.
Module Q5c.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdU Qat QT Qqe QOQ QbO QbF QWy QRG Q0Q QJ Qab Q1S Q1m Q23 QZm QAC QN Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Q3N. Import QSi Q5b.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
End TrackCache.
End Q5c.
Module QdNG.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q4j QdU Qat QT Qqe QaN QbO QbF QJ Qab Q0J Q3N QcW3 QAC QN Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import QcW4. Import Q5c.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
End TrackCache.
End QdNG.
Module Q5d.
  Import Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 Qwd Qb3 Qat Qzr Qb1 QT Qp0 QkW Qoo QLX QbZ QaF Qaa Qao QAE QfE QaE QaU Qtj Qqe QQ QbO Qac Q1D Qai Qaf Qaq QJ Qb0 Qab Qaj Q3Z Q3Y QY QN QG Qak QLi QhX Qas Qad QlU Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import Q3q. Import Q0i.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykll {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeD 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycc x fin bs tx msg fence first/\ Ydh cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
destruct(YFd a u e x fin Yb4 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
assert(Keep:Ycc inner fin bs tx msg fence first).
{ intros own R;exact(proj1(YiUP X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _ D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run own R)).
}
destruct(YiTx input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)_ ws item items D Site Rp U Saved Lz Floor Before After Work Ien Arg Range(conj Rows Place)Run)as((Next&Post) &Snap).
split;[exact(Yfa x inner fin _ _ _ _ _(Ya3 x inner _ _ _ _ _ eq_refl)Keep)|].
split;[|exact(Ycg x inner fin bs tx(Yd3 x x inner bs tx eq_refl(Yji x bs tx))Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Q5d.
Module Q5e.
  Import QS4 Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QgW Qwd QGC QdU Qb3 QNU Qat Qzr Qb1 QT Qoo QbZ QaF Qao QaG QfE QbI Qah QaE Qgy QaU Qqe QQ Qt5 Qod Qac QWy Q1E QVb Qai Qaq QJ Qb0 Qab QmG QTr Q3k QnN QY QaL QN QG Qak QhX Qas Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import Q3r. Import Q0i QSi Q4I.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklm {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeD op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycc x z bs tx msg fence first/\ Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(YklT input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Ykle input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YFd a u e x z Yb4 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5N op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr Ev At Yes Here En Ix(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
assert(Res:Ycc x z bs tx msg fence first).
{ intros own R;exact(proj1(YiUQ X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)En Run Fl(proj1 Lay)Ix(or_introl(Yw7 bs tx msg fence first x key Key(proj2(proj2 Ix))))Arg own R)).
}
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiT x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)kb ws item items Before After x en eq_refl(conj Rows Place))as(Old&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key/\ Yfm en bs key \/Yfr en tx 8 20 key/\Yfr en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:Yec en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left].
}
left;exact(Ygl en bs tx key(proj2(proj2 Ien))Mode).
- right;exact(YlT en bs tx msg fence first key(Ycf x en _ _ _ _ _ _(Ya3 x en _ _ _ _ _ eq_refl)New)(proj2(proj2 Ien))).
}
destruct(YiQw input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items key rv ws item kb D M0 Site Rp U P(conj Cache Old)Before After(proj1 Lay)Work Mode Arg Run Lz)as(Post&Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(Ycg x en z bs tx(Yd3 x x en bs tx eq_refl(Yji x bs tx)) (Y3n input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Run Lz(proj1 Lay) (proj1 Ien)key Mode Arg)).
}
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Q5e.
Module QdNH.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q4j QdU Qat QT Qqe QaN QbF QWy QJ Qab QcW4 Q3q Q3r QAC QN Qkf Qau.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import QJp. Import QSi QdNG Q5d Q5e.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
End TrackCache.
End QdNH.
Module QdNI.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLP Qbf QT QU Qoo QaF Qao QbFD Qbp Qah QcLQ Qkt Qtp QsJ QQ QbO Qbd Qac Qai QcLY Qaq QJ QbD QB8 QY Q2Z QaL QN Qb9q QkG QG Qak QcO0 QcO1. Import QdN7 Q0i.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Ykln {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YiBf(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YklW input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YFd a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiBi input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Yp9 o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QdNI.
Module QdNJ.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 Qwd Qzr Qb1 QT Qp0 QkW QLX QbZ QaF Qaa Qao Qcd QAE Qbp QfE Qtj Qqe QQ QbO QjG Q1D QRG Qai Qaf Qaq QJ QbD Qab Qaj QcNx QY QN QG QLi QhX Qas Qad QNl Qqf QZ QcO0.
Import SourceSemantics Parameters.
Import extra.
Import QcO2. Import QdNI QdN9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklo {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->YiBf(before_mark Yb4(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Ykln input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma Yklp {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Ydx Yic f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcQ(before_mark Yb4(Yh f0))e(Yi3C o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0&Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0/\Yj z0 ev 112=Yj x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)).
}
refine(YklY input ctxt s0 k lower a u e o ev rec Yb4 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
refine(Yi6P input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdNJ.
Module QdNK.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU QNU Qzr Qb1 QZ QT QbZ QaF Qao Qcd QaG QfE QbI Qbm Qqe QNl Qqf QQ QjG QWy QcO2 QcMD QcMF Q1E QcO3 QVb Qai Qaq QJ QbD Qab Qaj QcO0 QcP0 QY QaL QN QG QdY QhX Qas.
Import SourceSemantics Parameters.
Import extra.
Import QcOK QcP1. Import QSi QdNA QdNJ QdN5 QdN6 Q4I QdMq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklq {ow} (o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev -> (Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args -> ((base=ev/\off=112) \/(o=e/\YiE5 e op ev rec base off site f args)) ->YcQ(YeD op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(YklT input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply YiE6;[exact Fr|exact Mode|].
exact(Ykl8 input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>YklU input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)).
}
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply YiE6;[exact Fr|exact Mode|].
exact(Ykl9 input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Ykle input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YLY op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a z addr Reg Key)))) |right No=>Yi5M _(YklV input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)).
}
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> &WordKeep)].
+exact(Yklp o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+intros x p ls rt r z At(Ix&Slot)Enter Run Fl.
exact(conj(Ykla input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl) (eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply YiE6;[exact Fr|exact Mode|].
exact(Yklo o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
Lemma Yklr {ow} base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->evaluate(YeD op,e)=(r,pre) ->YaZ r ->YSL ev base off -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args -> (base=ev/\off=112) \/YiE5 e op ev rec base off site f args) ->rjbL e ev rec pre/\Yj pre base off=Yj a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(Yey a e ev rec Data Ex)as Se.
pose proof(Yed a e ev Data Pb)as Be.
assert(Ae:Y7 e)by(unfold Y7,YaH in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yj e base off=Yj a base off)by(unfold Yj;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite<-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YiE4 base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(reached_trans _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(Yklq e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.
Lemma Ykls {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->evaluate(YeD op,e)=(r,pre) ->YaZ r ->rjbL e ev rec pre/\Yj pre ev 112=Yj a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(Yklr ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QdNK.
Module QdNL.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU Qzr Qb1 QT Qaw QbZ QaF Qao QaG QfE QbI Qah Qgy Qtj Qqe QQ Qac QWy QcMN QcOx Q1E QcMO QVb QcOy QcOz Qai QJ Qab QcP1 QY QaL QN QG QhX Qas.
Import SourceSemantics Parameters.
Import extra.
Import QcP2. Import Q0i QSi Q4I QdNK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklt {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->evaluate(YeD op,e)=(None,pre) ->Y0o a pre ev bs tx msg fence first/\ Yd2 pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YiE1 op e pre Op Me Prefix)as(site&x&args&ls&rt&rv&z&At&Yes&Here&En&Run&Data&Dom&Byte&_).
pose proof(YklT input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Ykle input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YFd a u e x z Yb4 _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz&Rp).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5N op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt Op Me Fr Ev At Yes Here En Ix(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Reg Key)))as(addr&Key&Arg).
set(c:=set_locals ls(dec_clock x))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YiDx start c lower M(Yab _ _ _ D)U P Hit(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(Ykls input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack&_) &_) &_).
destruct(YiDz c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp&Sp&Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Ymg bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YiE2 input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass&Tz).
split.
- exact(YIy a x pre ev bs tx msg fence first(conj Keep Reg) (YIy x c pre ev bs tx msg fence first Enter(YIy c z pre ev bs tx msg fence first Pass(Yi7D z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(YiT z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YiDy op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End QdNL.
Module QdNM.
  Import Qdm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU Qb1 QT QbZ QaF Qao QfE QbI Qah Qqe QQ Qac QVb QcP2 Qai QJ Qab Qbfy QY QaL QN QG QhX Qas.
Import SourceSemantics Parameters.
Import extra.
Import QIp. Import QdNL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklu {ow} input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->Ybw pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YghG h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yklt input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b&p&r&n' &bo' &ar&tx' &lg&tag&m&f&j&R' &_&Order&Linked).
assert(Tables:Ybw pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct R' as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts' &_).
rewrite Ts in Ts';injection Ts' as<-.
exact(conj R(conj Reads(conj Order Linked))).
}
destruct(YLY 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QdNM.
Module QQW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QgW QaG Q1E QVb QmG Q3k QnN Q3r Q4I.
Import Qp0 QLX Qtj QsJ Q1D Qaf Q3Z Q3Y Q3q Q0i QX4 Qwd QdU QkW Qav QAE QWy QRG Q0Q Q1S Q1m Q23 QZm QLi Q3N Q5b QaD QQx QCV Qcq QaK Qha Qbn Qaj Qbv Qbl QaT Qc2 QiN Q4C QUg QGb Qtk QUX QNU QQh Qzr QbZ Qcd Qbp QjG Qud Qa6 QlU Qkf Qau QLm Qb3 Qb1 QT QU QDS Qoo QaF QfE QbI Qqe QOQ Q2F Qqf QbO QbF Qac Qai Qb0 QgS Qab Q1F QmM Q4S QfL QY QaL Qay QhX Qas Qat Qda Qlt QYz QqN QZ QiP Qaa Qao QzK QaE QaU QQ Qir Qaq QJ QAC Qpv QN QG Qak Qad QFk QUl Q2E Qdm Q1q Q45 Q0J QWT QSi Q5e Q5d Q5c QAG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklv {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yj s msg 152=Word tab ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YCE s tx ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YCE t tx.
Proof.
intros M Ev(D&Slot)Field0 Rs(Floor&Links)Addr Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tables:Yam en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycr s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yj en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YgR5 en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Floor(remaining_frame s en tx eq_refl Links)Field M eq_refl eq_refl eq_refl SetCall)as(Msg32&High&FloorF&LinksF).
refine(Y4B fin t tx(conj FloorF LinksF)_ _ _);[exact(f_equal(@Yx _)FrT)|exact(f_equal(@memaddrs 64 F)FrT)|exact(f_equal(@be 64 F)FrT)].
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma Yklw {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeD op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YCE x tx ->YCE z tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed Lk.
pose proof(YklT input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Ykle input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YFd a u e x z Yb4 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5N op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr Ev At Yes Here En Ix(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run). }
pose proof(YklR cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed Ix Lk)as Tx0.
pose proof(Yeg x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tx0)as Ten.
destruct Key as[SeparateKey|New].
- exact(YklP z _ _ _ _ _ _ _ _ _ _ _ _(Yi3X input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first rv D(reached_trans _ _ _ _ _ _ Site Rp)U P Ten Arg SeparateKey(proj1 Lay)Run Lz)).
- exact(YklP z _ _ _ _ _ _ _ _ _ _ _ _(proj1(Y0W input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first rv D(reached_trans _ _ _ _ _ _ Site Rp)U P Ten Arg(Ycf x en _ _ _ _ _ _(Ya3 x en _ _ _ _ _ eq_refl)New) (proj1 Lay)Run Lz))).
Qed.
Lemma Yklx {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeD 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YCE x tx ->YCE fin tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Lk.
destruct(YFd a u e x fin Yb4 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Sen.
pose proof(YklR cacheTag inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sen Ien(Y4B x inner tx Lk eq_refl eq_refl eq_refl))as Ten.
exact(YklP fin _ _ _ _ _ _ _ _ _ _ _ _(YgRv input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _(or_intror Range)Arg Ten)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma prefix_call {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QNU.sender_site site=true) ->forall x p ls rt rv z,reached(before_mark Yb4(Yh f0))h site x ->Q x ->YCE x tx ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->Q z/\account_snapshot x z bs tx/\YCE z tx.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YklT input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Lk Enter Eval Good.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
assert(Visit:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter.
}
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
pose proof(YiUv cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix)as(Qz&Sn).
refine(conj Qz(conj Sn _)).
assert(Fnm:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
set(u0:=set_locals ls(dec_clock x))in*.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u0 z _(proj1 Mx)Eval). }
destruct(Ysz start u0(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Root Visit))as(amount&Arg&Small).
destruct Ix as((((_&St&_&_) &Lx&_) &Bf&Ga) &_).
destruct(Yqm u0 z ev rec amount rv Mx Fr Gap Ga Bf St Arg Small Eval)as(_&_&_&Keys&_&Lowm).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Be&_).
refine(YklO x z _ _ _ _ _ _ _ _ _ _ _ _(YLL cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lx)Lk _ Dom Be _).
- intros g I;apply Keys;cbn in I|-*;tauto.
- intros q End;exact(Lowm q End).
}
assert(Wm:Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaS _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
}
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiVY s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
pose proof(YiUt cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix)as(Qz&Sn).
refine(conj Qz(conj Sn _)).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fnm:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Look)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Y4D(set_locals ls(dec_clock x))z ex(proj1 Mx)Eval). }
destruct Key as(addr&Arg&_).
destruct R as(aa&ak&RMx&_&E&_).
destruct Ix as((((_&St&_&_) &_) &_) &_).
refine(Yklv(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 168)addr rv bs pl rows n bo arr tx log builder msg fence first Mx(proj1(proj1 St))_ _(Ycr x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMx) (Y4B x(set_locals ls(dec_clock x))tx Lk eq_refl eq_refl eq_refl)Arg Eval).
- split;[apply(Ycm x ev 168 Mx Fr);[lia|reflexivity]|exact(Ybs x ev 168)].
- rewrite E;exact(Ybs x msg 152).
}
pose proof Ix as Qx.
pose proof(reached_trans _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(Yklk x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycc x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx/\YCE z tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yo by(pose proof(w2n_lt ev);lia);lia].
}
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)].
}
split.
- refine(YqH h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell.
}
assert(Seedp:(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ intro Kind.
refine(YX9 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia. }
assert(Names:f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost").
{ destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YKG f W Ne Nw). }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct Names as[->|[[-> ->]|Kind]].
- destruct(Yklm cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Old)as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
exact(Yklw input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Old Lk).
- destruct(Ykll cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old)as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
exact(Yklx input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old Lk).
- destruct(YiV1 cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Seedp Kind))as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
pose proof(Seedp Kind)as Sd.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Y4B x en tx Lk eq_refl eq_refl eq_refl)as Len.
pose proof Enter as(vs&_&Found&_).
destruct Kind as[->| ->].
+assert(Fnm:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Eval). }
destruct Sd as(target&Sponge&So& (Rm&Ca&Id) &Addr&Tg).
exact(YklQ input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Site Reach)U P Lz Sponge KeyGap After Rm Ca Id So Addr Tg Eval Len).
+assert(Fnm:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yi38 en z ex(proj1 Mx)Eval). }
exact(YklS cacheTag input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Reach U P Lz KeyGap After Work Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Sd Eval(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Old)Len).
Qed.
End TrackCache.
End QQW.
Module QCQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QHo Qb1 QJp QIp QnA Qba QhX QcW5 QdNH.
Import QnD QC9 QUX QQh Qa6.
Import Qtk Q4j QNU Qzr Qcd Qbj QfE QjG QcW2 QAC Qud Qld QBO Q1B QuH Qku QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf Qbp QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QgW QzQ QGb QLm QZ QU QcMY QaU QfJ Qbm Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD QbZ Qa5 Qao QaG QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA Qx0 QiH QhE QY Qj1 QT Qxf QtF QfR.
Import Qyo Qxx.
Import QdU Qat Qd5 Qcq QaF FrameIterationWork QbI QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import Qaf Qaq QBc Qda Qqf QcOM QBa Q4Z Qay Qra Qav SiteTracker QcK QdMh QdMk QdMt Qmm QhM Qjl.
Import QbL QdMe QdN1 QdNL QdNM Qdm QWT QlU Q5O QGQ QGP QDV Qkz QjZ QeN Qbf Qt9 Qw0 Qv1 QAG QQW.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition paid_names:=[strlit "generic_call"].
Definition paid_skipped:=[strlit "generic_call"].
Fixpoint paid_clean(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|Datatypes.S n=>match todo with[]=>seen|f::rest=>if in_list seen f||in_list paid_skipped f then paid_clean n seen rest else paid_clean n(f::seen)(ep_callees(match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end)++rest)end end.
Definition paid_reach:=Eval vm_compute in paid_clean 4000[](ep_callees(Yh guestFn_op_call)++ep_callees(Yh guestFn_op_callcode)).
Example paid_closed:forallb(YaG Yll(in_list paid_reach))(functions guestAst)=true/\ excludes_site Yll(fun f=>in_list paid_names f||in_list paid_reach f)(Yh guestFn_op_call)=true/\ excludes_site Yll(fun f=>in_list paid_names f||in_list paid_reach f)(Yh guestFn_op_callcode)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation generic_only:=(Yl9[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Definition arm(p:prog 64):=match p with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition rest(p:prog 64):=match p with Seq _ b=>b|_=>panLang.Skip end.
Definition cond(p:prog 64):=match p with Seq(If g _ _)_=>g|_=>Var Local(strlit "x")end.
Example paid_cut:prefix_target Yb4[](Yh guestFn_op_call)=Some YTB/\prefix_target Yb4[](Yh guestFn_op_callcode)=Some YTC/\ free(before_mark Yb4(Yh guestFn_op_call))=true/\free(before_mark Yb4(Yh guestFn_op_callcode))=true/\ YTB=Seq(If(cond YTB)(arm YTB)YvG)(rest YTB) /\YTC=Seq(If(cond YTC)(arm YTC)cc_pay)(rest YTC) /\ free(arm YTB)=true/\free(arm YTC)=true/\free(rest YTB)=true/\free(rest YTC)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sat_reader:arithmetic_reader 5(strlit "sat_word")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma free_out(p:prog 64)(s:S)q x:free p=true ->lreach p s q x ->generic_only q=true ->False.
Proof. intros O L Q;pose proof(Y3j generic_only generic_only q(Y3k generic_only generic_only p s q x O L));congruence. Qed.
Lemma sat_walk k sh a b(e:S)q x:code e=Yi ->lreach(DecCall k sh(strlit "sat_word")a b)e q x ->generic_only q=true ->exists u,lreach b u q x/\Yx u=Yx e/\code u=Yi/\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Ce L Q;destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&_&Next)].
- vm_compute in Q;discriminate Q.
- destruct(Yz9 _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz&Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
eexists;split;[exact Next|].
split;[unfold Yx;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Lemma pay_walk pay(v:S)c x args b ls rt:(pay=cc_pay \/pay=YvG) ->code v=Yi ->lreach pay v c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->b=Yh guestFn_generic_call/\Yx x=Yx v/\YFr v(set_locals ls(dec_clock x)).
Proof.
intros Pay C L Here Entry.
pose proof(YvH[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Sh:Yfy5 pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1&L1&M1&C1&Slots1).
rewrite E2 in L1;destruct(sat_walk _ _ _ _ _ _ _ C1 L1 Q)as(e2&L2&M2&C2&Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3&L3&M3&C3&Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4&L4&M4&C4&Slots4).
rewrite E5 in L4;pose proof(fun H=>lone_call _ _ _ _ _ _ H L4)as Lone;destruct(Lone Logic.I)as(-> & ->);clear Lone.
cbn[YN]in Here;destruct Here as(_& <-).
pose proof Entry as(vs&Eval&Look&_);rewrite C4 in Look.
split;[exact(Yaog _ _ _ _ Look)|].
split;[rewrite M4,M3,M2,M1;reflexivity|].
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YVd \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yfy2 _ _ _ _ _ _ A3 A4 Eval Look)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite<-(f_equal fst M4:memory e4=memory v).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm.
Qed.
Lemma paid_site op(h:S)c x args b ls rt:(op=241 \/op=242) ->mapped h ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->b=Yh guestFn_generic_call/\exists tgt v pre,caller_path Yb4 tgt v(Yh(Yax op))h/\ evaluate(before_mark Yb4(Yh(Yax op)),h)=(None,pre) /\Yx pre=Yx v/\Yx x=Yx v/\ YFr v(set_locals ls(dec_clock x)).
Proof.
intros Op M L Here Entry.
pose proof(YvH[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
destruct paid_cut as(T1&T2&F1&F2&S1&S2&A1&A2&R1&R2).
assert(Sh:exists tgt pay,prefix_target Yb4[](Yh(Yax op))=Some tgt/\free(before_mark Yb4(Yh(Yax op)))=true/\ tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true/\free(rest tgt)=true/\(pay=cc_pay \/pay=YvG)).
{ destruct Op as[->| ->];[exists YTB,YvG|exists YTC,cc_pay];repeat split;auto. }
destruct Sh as(tgt&pay&T&F&E&A&R&Pay).
destruct(cut_state generic_only Yb4(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)as(v&pre&Lv&Path&Rv&Run&Same).
pose proof(YJ _ _(proj1 M)_ _ Rv)as Cv.
assert(Lp:lreach pay v c x).
{ rewrite E in Lv;destruct(Yew _ _ _ _ _ Lv)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFn _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
- exfalso;exact(free_out _ _ _ _ R In Q). }
destruct(pay_walk pay v c x args b ls rt Pay Cv Lp Here Entry)as(B&Mx&Ad).
split;[exact B|exists tgt,v,pre;repeat split;assumption].
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma paid_links_prefix(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop)f0 pre r:let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->Y7 h ->Layout h -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QNU.sender_site site=true) ->forall x p ls rt rv z,reached(before_mark Yb4(Yh f0))h site x ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YCE x tx ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\Qda.account_snapshot x z bs tx/\YCE z tx) ->YCE h tx ->evaluate(before_mark Yb4(Yh f0),h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\Layout pre/\Qda.account_snapshot h pre bs tx/\Yj pre ev 88=Yj h ev 88/\YCE pre tx.
Proof.
intros Layout Kind M Fr Gap St Before After Buf Arena Seed Wr Lk0 Run Flow.
destruct(YiUp h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>(Layout x/\YpO h x ev) /\(Qda.account_snapshot h x bs tx/\YCE x tx)).
assert(Move:forall x y,Ypk x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap&Lk);split.
- split;[exact(Yvv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(Gl&Dom&Byte&Low).
split.
2:{ refine(YklO x y _ _ _ _ _ _ _ _ _ _ _ _(YLL cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L)Lk _ Dom Byte Low).
intros g _;now rewrite Gl. }
exact(Ycg h x y bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ylk h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y7 pre) /\ record_words h pre rec).
{ refine(YgXO h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap&Lk) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Lk Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next&LkZ).
exact(conj(conj(conj Wz(conj ExtZ(conj(Ycg h x z bs tx Snap Next)LkZ)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(conj(Yji h bs tx)Lk0)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap&Lk) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap(conj Word Lk)))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
Theorem paid_destroys {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YCE s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->cheap_destroys Ybm g) ->cheap_destroys(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site Yll(fun f=>in_list paid_names f||in_list paid_reach f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 paid_closed))|exact(proj2(proj2 paid_closed))]).
destruct(Ykq Yll(in_list paid_names)(in_list paid_reach)(proj1 paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|[]].
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb4(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybw pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yey s h1 ev rec MG1 Ex)Before After(Yed s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y4B s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yklt input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(YklR cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yklu input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YVB h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yjg pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yey pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QCQ.
Module QSW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QdU Qb3 Qja Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QcO QeX Qxc Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv0 Qv1 QfE QsC Qdm QAG QCQ QzV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->cheap_destroys(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_destroys(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(YklP s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(generic_paid_cheap(item,(0,address))ws kb(Yoa s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma paid_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_cheap f k.
Proof.
intros Op B;unfold opcode_cheap,opcode_place;rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem call_covered:opcode_cheap(strlit "op_call")241.
Proof. apply(paid_covered 241);[now left|vm_compute;reflexivity]. Qed.
Theorem callcode_covered:opcode_cheap(strlit "op_callcode")242.
Proof. apply(paid_covered 242);[now right|vm_compute;reflexivity]. Qed.
End QSW.
Module QdNN.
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
Import QT QU QaN MessageFields QsO QJ Qab QN Qox.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
  Lemma Ykly {F}(s:state 64 F)vs ls rt n:Ya s(strlit "in_size")n ->extra.OPT_MMAP(eval s)Yaoz=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock s))(strlit "data_n")n.
Proof.
intros Arg Args Look.
cbn[Yaoz List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
End QdNN.
Module QdNO.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu Qav Qbf QaU QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QLI QE8 QLA QOI Qao QyU QJ Qab QBa QN QG QHl QIx QMD Qag Qch QcK QxH QEF Qaf Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI QbO.
Import QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT Qav QdD Qaf Qaq QJ QN.
Import QCL Qa2j QaA3 QacZ.
Local Opaque evaluate Yi guestAst.
Import QdN2 Qkp QjS QaU QacZ Qbf.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example Ykgm:forallb(YaG run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Ykgm as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdA _(@Yb2 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb2 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOv)as ->by(rewrite(Qch.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached Yia entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok Yia entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yia entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qch.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdNO.
Module QdNP.
Import byte.
Import QIh Qaj QmG QFC QrB Qsx QpX Qdu QdD QlU Qkf Qau QCK Qcq Qc1 QgE Qjm Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat QcP Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qaa Qao Qbj QaG Qah QQ Qac QyU Qai QJ Qab QBa QY QN Qdm QG Qae Qba QHl QIx QMD Qag Qch QcK QxH Qb3 QEF Qhg QAI Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI Qas QbO.
Import QOc QOu QhM Qjl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdD Qaj Qaq QJ QN.
Import QCL Qa2j QacZ.
Local Opaque evaluate Yi guestAst.
Import QdN2 QjS QacZ Qaj.
Local Opaque evaluate Yi guestAst.
Import QdNO QYh Qbg8 Qbg9 Q2N Q0I QdU.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yia entry ->late_run lower Yia entry ->YE entry child ->YH child ->Yj entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yzn entry child cr msg ->reached Yia entry prologue en ->Yl en=Yl entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yia,entry)))).
{ destruct(evaluate(Yia,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y11 input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YE en child)by(change(YE(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhu en child(cr+n2w 103)%w).
{ apply(Yuq entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->Yhu x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Yuq en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYL input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfR2 input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached Yfw z Yia entry/\reached Yia entry prologue p/\Yl p=Yl entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yek(w2n cr)(globals entry) /\Yhu entry child(cr+n2w 103)%w/\ Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfw z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]Yfw z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yia)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
  assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yq0 op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YHr op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybs op m 120)Open)as Length.
destruct(Yawi op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybs op m 120)Length(Ybs op m 40)(Ybs op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yo;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybs op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YE;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Yuq x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yfw z ->late_run lower Yfw z ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Yfw z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybw op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeg z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycc z p bs tx msg fence first).
{ exact(Yfa z op p _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydh cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YJu cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yeg p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgU p entry);[intros Ow;apply YhI;exact(eq_sym Ep)|exact(YgU z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YE;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdNP.
Module QdNQ.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import Qaf Qaq SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu QhM Qjl QMp.
Import Quc QaN MessageFields Qa6.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QLI QE8 QLA QOI Qbj Qah QbO Qac QyU Qai QJ Qab QBa QY Qdm QG Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa QOc Qpa QmO Qld QaO Qlm Qox Qkz QjZ QuB Qsp QsO QDp QAI QMx QCL.
Import QuB Qsp QsO QDp QAI QMx QWb QdNN QbtM QbtL Qa59 QCL QzV QdN2 QdNO QdNP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Quc.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybm s c x ->YN c(strlit "start_child")a ->exists v,reached Ybm s message_site v/\lreach message_site v c x/\YB0 call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YFT(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yaoa)))s)in Root.
destruct(YmB _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMv y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmB _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YS4 _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWG(snd Yyt))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ Bad Here N1)|].
destruct(Yap2 _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yyt)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmB _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YJ _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YFT=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YFT Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold Quc.child_msg_site,Ybm in L;rewrite Yap0 in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKv(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSf en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(Ygf(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh8X v vs ls rt g0 G0 Args Fn)as G1.
pose proof(Ykly v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh8W en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaox en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfw(Yi0 e) ->pairs_ok Yfw(Yi0 e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YvH _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap5 e K))in Run;injection Run as<-.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybm g Yfw z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok Yfw z) ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
  destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbI _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yi0 e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yi0 e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yi0 e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YKR;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDD g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLH;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm g ->late_run lower Ybm g ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydh cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgU g z _ _ _ _ _ sender Pass Sender)(YgU g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdNQ.
Module QdNR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP Qa1 Qa1T.
Import backend_common.
Import Qep Qu6 QnV QuG.
Local Opaque Yi evaluate.
Import QZ QaG Qao Qc2 Qbn QaH QiN QaeR.
Local Opaque YTP.
Import QaD QaM Qam QaeW QaeS.
  Lemma Yklz cur d fee:YVs((cur+d)/32)=YVs(cur/32)+fee ->cur mod 32=0 ->d mod 32=0 ->3*d<=32*fee.
Proof.
intros Price A B.
pose proof(N.div_mod cur 32 ltac:(discriminate))as C;rewrite A in C.
pose proof(N.div_mod d 32 ltac:(discriminate))as D;rewrite B in D.
set(w:=cur/32)in*;set(v:=d/32)in*.
replace((cur+d)/32)with(w+v)in Price by(rewrite C,D;replace(32*w+0+(32*v+0))with((w+v)*32)by lia;now rewrite N.div_mul by discriminate).
unfold YVs in Price.
pose proof(N.div_le_mono(w*w)((w+v)*(w+v))512 ltac:(discriminate)ltac:(nia)).
lia.
Qed.
Theorem Ykm0 {F}(s t:state 64 F)ev cur fee delta gas:mapped s ->YH ev ->YE s ev ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n fee<=gas ->gas<=200000000 ->3*w2n delta<=32*w2n fee.
Proof.
intros M Fr Ev Len Roof Al Run Paid Budget.
assert(Fin:fee<>YjO)by(intro E;subst fee;change(w2n YjO)with 18446744073709551615 in Paid;lia).
destruct(YdHN _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=YjO)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=YjO))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YE m ev)by(unfold YE;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(YgT 32)=Some saved)in Read;rewrite(Ye1 m ev 32 cur Em(Ycm m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaE store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbS entry v _ _ _ _(YdJ entry _ ev 32 Em)W First)))as Cell.
destruct(Ybl _ _ _ _ First)as(Lv&Gv).
assert(EvV:YE v ev)by(unfold YE;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(YdHN _ _ _ _ _ _ _(YI _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaE store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybl _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=YjO)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=YjO))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply Yuw in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>YjO)by(intro Eq;assert(T:bool_decide(g=YjO)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>YjO)by(intro Eq;assert(T:bool_decide(f=YjO)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px&Fx).
destruct(SecondPrice ev(cur+x)%w Fr EvV Cell Align NZ)as(Py&Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
rewrite Add in Py;rewrite Dsum,Fsum.
apply(Yklz(w2n cur)(w2n x+w2n y)(w2n f+w2n g));[rewrite N.add_assoc,Py,Px;lia|exact Al|].
rewrite<-Dsum;exact Axy.
Qed.
End QdNR.
Module QdNS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbeA Qqu QZ QT Qak5 Qac7 Qao QaG Qh9 QaN QQ QaMl Qfu Qax QaeR QaeC QJ Qab Qaj Qrf QN QeC.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YTP.
Import Qrf QaeC QbEQ Qbe1 Qbe4 QbeI QaO QdNR QaN.
  Theorem Ykm1 {F} cc(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YE s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=30000002 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate((YgdP cc key tail),s)=(Some(panSem.Return rv),t) ->exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(Yjp i j k l) /\w2n(Yhv i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YUu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YgdP cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yhr);(strlit "n1",Yhr);(strlit "s2",Yhr);(strlit "n2",Yhr)],(Y9H,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yhr)=shape_of ?v|- _=>destruct(YFA v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,Yhr)=shape_of ?v|- _=>destruct(YFA v(eq_sym H))as(a1&b1&c1&d1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,Yhr)=shape_of ?v|- _=>destruct(YFA v(eq_sym H))as(i1&j1&k1&l1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yhr)=shape_of ?v|- _=>destruct(YFA v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdFP entry z value C Body)as(f&delta& -> &Limit).
pose proof(Ydcp entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd6P st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YE u ev)by(unfold YE;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygd0 cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap2 Qu Region)as(Fin&Paid).
assert(Afford:w2n f<=30000002)by lia.
pose proof(Ykm0 entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia)ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(YfTI entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia)eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover&_).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
Theorem Ykm2 {F} (s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YE s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=30000002 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Ygcg key tail,s)=(Some(panSem.Return rv),t) ->exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(Yjp i j k l) /\w2n(Yhv i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YUu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Ygcg key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yhr);(strlit "n1",Yhr);(strlit "s2",Yhr);(strlit "n2",Yhr)],(Y9H,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yhr)=shape_of ?v|- _=>destruct(YFA v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,Yhr)=shape_of ?v|- _=>destruct(YFA v(eq_sym H))as(a1&b1&c1&d1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,Yhr)=shape_of ?v|- _=>destruct(YFA v(eq_sym H))as(i1&j1&k1&l1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yhr)=shape_of ?v|- _=>destruct(YFA v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdFP entry z value C Body)as(f&delta& -> &Limit).
pose proof(Ydcp entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd6P st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YE u ev)by(unfold YE;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygcc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap2 Qu Region)as(Fin&Paid).
assert(Afford:w2n f<=30000002)by lia.
pose proof(Ykm0 entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia)ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(YfTI entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia)eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover&_).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
  Fixpoint swap(mark:prog 64->bool)(r p:prog 64):prog 64:=if mark p then r else match p with|Dec k sh e b=>Dec k sh e(swap mark r b) |Seq a b=>Seq a(swap mark r b) |DecCall k sh f a q=>DecCall k sh f a(swap mark r q) |_=>p end.
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Local Ltac decided:=match goal with|- context[bool_decide ?P]=>let H:=fresh in assert(H:bool_decide P=true)by(apply bool_decide_spec;first[reflexivity|assumption|congruence]);rewrite H;clear H end.
Lemma Ykm3 {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists z,evaluate(swap mark stop p,s)=(Some(panSem.Return(ValWord(n2w 0))),z).
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _(z&R)|a b s mid E A _(z&R)|k sh f args q s pc ls rt v mid E En Run Sv Sr _(z&R)].
- destruct target;cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;subst sh;decided;change(set_locals(locals s|+ (k,v))s)with(set_var k v s);rewrite R;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact R.
- cbn[swap];rewrite E;destruct En as(vs&Args&Look&Tick);eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,Run;repeat decided;cbn[andb];first[rewrite R;reflexivity|change(set_locals(locals s|+ (k,v))mid)with(set_var k v(set_locals(locals s)mid));rewrite R;reflexivity|match goal with|- ?G=>fail 1 G end].
Qed.
Lemma Ykm4 {F} mark keys target(u:state 64 F)p s:caller_path mark target u p s ->forall t,prefix_target mark keys p=Some t ->t=target/\YB0 keys s u.
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _ IH|a b s mid E A _ IH|k sh f args q s pc ls rt v mid E En Run Sv Sr _ IH];intros t Q.
- destruct target;cbn[prefix_target]in Q;rewrite E in Q;injection Q as<-;split;try reflexivity;intros key _;reflexivity.
- cbn[prefix_target]in Q;rewrite E in Q;destruct(existsb _ keys)eqn:K;[discriminate Q|].
destruct(IH _ Q)as(-> &Slots);split;[reflexivity|intros key I;rewrite(Slots key I);exact(unshadowed keys k s s v K key I)].
- cbn[prefix_target]in Q;rewrite E in Q;destruct(_&&_)%bool eqn:C;[|discriminate Q];apply andb_true_iff in C as(_&Fr).
destruct(IH _ Q)as(-> &Slots);split;[reflexivity|intros key I;rewrite(Slots key I)].
apply forallb_forall with(x:=key)in Fr;[exact(Ybf _ _ Fr _ _ _ A Logic.I)|exact I].
- cbn[prefix_target]in Q;rewrite E in Q;destruct(existsb _ keys)eqn:K;[discriminate Q|].
destruct(IH _ Q)as(-> &Slots);split;[reflexivity|intros key I;rewrite(Slots key I);eapply unshadowed;eassumption].
Qed.
End QdNS.
Module QdNT.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa47.
Import Qa49 Qa4A Qa4B Qa4C Qa4D Qa4E.
Local Open Scope fmap_scope.
Import Qa4F.
Import string.
Import mlstring.
Open Scope hol_string_scope.
  Definition premium(name:funname) :N:=if bool_decide(name=strlit "op_dispatch")then 82 else 0.
Section Segments.
Context {a:N}.
Fixpoint segment_cost(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ e q=>comparison_cost e+segment_cost q|crepLang.Seq q r=>segment_cost q+segment_cost r|crepLang.If e q r=>comparison_cost e+N.max(segment_cost q) (segment_cost r) +1|crepLang.While e q=>comparison_cost e+2|crepLang.Call k name es=>premium name+comparisons es+match k with|None=>0|Some(_,None)=>1|Some(_,Some(_,h))=>segment_cost h+3 end|_=>match crep_block_ticks p with Some x=>x|None=>0 end end.
Fixpoint loop_rate(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>loop_rate q|crepLang.Seq q r|crepLang.If _ q r=>N.max(loop_rate q) (loop_rate r) |crepLang.While e q=>N.max(comparison_cost e+segment_cost q) (loop_rate q) |crepLang.Call(Some(_,Some(_,h)))_ _=>loop_rate h|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Variable rate:N.
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->segment_cost p<=rate+premium name/\ loop_rate p<=rate.
Definition segment_bound(g: @grader a F)cap:=forall p s r u,crepSem.code s=code0 ->loop_rate p<=rate ->crepSem.clock s<cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->g p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Lemma cost_chain x y b1 b2 k m n:m<=k ->n<=m ->x<=b1+rate*(k-m) ->y<=b2+rate*(m-n) ->x+y<=b1+b2+rate*(k-n).
Proof. intros;replace(k-n)with((k-m)+(m-n))by lia;rewrite N.mul_add_distr_l;lia. Qed.
Lemma call_segment lower cap s k name es r u:table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->loop_rate(crepLang.Call k name es)<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower(crepLang.Call k name es)s<=segment_cost(crepLang.Call k name es)+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[segment_cost].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ destruct k as[[vs[[eid h]|]]|];cbn[YBM];generalize(rate*(crepSem.clock s-crepSem.clock u));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid:lower p sb<=premium name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YBM]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u,crepSem.code s=code0 ->loop_rate p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u C R cap_ok E ok;try solve[cbn[segment_cost grade_layer crep_block_ticks];apply N.le_add_r];try solve[eapply call_segment;eassumption].
all:cbn[segment_cost grade_layer loop_rate]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
- unfold YakU. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(IHp1 _ _ _ C ltac:(lia)cap_ok A okay)as left.
destruct o; [injection E as<- <-;lia|].
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ cs ltac:(lia)ltac:(lia)E ok). eapply cost_chain;eassumption.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [apply N.le_0_l|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid:comparison_cost e+grade_layer lower p entry<=rate*(crepSem.clock s-crepSem.clock st)).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YJg];try solve[injection E as<- <-;lia].
all:pose proof(small(crepLang.While e p)_ _ _ cs R ltac:(lia)E ok)as more;cbn[segment_cost]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
Qed.
Theorem crep_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->loop_rate p<=rate ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->crep_steps p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok;eapply all;try eassumption;lia.
Qed.
End Segments.
End QdNT.
Module QdNU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qbsy Qbsu Qbt6 Qbt8 Qbsr Qbt9 QZ QT Qgi Qet Qao QfE Qwb Q2O QaY QaN QQ Qbd Qac Qbe7 QJ QlC Qa55 QY QN QG Qa3 QfS QKq QRO.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbtA.
  Theorem Ykm5(start a h site:S)op ev rec gas:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev -> (forall x,caller_path Yud(request_site(YPG body))x body h ->YmI a ev rec x/\spendable x ev+2<=spendable a ev) ->caller_path YgO(Y6t body)site body h ->eval site YIn=Some(ValWord gas) ->spendable site ev+w2n gas+2<=spendable a ev.
Proof.
intros body Kind M At Fr Gap Before Path Field.
assert(Cut:prefix_target(fun p=>YgO p||Yud p) []body=Some(request_site(YPG body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YV3 _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(Yh89 _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.
pose proof(YIP a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(Yh8C u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Field)as(rest&More&R&Vr&Debit).
assert(Shape:YNW body=Seq(discard "extend_memory"[Y35])(Ygco op))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y2V _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(Yh86 start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(Yh87 op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybk,Yj;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End QdNU.
Module QdNV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QHo QJp QIp QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j Qzr QfE QcW2 QAC Qud Qex Q1B Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QGb QLm QZ QU QcMY QfJ Qqe QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB Qa5 Qao QaG Qbr QaR QaI Qac Qsx QmG Qtz Qty Qtl QtA Qx0 QiH QhE Qj1 QT Qxf QtF.
Import Qyo Qxx.
Import QdU Qat FrameIterationWork QQ QbF Qji QJ Qab QxE QtP Qgw QfL QqM QN QG.
Import Qaf Qaq QBc QcOM QBa Q4Z Qra Qav SiteTracker QcK QdMh QdMk QdMt Qmm Qjl.
Import QbL QdMe QdN1 QdNL QdNM QWT QlU QGQ QGP QDV QjZ QeN Qv1 QAG QQW QCL Qaa Qbv QgP QlN Qak QacZ Qbf Qaj Qy6 Qcp QsP Qfd Qbsx QBu Qbp Qet Qcq Qfu Qqu Qrf QCE QHj Qbsr Qkz Qbsu Qcz Qbsy QbeJ Qbe4 Qa53 QaN Qa3 QfS Qku Qw0 QCQ QdNS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Ykm6 {F}(s:state 64 F)args vs p ls rt:List.nth_error args 9=Some(Var Local(strlit "isz")) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->exists size,Ya s(strlit "isz")size/\FLOOKUP ls(strlit "in_size")=Some(ValWord size).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdDd in Types.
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
destruct v9 as[[size]| |];try discriminate ty9.
destruct(Qex.mmap_nth _ _ _ _ _ Eval First)as(rv& [= <-] &Arg).
exists size;split;[exact Arg|reflexivity].
Qed.
Local Abbreviation generic_only:=(Yl9[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Lemma Ykm7 k sh src b(e:S)q x i j m n:FLOOKUP(locals e)src=Some(Yjp i j m n) ->code e=Yi ->lreach(DecCall k sh(strlit "sat_word")[Var Local src]b)e q x ->generic_only q=true ->exists u,lreach b u q x/\FLOOKUP(locals u)k=Some(ValWord(Yhv i j m n)) /\Yx u=Yx e/\code u=Yi/\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Val Ce L Q;destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&_&Next)].
- vm_compute in Q;discriminate Q.
- destruct(Yz9 _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz&Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
assert(Out:val=ValWord(Yhv i j m n)).
{ pose proof En as(vs&Args&Look&_);rewrite Ce in Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Val in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yhr)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
refine(YdH4 _ z i j m n val _ Run);reflexivity. }
eexists;split;[exact Next|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[now rewrite Out|contradiction]|]].
split;[unfold Yx;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Definition call_op op:=op=241 \/op=242 \/op=244 \/op=250.
Definition is_mark(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "is")|_=>false end.
Definition Ykm8 op:=((op=?241)||(op=?242))%bool.
Definition Ykm9 op:=if Ykm8 op then Yb4 else is_mark.
Definition quote_at op:=if Ykm8 op then paid_quote op else Ygcg(Yhs op)(after_access(Yh(Yax op))).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Definition size_tail op:=swap(Ykm9 op)stop(after_access(Yh(Yax op))).
Definition YkmA f:=arithmetic_reader 5 f||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Definition YkmB:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "op_mcopy";strlit "op_call";strlit "op_callcode";strlit "op_delegatecall";strlit "op_staticcall"].
Definition YkmC f:=negb(in_list YkmB f).
Definition YkmD op:bool:=Yjs Ynx(effect_function Yh7o 5)(before_mark Ygch(Yh(Yax op))) &&reached_prefix_check Ygch YkmC(arithmetic_read_only(arithmetic_reader 5))YkmA(Yh(Yax op)).
Example quote_paths op:call_op op ->let body:=Yh(Yax op)in prefix_target(fun p=>Ykm9 op p||Ygch p)[]body=Some(quote_at op) /\Ykm9 op(quote_at op)=false/\ (match prefix_target(Ykm9 op)[strlit "in_size"](quote_at op)with Some _=>true|None=>false end)=true/\YkmD op=true.
Proof. intros[->|[->|[->| ->]]];vm_compute;repeat split;reflexivity. Qed.
Definition YkmE(p:prog 64):list(exp 64):=match p with panLang.Call _ _ a=>a|DecCall _ _ _ a _=>a|_=>[]end.
Definition YkmF(p:prog 64):Prop:=p=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(YkmE p) \/ (p=DecCall(strlit "started")(dc_sh p)(strlit "generic_call")(YkmE p)(dc_q p) /\hasc(strlit "generic_call")(dc_q p)=false).
Definition size_shape(pay:prog 64):Prop:=pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\ dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")[Var Local(strlit "in_size")](dc_q(dc_q pay)) /\ dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\ dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\ YkmF(dc_q(dc_q(dc_q(dc_q pay)))) /\ List.nth_error(YkmE(dc_q(dc_q(dc_q(dc_q pay)))))0=Some YIn/\List.nth_error(YkmE(dc_q(dc_q(dc_q(dc_q pay)))))9=Some(Var Local(strlit "isz")).
Lemma YkmG p(e:S)c x args:YkmF p ->lreach p e c x ->YN c(strlit "generic_call")args ->x=e/\args=YkmE p.
Proof.
intros[E|(E&N)]L Here.
- rewrite E in L;pose proof(fun H=>lone_call _ _ _ _ _ _ H L)as Lone;destruct(Lone Logic.I)as(-> & ->).
cbn[YN]in Here;split;[reflexivity|destruct Here as(_&Eq);first[exact Eq|exact(eq_sym Eq)]].
- rewrite E in L;destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
+cbn[YN]in Here;split;[reflexivity|destruct Here as(_&Eq);first[exact Eq|exact(eq_sym Eq)]].
+exfalso;exact(Ygf _ _ _ _ _ _ Tail Here N).
Qed.
Lemma YkmH pay(v:S)c x args b ls rt i j m n:size_shape pay ->code v=Yi ->FLOOKUP(locals v)(strlit "in_size")=Some(Yjp i j m n) ->lreach pay v c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->exists gas,eval v YIn=Some(ValWord gas) /\eval x YIn=Some(ValWord gas) /\ Ya(set_locals ls(dec_clock x))(strlit "gas")gas/\Ya(set_locals ls(dec_clock x))(strlit "in_size")(Yhv i j m n).
Proof.
intros(E1&E2&E3&E4&E5&A0&A9)C Size L Here Entry.
pose proof(YvH[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1&L1&M1&C1&Slots1).
assert(Size1:FLOOKUP(locals e1)(strlit "in_size")=Some(Yjp i j m n))by(rewrite Slots1 by discriminate;exact Size).
rewrite E2 in L1;destruct(Ykm7 _ _ _ _ _ _ _ _ _ _ _ Size1 C1 L1 Q)as(e2&L2&Isz&M2&C2&Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3&L3&M3&C3&Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4&L4&M4&C4&Slots4).
destruct(YkmG _ _ _ _ _ E5 L4 Here)as(-> & ->).
pose proof Entry as(vs&Eval&Look&_);rewrite C4 in Look.
destruct(Yh7R _ _ _ _ _ _ A0 Eval Look)as(gas&Fwd&Gas).
destruct(Ykm6 _ _ _ _ _ _ A9 Eval Look)as(size&Isz4&Len).
unfold Ya in Isz4;rewrite Slots4,Slots3,Isz in Isz4 by discriminate;injection Isz4 as<-.
exists gas;split;[|split;[exact Fwd|split;[exact Gas|exact Len]]].
unfold YIn in Fwd|- *;cbn[eval]in Fwd|- *;rewrite Slots4,Slots3,Slots2,Slots1 in Fwd by discriminate;exact Fwd.
Qed.
Definition YkmI op:=match prefix_target is_mark[](Yh(Yax op))with Some p=>p|None=>panLang.Skip end.
Example size_cut_check:size_shape YvG/\size_shape cc_pay/\size_shape(YkmI 244) /\size_shape(YkmI 250).
Proof. vm_compute;repeat split;first[left;reflexivity|right;split;reflexivity|reflexivity]. Qed.
Example quiet_cut_check op:op=244 \/op=250 ->prefix_target is_mark[](Yh(Yax op))=Some(YkmI op) /\ free(before_mark is_mark(Yh(Yax op)))=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Lemma YkmJ op(h:S)c x args:call_op op ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->exists pay v tgt,caller_path(Ykm9 op)tgt v(Yh(Yax op))h/\lreach pay v c x/\size_shape pay.
Proof.
intros Op L Here.
pose proof(YvH[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Kind:(op=241 \/op=242) \/(op=244 \/op=250))by(unfold call_op in Op;tauto).
destruct Kind as[Paid|Quiet].
- destruct paid_cut as(T1&T2&F1&F2&S1&S2&A1&A2&R1&R2).
assert(Sh:exists tgt pay,prefix_target Yb4[](Yh(Yax op))=Some tgt/\free(before_mark Yb4(Yh(Yax op)))=true/\ tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true/\free(rest tgt)=true/\size_shape pay).
{ destruct Paid as[->| ->];[exists YTB,YvG|exists YTC,cc_pay];repeat(split;[assumption|]);apply size_cut_check. }
destruct Sh as(tgt&pay&T&F&E&A&R&Pay).
destruct(cut_state generic_only Yb4(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)as(v&pre&Lv&Path&Rv&Run&Same).
exists pay,v,tgt;split;[replace(Ykm9 op)with Yb4 by(destruct Paid as[->| ->];reflexivity);exact Path|split;[|exact Pay]].
rewrite E in Lv;destruct(Yew _ _ _ _ _ Lv)as[(-> &_)|[In|(z&_&In)]].
+contradiction Here.
+destruct(YFn _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
+exfalso;exact(free_out _ _ _ _ R In Q).
- destruct(quiet_cut_check op Quiet)as(T&F).
destruct(cut_state generic_only is_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)_ _ h c x T F Q L)as(v&pre&Lv&Path&_).
exists(YkmI op),v,(YkmI op);split;[replace(Ykm9 op)with is_mark by(destruct Quiet as[->| ->];reflexivity);exact Path|split;[exact Lv|]].
destruct Quiet as[->| ->];apply size_cut_check.
Qed.
Example quote_closed:forallb(YaG Ygch YkmC)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkmK op(h x:S)q ev rec:call_op op ->mapped h ->YH ev ->Ya6 h ev rec ->reached(Yh(Yax op))h q x ->Ygch q=true ->spendable x ev=spendable h ev.
Proof.
intros Op M Fr St At Mark.
destruct(quote_paths op Op)as(_&_&_&Chk);apply andb_true_iff in Chk as(_&Prefix).
refine(proj2(reached_prefix_sound Ygch YkmC(arithmetic_read_only(arithmetic_reader 5))YkmA(Yh(Yax op))h(fun s=>Ya6 s ev rec/\spendable s ev=spendable h ev)_ _ _ quote_closed _ Prefix h q x(proj1 M)(reached_root _ _)(conj St eq_refl)At Mark)).
- intros s t Same(S1&S2);split;[exact(YiC s t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybk,Yj;now rewrite(f_equal fst Same:memory t=memory s).
- intros p Pure u r t Now(S1&S2)Run _.
pose proof(YdA _(@Yb2 _ 5)p Pure u t r(YJ _ _(proj1 M)_ _ Now)Run)as Same.
split;[exact(YiC u t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybk,Yj;now rewrite(f_equal fst Same:memory t=memory u).
- intros p f args Ok Called.
unfold YkmA in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|Pop]|Mask].
+intros u b ls rt r t Now(S1&S2)Enter Run Flow.
destruct(Yz9 _ _ _ _ _ _ _ _ Pure(YJ _ _(proj1 M)_ _ Now)Enter Run)as(Mz&Gz).
assert(Same:Yx t=Yx u)by(unfold Yx;now rewrite Mz,Gz).
split;[exact(YiC u t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybk,Yj;now rewrite Mz.
+refine(YfJV _ h ev rec _ M Fr p f args _ Called).
apply bool_decide_spec in Pop;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Mask;subst f;intros u b ls rt r t Now(S1&S2)Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Now)as Mu.
pose proof Enter as(vs&_&Found&_);assert(Lg:=Found);rewrite(proj1 Mu)in Lg.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs b ls rt Lg(set_locals ls(dec_clock u))t ex(proj1 Mu)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Found)as ->.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
pose proof S1 as(Ev&Cur&Em&Pl).
destruct(Yxb(set_locals ls(dec_clock u))t ev v(proj1 Mu)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(Gl&Mem).
change(globals t=globals u)in Gl.
assert(Low:forall i,i+8<=240 ->Yj t ev i=Yj u ev i).
{ intros i I;unfold Yj;apply Mem;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite<-S2;unfold spendable,Ybk;rewrite !Low by lia;reflexivity].
split;[unfold YE;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Em|]]].
destruct Pl as(base&sp&cap&fp&top&B8&B16&B232&Rest);exists base,sp,cap,fp,top;rewrite !Low,Gl by lia;exact(conj B8(conj B16(conj B232 Rest))).
Qed.
  Theorem YkmL op(o h v:S)tgt ev rec:call_op op ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YmI o ev rec h ->spendable h ev<=30000002 ->caller_path(Ykm9 op)tgt v(Yh(Yax op))h ->exists i j m n,FLOOKUP(locals v)(strlit "in_size")=Some(Yjp i j m n) /\w2n(Yhv i j m n)<=2^32.
Proof.
intros Op M Fr Gap View Gas Path.
destruct(quote_paths op Op)as(Cut&Off&Keep&Chk).
apply andb_true_iff in Chk as(ChkV&_).
destruct(YV3 _ _ _ _ _ _ _ Path Cut Off)as(x&Early&After).
destruct(YfM _ _ _ _ _ Early)as(pre&Run&Same).
pose proof(Yh7r _ _ _ o ev rec _ ChkV M Fr Gap View Run Logic.I)as Vp.
assert(Mark:Ygch(quote_at op)=true)by(destruct Op as[->|[->|[->| ->]]];reflexivity).
pose proof(YkmK op h x _ ev rec Op M Fr(proj1(proj1(proj1(proj1 View))))(cut_path_reaches _ _ _ _ _ Early)Mark)as Dx0.
pose proof(YIP o pre x ev rec(eq_sym Same)Vp)as Vx.
assert(Dx:spendable x ev<=30000002)by lia.
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Early))as Mx.
destruct Vx as(((Stack&_) &Buf&Ar) & (cur&Len&Al)).
pose proof(proj1(proj1 Stack))as Ev.
pose proof(Ybs x ev 64)as Gx.
assert(Bound:w2n(Y8(memory x)ev 64)<=30000002)by(unfold spendable,Ybk in Dx;rewrite Gx in Dx;cbn[theWord]in Dx;lia).
assert(Roof:w2n cur<=scratchEnd).
{ destruct Buf as(fp&Fp&Base&Cap&Below);destruct Ar as(hp&fp1&sp& (_&Fp1&_) & (_&_&_&Fs&Top&_)).
rewrite Fp in Fp1;injection Fp1 as<-.
rewrite Ybs in Len;injection Len as Len;rewrite Len in Cap;lia. }
destruct(Ykm3 _ _ _ _ _ After)as(z&Ret).
assert(Size:exists i j m n,FLOOKUP(locals x)(strlit "in_size")=Some(Yjp i j m n) /\w2n(Yhv i j m n)<=2^32).
{ destruct Op as[->|[->|[->| ->]]].
- exact(Ykm1 false x z ev _ cur(Yhs 241)(size_tail 241)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(Ykm1 true x z ev _ cur(Yhs 242)(size_tail 242)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(Ykm2 x z ev _ cur(Yhs 244)(size_tail 244)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(Ykm2 x z ev _ cur(Yhs 250)(size_tail 250)_ Mx Fr Ev Gx Bound Len Roof Al Ret). }
destruct Size as(i&j&m&n&Size&Fit).
destruct(prefix_target(Ykm9 op)[strlit "in_size"](quote_at op))as[t|]eqn:K;[|discriminate Keep].
destruct(Ykm4 _ _ _ _ _ _ After t K)as(_&Slots).
exists i,j,m,n;split;[rewrite(Slots(strlit "in_size")(or_introl eq_refl));exact Size|exact Fit].
Qed.
End QdNV.
Module QdNW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qwd QHo QJp QIp QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j Qzr QfE QcW2 QAC Qud Q1B Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QGb QLm QZ QU QcMY QfJ Qqe QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QbZ Qa5 Qao Qbr QaR QaI Qac Qsx QmG Qtz Qty Qtl QtA QiH QhE Qj1 QT Qxf QtF.
Import Qyo Qxx.
Import QdU Qat FrameIterationWork QQ QbF Qji QJ Qab QxE QtP Qgw QfL QqM QN QG.
Import Qaf Qaq QBc QcOM QBa Q4Z SiteTracker QcK QdMh QdMk QdMt Qmm Qjl.
Import QdMe QdN1 QdNL QdNM QWT QlU QGQ QGP QjZ QeN Qv1 QAG QQW QCL QacZ Qaj Qbsx Qet Qrf QCE Qkz Qbsy QaN QbI Qas Qa3 QfS Qku Qw0 QCQ QdNS.
Open Scope N_scope.
Import ListNotations.
Import Qbsy Qwd QqP QcVi QlC QKq QcYq QcYo QcYs QcYx QbtA QU2 QdNU QdNV.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas/\Ya g(strlit "in_size")size/\w2n size<=2^32/\w2n gas<=200000000.
Lemma start_view(s h:S)ev rec:Yl h=Yl s ->YaB s ev rec ->Yad s ev ->Y7 s ->YdH s ev ->YmI s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YIP s s h ev rec(f_equal(@Yx _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yl h=Yl s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybk,Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->YdH s ev ->spendable s ev<=30000002 ->Yics h(Yax op)ev rec -> (forall o node a0,YN node(strlit "get_account")a0 ->Y82(YeD op)h o ev rec node(strlit "get_account")a0) ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YkmJ op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YkmL op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(YkmH pay v c x args b ls rt i j m n Shape(YJ _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&Fv&_&Gas&Len).
assert(Path':caller_path Yb4 tgt v(Yh(Yax op))h).
{ replace Yb4 with(Ykm9 op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(Yid1 s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_&a0&b0&c0&d0&gas' &_&Fv' &Paid).
rewrite Fv in Fv';injection Fv' as<-.
exists(Yhv i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->mapped s ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->YdH s ev ->spendable s ev<=30000002 ->Yicj h(Yax op)ev rec ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YkmJ op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YkmL op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(YkmH pay v c x args b ls rt i j m n Shape(YJ _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&_&Fx&Gas&Len).
assert(Start:caller_path YgO(Y6t(Yh(Yax op)))x(Yh(Yax op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d& ->).
destruct(YklJ d)as(Cut&N1&Free&_).
destruct(cut_state(Yl9[strlit "generic_call"])YgO ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yax(quiet_op d)))_ h c x Cut Free(YvH[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w&pre&In&Cp&_).
destruct(Yf9 _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
- destruct d;exact Cp.
- exfalso;exact(Ygf _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path Yud(request_site(YPG(Yh(Yax op))))y(Yh(Yax op))h ->YmI s ev rec y/\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(Yicn s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V&P);split;[exact V|lia]. }
pose proof(Ykm5 start s h x op ev rec gas Op M At Fr Gap Before Start Fx)as Paid.
exists(Yhv i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QdNW.
Module QdNX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QHo Qb1 QJp QIp QnA Qba QhX QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j Qzr Qbj QfE QcW2 QAC Qud Qld Q1B QuH Qku QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf Qbp QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QgW QzQ QGb QLm QU QcMY QfJ Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD QbZ Qa5 Qao QaG QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR.
Import Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QBc Qqf QcOM QBa Q4Z Qay SiteTracker QcK QdMh QdMk QdMt Qmm QhM Qjl.
Import QbL QdMe QdN1 QdNL QdNM Qdm QWT QlU QGQ Qkz QjZ QeN Qt9 Qv1 QAG QQW.
Open Scope N_scope.
Import ListNotations.
Import QZm QcZ0 QcYs Qet QfS QCQ QdN2 QdNW.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygv).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YCE s tx ->YdH s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Ybm g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yid4 input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiUi o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb4(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybw pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yey s h1 ev rec MG1 Ex)Before After(Yed s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y4B s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yklt input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(YklR cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yklu input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YVB h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yjg pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yey pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdNX.
Module QdNY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QdU Qb3 Qja Qd5 Qnn Qao QbR QbI QbF Qh3 Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL QlX Qk0.
Import Qxf QtF.
Import QfR Qeq Qdm QdN Qjl Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 QnS QkI QgA QfJ QmF Qa3 Qnf Qbr QaR Qkn Qja Qh0.
Import QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QeX Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 Qcq QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QvL QaQ QN QG QlX.
Import QlU Qau QwJ QrY QdN Qkf Qv1 QfE QsC Qdm QAG QCQ QzV.
Open Scope N_scope.
Import Qet QfS QSW QdN2 QdNQ QdNX.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdH s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YjQ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaI s ev rec tail).
{ unfold YaI;rewrite Eg;exact(conj Ev(conj Cur(YhJ x s ev rec _ Em Spill))). }
assert(Reads:Yb1 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgH s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhw x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,YZ s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcK s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya3 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YEb s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
pose proof(Ywh start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybs s ev 168)as C1;pose proof(Ybs s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yy9 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(YklP s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(Yoa s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdNY.
Module QdNZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qav Qam QcX Qbo QdX QjS QdD Qaq QJ QbG QN.
Import extra.
Import Q9Q Qact QFc Qjz.
  Open Scope N_scope.
Local Definition emit_site(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](QdX.callees Yk5).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.
Local Example no_emit_away_from_transfer_branch:forallb(YaG emit_site dispatch_name)(functions guestAst)=true/\ excludes_site emit_site dispatch_name Yk5=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq Yvw Yk5)).
Proof. reflexivity. Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Yvw with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:Yvw=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma zero_transfer_guard {F}(en:state 64 F)msg:memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->eval(YD1 en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YD1 en msg).
pose proof(Ybh s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YMI s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0)) |_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.
Theorem YkmM {F}(en caller:state 64 F)site args ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->reached prologue en site caller ->YN site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:emit_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaS emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya4 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YYD en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ybb _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YD1 en msg)in*.
destruct(Ya4 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya4 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;rewrite Off in Tested;injection Tested as<- end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaS emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaS emit_site dispatch_name Closed Yk5 at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
Lemma zero_test_entry {F}(s:state 64 F)body ls rt:code s=Yi ->QJ.entry_call(set_var(strlit "v")YKk s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->body=Yh guestFn_u256_is_zero/\FLOOKUP ls(strlit "a")=Some YKk.
Proof.
intros C(vs&Args&Lookup&_).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YKk s))[Var Local(strlit "v")]=Some[YKk]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _;split;reflexivity|discriminate Lookup].
Qed.
Lemma YkmN {F}(s caller:state 64 F)site:code s=Yi ->eval s Yd84=Some YKk ->reached guarded_transfer s site caller ->emit_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_emit_away_from_transfer_branch as(Closed&_).
destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])Yd84(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s Yd84=Some _|-_=>rewrite V in Eq;injection Eq as<- end.
destruct(Ya4 _ _ _ _ Rest)as[(<- & <-)|(p&u&Edge&Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer Yvw prologue guestFn_frame_prologue Yh body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &_)end.
pose proof(YaS emit_site dispatch_name Closed(Yh guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YKk s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &Arg)end.
match goal with E:evaluate(Yh guestFn_u256_is_zero,?st)=_|-_=>rewrite(Yd85 st Arg)in E;injection E as<- <- end.
destruct(Ya4 _ _ _ _ Within)as[(<- & <-)|(p' &u' &Branch&Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(strlit "z"=strlit "z"))in E;[injection E as<-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;pose proof(YaS emit_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.
Theorem YkmO {F}(en caller:state 64 F)site args ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->YiO en msg ->reached prologue en site caller ->YN site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag&Field& [->|Value]).
{ exact(YkmM en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:emit_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaS emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya4 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YYD en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ybb _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YD1 en msg)in*.
destruct(Ya4 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya4 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s Yd84=Some YKk).
{ unfold Yd84;cbn[eval];rewrite(Ybh s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+exact(YkmN s caller site Code V After Move).
+pose proof(YaS emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaS emit_site dispatch_name Closed Yk5 at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QdNZ.
