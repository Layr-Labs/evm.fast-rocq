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
Module QdLs.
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
Import QT Qap QQ QN QbZ Qaz QaR QJ Qc6 QcM.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem YkkU {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:Yby C root start body terminal -> (forall s n v r t k,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->reached root start body(dec_clock s) ->mapped s ->has_heap s ->evaluate(body,dec_clock s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YE body(dec_clock s)=Some k ->k+C*room t<=price+C*room s) -> (forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yd8 C s(While g body) (terminal+YE(While g body)+(YE(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaC YE body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaS,J in W.
destruct res as[res|];[destruct res|];cbn[Yku]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back s n v _ u j I G Nz(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H B ltac:(auto)J)as Stay;destruct next as(m&smaller&next);destruct(YaC YE(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End QdLs.
Module QdLt.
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
Import Qab QaM QaX QaP Qad Qw8 Qau QaCn.
Import QN QT QJ Qe4 Qfy QvS Qy4 QwR QXI QdJ5 Qgf.
Import QbY QdJ4 QdJ6 Qi2 Qbf FrameIterationWork.
Import QU QcG QQ Qng QaE ProtectedGlobal Qap Qaz QbZ.
Import Q5v QcM Qc6 Qas QdLr QdLn QdLm QIb QdLs QjN QzJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YkkV {F}(s:state 64 F):=forall x,witer journal_guard journal_body s x ->exists bs pl rows n bo arr tx log buf address msg fence first prior,Ysg x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior.
Theorem live_loop {F} (s:state 64 F):YkkV s ->mapped s ->has_heap s ->Yd8 12 s YEF(restore_pass+4+YkkK 60723*YB2 s).
Proof.
intros P M Hp.
refine(YkkU 12 YEF s journal_guard journal_body(fun st n=>n=YB2 st/\ witer journal_guard journal_body s st)60755 restore_pass _ _ _(YB2 s)s(reached_root _ _)M Hp(conj eq_refl(wi0 _ _ _))).
- apply Yr3;[vm_compute;reflexivity|].
intros x r t k _;exact(@Yeg F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x m v r t k(_&Wi)G Nz R Map Heap E[->| ->]W.
+destruct(P x Wi)as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&prior&Lv).
exact(YkkT x t bs pl rows n bo arr tx log buf address msg fence first prior v k Map Lv G Nz E W).
+exfalso;exact(YiD journal_body eq_refl(dec_clock x)t _ E).
- intros st n v res u _ Map(-> &Wi)Guard Nz Pos Run Nt.
assert(Positive:0<YB2 st).
{ destruct(Yaps st v Guard Nz)as(snap&len&S&L&Less);unfold YB2,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiD journal_body eq_refl(dec_clock st)u _ Run).
+exists(YB2 u);split;[exact(Yapt(dec_clock st)u v Map Guard Nz Run)|split;[reflexivity|eapply wi1;[exact Wi|exact Guard|exact Nz|lia|exact Run|auto]]].
Qed.
Theorem live_work {F}(s:state 64 F):YkkV s ->mapped s ->has_heap s ->YB2 s<=524288 ->Qb4.Ybr s(Yh guestFn_state_restore)YIj.
Proof.
intros P M Hp Bound r t k E Good W.
pose proof(live_loop s P M Hp)as B.
assert(H:room s<=2952790017)by(destruct Hp as(low&h&A&_&Z);rewrite(YvV s h A Z);change(w2n Yy)with 2952790016;lia).
pose proof(N.mul_le_mono_l _ _(YkkK 60723)Bound)as L;unfold YIj,YkkL.
change(evaluate(Seq YEF(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YE(Seq YEF(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaS in W;cbn[work_layer]in W;destruct(evaluate(YEF,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-YaS in W;destruct(YaC YE YEF s)as(j&J);rewrite J in W;injection W as<-.
pose proof(proj1(B _ _ _ Loop Good J));change(1+j<=restore_pass+7+YkkK 60723*524288+12*2952790017);lia.
- rewrite<-YaS in W;destruct(YaC YE YEF s)as(j&J);rewrite J in W;injection W as<-.
pose proof(proj1(B _ _ _ Loop ltac:(discriminate)J));change(1+(j+2)<=restore_pass+7+YkkK 60723*524288+12*2952790017);lia.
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
Import QaC QfJ Qas QT Qdv QAI Qb4g QaE Qng QQ QN QaT Qco Qui Qab QjN.
Open Scope N_scope.
Theorem payment_undo_work {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in mapped en ->Yaw en ->YbX bs tx log bo arr floor ->YsU en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->Qb4.Ybr en(Yh guestFn_state_restore)YIj.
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
exact(YerV en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi).
- destruct Rt as(hp&old&fresh&warm&Ptr&_&Lim&_).
exists 0,hp;exact(conj Ptr(conj(N.le_0_l _)Lim)).
Qed.
End QdLt.
Module QdLu.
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
Import QfJ Qbgf QbXI Qbgh Qui Qas QT Qdv Qcu QAI Qao QQ QJ Qab Q63 QcWl Q5P QcQj QcQn QjN QN Qa3 Qco.
Import Parameters.
Import SourceSemantics.
Import QdLt QIb Qd0n Qb4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma live_entry_credit {F}(x y:state 64 F):mapped x ->YjY8 x ->Yj y=Yj x ->Ybr y(Yh guestFn_state_restore)YIj.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Geo&Live)Eq.
refine(payment_undo_work y bs pl rows n bo arr tx log buf address msg fence first floor _(Ycc x y Eq Links)Geo(YeY8 x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Eq Live)).
change(mapped(Yj y));now rewrite Eq.
Qed.
Lemma parked_entry_credit(x y:T)frames bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->Yaw x ->YbX bs tx log bo arr floor ->YTd x frames bs pl rows n bo arr tx log buf msg fence first ->Yj y=Yj x ->Ybr y(Yh guestFn_state_restore)YIj.
Proof.
intros M Links Geo((address&Live) &_)Eq;refine(live_entry_credit x y M _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QdLu.
Module QdLv.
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
Import QPP SiteTracker QFg QeL QEN Qey QsL QzF Qao Qaq QN QT QJ.
Import QTK Qh8 Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qeg.
Definition YkkW {F}(e u:state 64 F):=Yj u=Yj e \/exists en z exn,Yj en=Yj e/\ evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")exn),z) /\Yj u=Yj z.
Lemma YkkX {F}(e u:state 64 F)q args:code e=Yi ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "state_restore")args ->YkkW e u.
Proof.
intros C R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
clear P R.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(w&Test&Pa&Ra)];[notsite Here|].
destruct(negb _)in Pa,Ra.
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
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
- exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx' Here)as I;vm_compute in I;exact I.
Qed.
End QdLv.
Module QdLw.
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
Import Qbgf QbXI Qbgh Qui Qas QT Qdv Qcu Qao QaG QQ QJ Qab Q63 QcWl Q5P QcQj QcQn QeC QjN QN Qa3 Qco.
Import Parameters.
Import SourceSemantics.
Import QIb Qb4.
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
Import QbXH Qxw QzT Qui Qas QT Qao QaG QQ Qab QjN QN.
Import Qaq QdLu QdLv SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma caught_any {F}(s en z h:state 64 F)child err:mapped s ->YF s child ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->Yj h=Yj z ->YOT s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Pre;exact M).
assert(Ae:YF en child)by(change(YF(Yj en)child);rewrite Pre;exact A).
destruct(YgkC en child z err Me Ae Run)as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals _ _)End)(eq_trans G(f_equal(@globals _ _)Pre))) (conj(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D(f_equal(@memaddrs _ _)Pre))) (conj(eq_trans(f_equal(@be _ _)End)(eq_trans B(f_equal(@be _ _)Pre)))_))).
intros a H;rewrite(f_equal(@memory _ _)End:memory h=memory z),<-(f_equal(@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.
Lemma caught_any_credit(s en z h y:T)child frames err bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YF s child ->Yaw s ->YbX bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->Yj h=Yj z ->YTd s frames bs pl rows n bo arr tx log buf msg fence first ->Yj y=Yj h ->Ybr y(Yh guestFn_state_restore)YIj.
Proof.
intros M Fr Act Links Bounds Reserve Pre Run Caught Park Eq.
destruct Reserve as(owns&Rt&Seg);destruct Park as((address&Live) &Sep).
pose proof(caught_any s en z h child err M Act Pre Run Caught)as Fee.
destruct(YiJh s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
destruct(YiJo s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fr Fee Bounds Live)as(L&MoveSep).
refine(live_entry_credit h y Mh _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj(Lh Links)(conj Bounds L)).
Qed.
Theorem finish_undo_site(s u y:T)q args child frames bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YF s child ->Yaw s ->YbX bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->YTd s frames bs pl rows n bo arr tx log buf msg fence first ->lreach(Yh guestFn_finish_child)s q u ->YN q(strlit "state_restore")args ->Yj y=Yj u ->Ybr y(Yh guestFn_state_restore)YIj.
Proof.
intros M Fr Act Links Geo Seg Park Path Here Eq.
destruct(YkkX s u q args(proj1 M)Path Here)as[Direct|(en&z&exn&Pre&Run&Caught)].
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
Import QT Qav QiP QkC QQ QJ QN.
Open Scope N_scope.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qas Qdv QQ QJ QN QcWu QcB QT Qco.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import panProps.
Import QcfX QcWr.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Lia.
Import Qd0m.
Import Qckn Qckp Qckq Qcko QcC Qav Qao Qdv Qaq QJ Qab QQ.
Local Abbreviation RS:=(state 64 HostMemory.HostMemory).
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(Yrn restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaF(Yip restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb9 QTJ QBb Qckp.
Local Example restore_lexical_scope:List.forallb(YaF YiuP(YdB Yieu))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_restores(s:T)child frames bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YF s child ->Yaw s ->YbX bs tx log bo arr floor ->Ycx s bs tx msg fence first frames ->YTd s frames bs pl rows n bo arr tx log buf msg fence first ->YbY(Yh guestFn_finish_child)s(Yh guestFn_state_restore)YIj.
Proof.
intros M Fr Act Links Geo Seg Park x r t k Path Mx.
destruct(Ygi _ _ _ unique_restore_decl restore_parents(Yh guestFn_finish_child)s x _(proj1 M)ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&Fn&Here&Call& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:YiuP p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct finish_lexical_scope as(_&C&B).
pose proof(YNS _ _ _ _ _ _ restore_lexical_scope C B(proj1 M)At Mark)as Lex.
exact(finish_undo_site s u(set_locals ls(dec_clock u))p args child frames bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Links Geo Seg Park Lex Here eq_refl r t k).
Qed.
End QdLw.
Module QdLx.
Import QfJ Qao.
Import QcZC QcWi QcSO QfY Qf1 Qlr Qa4 QaR Qha QfK SiteTracker QaP Qas.
Import Qbq QhP QXd Qui Qbgh QdE.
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
Import Qdv Qcu QaG Qcm QQ QaH Qac Qb5 QJ Qab QcWr Q7m Qig QcB QN Qay Qco.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZM QbN Qa3 QcSO QT QJ QdLw QIb.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Theorem history_undo_budget start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YrE u v/\Yaw v)) ->forall x a ep en z result child rec parent prev rest,Qbq.driver_prefix head x ->Yan Yar x=true ->lower+1<=clock x ->live_history L head x ->L x ->Yj a=Yj x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x ->Yiu bs pl rows n bo arr tx log buf msg fence first x ->YifM x ->YaH x child rec((parent,prev)::rest) ->evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->reached driver head Qcu.finish_body en ->evaluate(Qcu.finish_body,en)=(result,z) ->lower<=clock z ->YbY(Yh guestFn_finish_child)en(Yh guestFn_state_restore)YIj.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Ycl head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yj a));now rewrite Same).
destruct(YiNZ a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Geo(Ycc x a Same(proj2(proj1 Lx))) (Ygs _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same(Storage child rec _ Current))Epi)as(EpLinks&Protected&_).
pose proof(Ycc ep en Entry EpLinks)as Links.
pose proof(Ypz x a en(Ynr x a Same) (Ypz a ep en Protected(Ynr ep en Entry)))as High.
destruct(Y0F start x ep en Bank Test Entry High)as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
pose proof Current as(A&B&Spill);pose proof Chain as(C&D&Spill0).
rewrite C in A;injection A as<-;rewrite D in B;injection B as<-.
pose proof(Ymx x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(YiY9 start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).
destruct Ready as(_&ev&r&p&pr&k&m& (Ev&R&_) & (P0&P8&_) &_&_&_&_&_&_&_&Seg&_).
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
rewrite(proj1 Link)in P0;injection P0 as<-;rewrite(proj1(proj2 Link))in P8;injection P8 as<-.
exact(finish_restores en kid((parent,prev)::nil)bs pl rows n bo arr tx log buf msg fence first floor Me Fc Act Links Geo Seg Park).
Qed.
End Driver.
End QdLx.
Module QdLy.
Import QT QJ QIb QdLx Qao.
Import QcZC Q63 QcWi QfY Qlr Qa4 QaR Qha SiteTracker QaP Qas QcI.
Import Qbq QhP Qui QcWn Qbgh.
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
Import Qdv Qcu Qcm QaH Qb6 Qac QJ Qab QcWr Q7m Qig QcB QY QN Qco.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZN QcZL QcZM QbN Qa3.
Import QcZO Qcok Qcof QcO Qb1J Qa4 QaR QfW FrameIterationWork QcZK Qai QcI Qbq QmB Qbx QG QbS Qcdh QcfZ QVN Qya.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs(start head:T)cut:=exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,Yj2t bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ YkO head(cut+1)(Yj2s bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Import QaX.
Definition undo_driver_heads(start:T)lower:=forall head x,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->lower+1<=clock x ->YbZ start x ->YifM x/\ (forall child rec parent prev rest,YaH x child rec((parent,prev)::rest) ->forall ep en r z,follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->evaluate(Qcu.finish_body,en)=(r,z) ->lower<=clock z ->YbY Qcu.finish_body en(Yh guestFn_state_restore)YIj).
Definition undo_driver_dispatch_at(x:T)lower:=(forall child rec parent prev rest,YaH x child rec((parent,prev)::rest) ->forall ep en r z,follows_route Yw7 YR(dec_clock x)YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->evaluate(Qcu.finish_body,en)=(r,z) ->lower<=clock z ->YbY Qcu.finish_body en(Yh guestFn_state_restore)YIj).
Theorem undo_driver_active_site input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->forall head x,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->cut+1<=clock x ->YifM x -> (forall child rec parent prev rest,YaH x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut) ->undo_driver_dispatch_at x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(YdH _ _ _ _ _ Route)as Path.
pose proof(Y6r _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)as(bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&owns&Pack&Fuel).
destruct(Ycm _ _ _ U0 P0)as(U&P).
destruct(Yj34 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head(cut+1)D U P Seeds Pack Fuel)as(Keep&Heads&_).
destruct(Keep x Pre On Tick)as(Hist&Live).
destruct(Heads x Hist On Tick)as(Active&Storage).
pose proof Pack as((Site&Origin&M) & (_&Nib&Sponge&Low&Floor&PL&Bound&Geo&Room) &_&Cover&_).
assert(HeapWords:forall enS,reached driver head Qcu.finish_body enS ->YbF enS log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcu.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qcu.finish_body enS ->YbF enS log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut YrE).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YZS input ctxt s0 k cut Qcu.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qcu.finish_body enS ->YbF enS log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YrE u v/\Yaw v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:YgO start Qcu.finish_body enS).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
exact(proj2(YII input ctxt s0 k cut Qcu.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site HereS)Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Ycl head x Pre)as Loop.
destruct(Yfe x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YifQ _ _(proj1(path_mapped _ _ _ _ M Iter))Route)as(a&f&_&Same&Epi&Test&End).
assert(Eq:Yj en=Yj f)by(transitivity(Yj(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(history_undo_budget bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Bound Geo Setter x a f en z r child rec parent prev rest Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq(reached_trans _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge))Run Time).
Qed.
Theorem undo_driver_from_active input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in 0<cut ->YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) -> (forall head x,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->cut+1<=clock x ->YbZ start x ->YifM x/\(forall child rec parent prev rest,YaH x child rec((parent,prev)::rest) ->cut+1+1<=clock x ->cleanup_inputs start head cut)) ->undo_driver_heads start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved&Data).
split;[exact Saved|].
exact(undo_driver_active_site input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.
Import Qao.
Import QcZC Q63 QcWi QfY Qlr Qa4 QaR Qha SiteTracker QaP Qas QcI.
Import Qbq QhP Qui QcWn Qbgh.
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
Import Qdv Qcu Qcm QaH Qb6 Qac QJ Qab QcWr Q7m Qig QcB QY QN Qco.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZN QcZL QcZM QbN Qa3.
Import QcZO Qcok Qcof QcO Qb1J Qa4 QaR QfW FrameIterationWork QcZK Qai QcI Qbq QmB Qbx QG QbS Qcdh QcfZ QVN Qya.
Import Qcol Qj3 Qkc Qji QuA Qtf.
Import Qcos Qbbi.
Import Qcot.
Theorem undo_driver_from_saved input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj47 start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.
apply(undo_driver_from_active input ctxt s0 k cut D ltac:(unfold cut;lia)U P Seeds).
intros head x At Pre On Time Bank.
split;[apply Yj46;exact(Saved head x At Pre On Time Bank)|].
exact(Yj45 input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QdLy.
Module QdLz.
Import QT QJ QdLx QdLy.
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
Import QG QJ QaH Qbq QaR Qa4 FrameIterationWork Qcot QaF Qab Qcoy Qai QcO Qj3 Qkc Qji Qcoz Qac QY Qcm QQ Qah Qaz Qap Qcp5.
Import Qcp6.
Open Scope N_scope.
Theorem undo_driver_from_dispatch input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj5K start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(undo_driver_from_saved input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj4V input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(Yj4W input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open&Bank).
pose proof(path_mapped _ _ _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D):mapped start) (reached_trans _ _ _ _ _ _ At(Ycl head x Pre)))as Mx.
destruct(YaC YE YR(dec_clock x))as(j&W).
destruct(YlZ(dec_clock x)y j(proj1 Mx)Run W)as[Step|(pc&u&b&n&Pc&Byte&Call&_&End&_)].
- exact(Yj5J input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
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
Import QG QJ QaH Qbq QaR Qa4 FrameIterationWork Qcot QaF Qab Qcoy Qai QcO Qj3 Qkc Qji Qcoz Qac QY Qcm QQ Qah Qaz Qap Qcp5.
Import lemmas.
Import Qcp6.
Import QQ FrameIterationWork QaF Qab Qaz Qap Qaa Qa6 QJ QG QaH Qbq Qcoy Qah QY Qcm Qac Qa4 Qbz.
Import Ql9 QBW Qad Qe0 Qaw QaP Qcp8 Qbbn Qbbs QbN Qgz Qcp5 Qcp QlQ Qcp9 Qb6 QaJ Qti QuA Q0J QhP QfY Qas Qao QbS.
Import QcPP QVQ Q6y BBCopy QqA.
Import QaG QcpA.
Open Scope N_scope.
Theorem undo_driver_after_reads input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj5Y start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_from_dispatch input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(Yj5U input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(reached_trans _ _ _ _ _ _ H(Qcm.Ycl head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Yfe x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(YaC YE YR(dec_clock x))as(j&W).
destruct(classic(YbH(dec_clock x)y j))as[Step|Go].
{ exact(Yj5J input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Ykm _ _(dec_clock x)y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yay _ _ _ _(Qcm.Ycl head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(Yj44 input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Live.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaH x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(Yj5V b))as[Plain|Other].
- destruct(Yj5W input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words&Slots).
exact(YGp x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(Y54 input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base&n& (G0&ev0&rec0&E&_&Al&_) &Cap).
assert(Pay:YiGC x).
{ split;[exists n;split;[exact G0|unfold YazO;lia]|].
intros child A;unfold YF in A,E;rewrite E in A;injection A as<-;exact Al. }
destruct(YDa _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiGD x site Pay eq_refl Ready)as(Copy&Store&_).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64(YvP start site cut M(Yac _ _ _ D)U P Site Ts)Copy Store). }
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as((hp&old&fresh&warm&_&_&Max&B&T&F&Msg&EndHeap&Ptr&_) &_).
change(w2n Yy)with scratchStart in Max.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(Yj5X input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia)Call)as(Words&Slots).
exact(YGp x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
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
Import QG QJ QaH Qbq QaR Qa4 FrameIterationWork Qcot QaF Qab Qcoy Qai QcO Qj3 Qkc Qji Qcoz Qac QY Qcm QQ Qah Qaz Qap Qcp5.
Import lemmas.
Import Qcp6.
Import QQ FrameIterationWork QaF Qab Qaz Qap Qa6 QJ QG QaH Qbq Qcoy Qah QY Qcm Qac Qa4 Qbz.
Import Ql9 QBW Qad Qe0 Qaw QaP Qcp8 Qbbn Qbbs QbN Qgz Qcp5 Qcp QlQ Qcp9 Qb6 QaJ Qti QuA Q0J QhP QfY Qas Qao QbS.
Import QcpA Qgx Qbdg Qgk Qaa QaG QcPP QVQ Q6y BBCopy QqA QbE.
Import QcpB.
Open Scope N_scope.
Theorem undo_driver_after_memory input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj5d start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_reads input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(Yj5c site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Ch&_&_&Buf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(C:YaH x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(Yj5a input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words&Slots).
exact(YGp x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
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
Import QG QJ QaH Qbq QaR Qa4 FrameIterationWork Qcot QaF Qab Qcoy Qai QcO Qj3 Qkc Qji Qcoz Qac QY Qcm QQ Qah Qaz Qap Qcp5.
Import lemmas.
Import Qcp6.
Import QQ FrameIterationWork QaF Qab Qaz Qap Qa6 QJ QG QaH Qbq Qcoy Qah QY Qcm Qac Qa4 Qbz.
Import Ql9 QBW Qad Qe0 Qaw QaP Qcp8 Qbbn Qbbs QbN Qgz Qcp5 Qcp QlQ Qcp9 Qb6 QaJ Qti QuA Q0J QhP QfY Qas Qao QbS.
Import QcpA Qgx Qbdg Qgk Qaa QaG QcPP QVQ Q6y BBCopy QqA QbE.
Import QcpB QbSo QbgW QdU Qcl Qem QcpC.
Open Scope N_scope.
Theorem undo_driver_after_log input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->saved_log_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_memory input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& ((_&Full) &_) &_).
destruct(Full ev rec tail C)as((l&X0) &_).
pose proof(Ygk x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:Yae site ev)by exact Bf.
destruct(Yvw site ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybt site ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdK site ev)as Al.
destruct(YgCr start site u root stack ev rec tail l(w2n b)_ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank&_).
apply(YGp x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(Ygjk start site u root stack ev rec tail l(w2n b)_ _ _ M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(YBl ev rec i Fe Gap Choice))Call).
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
Import QG QJ QaH Qbq QaR Qa4 FrameIterationWork Qcot QaF Qab Qcoy Qai QcO Qj3 Qkc Qji Qcoz Qac QY Qcm QQ Qah Qaz Qap Qcp5.
Import lemmas.
Import Qcp6.
Import FrameIterationWork Qa6 QaH Qbq Qcoy QY Qcm Qa4.
Import Ql9 QBW Qaw QaP Qcp8 Qbbn Qbbs QbN Qcp5 Qcp QlQ Qcp9 Qb6 QaJ Qti QuA Q0J QhP QfY Qas QbS.
Import QcpA Qgx Qbdg Qgk QaG QcPP QVQ Q6y BBCopy QqA.
Import QcpB QbSo QbgW Qcl Qem QcpC.
Import QT Qaa QrD Qaz Qab SiteTracker Qap Qkj.
Import Qgz Qe0 QdU QDD QaF Qao QbE Qah Qzy Qfs QQ Qbz Qac QJ QeC Qma QG Qad QcpD.
Open Scope N_scope.
Theorem undo_driver_after_transient input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj5i start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_log input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&L&_&Past&Active&_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_&_&_&Journal).
destruct(Journal Pre Here site eq_refl)as(Rt&_&Before&After&_&_&_&J&Cap).
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(Yj5h input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words&Slots).
exact(YGp x y site u ev rec tail root stack C N eq_refl End Words Slots).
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
Import QG QJ QaH Qbq QaR Qa4 FrameIterationWork Qcot QaF Qab Qcoy Qai QcO Qj3 Qkc Qji Qcoz Qac QY Qcm QQ Qah Qaz Qap Qcp5.
Import lemmas.
Import Qcp6.
Import QQ FrameIterationWork QaF Qab Qaz Qap Qa6 QJ QG QaH Qbq Qcoy Qah QY Qcm Qac Qa4 Qbz.
Import Ql9 QBW Qad Qe0 Qaw QaP Qcp8 Qbbn Qbbs QbN Qgz Qcp5 QlQ Qcp9 Qb6 QaJ Qti Q0J QhP QfY Qas Qao QbS.
Import QcpA Qgx Qbdg Qgk Qaa QaG QcPP QVQ Q6y BBCopy QqA QbE.
Import QcpB QbSo QbgW QdU Qcl Qem QcpD QcpE QcpF QZe Qsr QdA QuA Qcp QcpG.
Open Scope N_scope.
Theorem undo_driver_after_self input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->saved_self_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_transient input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Qcm.Ycl head x Pre)))as Mx.
destruct(YaC YE YR(dec_clock x))as(j&Work).
destruct(Yj5m(dec_clock x)y u pc j(proj1 Mx)Run Work Pc Call)as[Step|Ty].
{ exact(Yj5J input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(C:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Yay _ _ _ _(Qcm.Ycl head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Yj5l input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia)Open(Y54 input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)x Pre On ltac:(lia)ev rec tail C)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Ix&Target).
pose proof(YfE x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(YfA bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(YiBC input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Bf Fe Gap Index T)as(Words&_).
apply(YGp x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(Yj5k input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Fetch Call ltac:(lia)Ex Fe Gap Index T addr Clear(proj2(YBl ev rec i Fe Gap Choice)) (YLh site ev rec addr _ Clear(conj Ex eq_refl))).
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
Import QJ QG QaF Qai Qbz Qbdg QN4 Qfs QQ Qah Qac QY QaH Qbq QaR Qa4 FrameIterationWork Qcot Qti Qab Ql9 Qcp9 BBCopy QaG QcpB Qcoy QcO Qj3 Qkc Qji QcpG QbN Qlq QdU Qzy QeC Qb3 Qma QbE Qiv QcRz Qaa Qbbn Qe0.
Import QcpH.
Open Scope N_scope.
Theorem undo_driver_after_accounts input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj5p start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_self input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yg6 start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya4 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeO(Yj x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yae site ev)by(change(Yae(Yj site)ev);rewrite Eq;exact Bf).
pose proof(YgQ site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(YiMA input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YGp x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YBl ev rec i Fe Gap Choice)as(Unt&Hand).
exact(Yj5o input ctxt s0 k site u(w2n b)cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr D Acc Site U P ltac:(lia)Floor Order Nest(YcS site ev rec Ex) (conj X(conj C(fun _ _=>eq_refl)))Handles(proj2 L)Clear Hand Unt(proj1 Clear) (YLh site ev rec addr _ Clear(conj Ex eq_refl))Fetch Call).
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
Import QJ QG QaF Qai Qbz Qbdg QN4 Qfs QQ Qah Qac QY QaH Qbq QaR Qa4 FrameIterationWork Qcot Qti Qab Ql9 Qcp9 BBCopy QaG QcpB Qcoy QcO Qj3 Qkc Qji QcpG QbN Qlq QdU Qzy QeC Qb3 Qma QbE Qiv QcRz Qaa Qbbn Qe0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qgz Qe0 QdU QaF Qaa QaG QbE Qah Qfs QQ Qbz Qac Qai QJ Qab QeC QG.
Import QcpH QcS2 QcpJ.
Open Scope N_scope.
Theorem undo_driver_after_extcopy input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj5v start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_accounts input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yg6 start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx site bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya4 x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(YeO(Yj x)p ptr len);rewrite<-Eq;exact Item. }
assert(Ba:Yae site ev)by(change(Yae(Yj site)ev);rewrite Eq;exact Bf).
pose proof(YgQ site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(YiMC input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia))as(Post&Obs&_).
apply(YGp x y site u ev rec tail root stack Chain Nest eq_refl End(conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(YBl ev rec i Fe Gap Choice)as(Unt&Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_&Top&_).
rewrite Yo in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yj5u input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak D Copy Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Call ltac:(lia)addr(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia))))))Hand(YLh site ev rec addr _ Clear(conj Ex eq_refl))).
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
Import QaF Qma QJ QT Qab SiteTracker QG Qao Qai QbE BBCopy Ql9 QQ Qah Qzy Qac Qbdg Qaa Qbbn Qe0 QY Qem QzC Qbh7 QaH Qbq QaR Qa4 FrameIterationWork Qcot Qti Qcp9 QaG QcpB Qcoy QcO Qj3 Qkc Qji QcpJ Qbz QbN Qlq QdU Qf1 QcL0.
Import QcpK.
Open Scope N_scope.
Theorem undo_driver_after_sload input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj5x start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_extcopy input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yg6 start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(Storage x Hist On ltac:(lia)ev rec tail Chain)as Stored.
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(Yi34 input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site(proj2 L) (proj1 StorageSite))as(Head&_).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak D Site Fetch Call Ex Fe Gap(proj2 L)U P ltac:(lia)Head Bf Copy Arena)as(Words&Slots).
exact(YGp x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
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
Import Qma SiteTracker QG Qai QbE BBCopy Qah Qzy Qac Qbdg Qbbn QY Qem QzC Qbh7 QaH Qbq QaR Qcot Qti Qcp9 QcpB Qcoy QcO Qj3 Qkc Qji QcpJ Qlq QdU Qf1 QcL0.
Import QcpK Q1W QdX Qcp5 Qcp8 QN4 Qb3 Qbbi Qgz Ql9 Qe0 QbN QaG QaP Qbz Qb5 Q8V Qcp QJ Qa4 QbRv QlQ Qbb QT Qaa Qao QQ Qap Qaz Qa6 QuX QbZ QaF Qab.
Import FrameIterationWork.
Import QcpL.
Open Scope N_scope.
Theorem undo_driver_after_short input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->Yj60 start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_sload input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaC YE YR(dec_clock x))as(j&Work).
destruct(classic(YbH(dec_clock x)y j))as[Step|Go].
{ exact(Yj5J input ctxt s0 k cut head x y j D ltac:(unfold cut;lia)U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(Yj5z(dec_clock x)y u j pc(proj1 Ms)Run Work Go Pc Call)as Out.
destruct(classic(Yfd site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No(YCD(dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(Yyu _ W)as(J&Ji&_).
exfalso;exact(Yi1A b Ext J Ji(fun E=>Other(or_intror(or_introl E)))Paid). }
destruct Bank as(ev&rec&tail&root&stack&Live0&Nest&Spill&_).
pose proof(proj1 Live0)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:YdO site u ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfeQ site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(YF site ev)in Ev;unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg2K site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(YGp x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(YBl ev rec i Fr Gap I)as(A&C).
exact(proj2(YfeS site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call)_ A C).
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
Import Qma SiteTracker QG Qai QbE BBCopy Qah Qzy Qac Qbdg Qbbn QY Qem QzC Qbh7 QaH Qbq QaR Qcot Qti Qcp9 QcpB Qcoy QcO Qj3 Qkc Qji QcpJ Qlq QdU Qf1 QcL0.
Import QcpK Q1W QdX Qcp5 Qcp8 QN4 Qb3 Qbbi Qgz Ql9 Qe0 QbN QaG QaP Qbz Qb5 Q8V Qcp QJ Qa4 QbRv QlQ Qbb QT Qaa Qao QQ Qap Qaz Qa6 QuX QbZ QaF Qab.
Import FrameIterationWork.
Import QcpL QcpM Qso Qpy QcpD QgZ QcpN QcpO.
Open Scope N_scope.
Theorem undo_driver_after_store input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->dispatch_ready 85(YxY cut)start cut ->Yj6A start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(undo_driver_after_short input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(Yyu _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&Storage).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(_&Floor&_&_& (e&rr&aa&ak&_&_&_&L) &Core&_).
pose proof(proj1(Yg6 start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:Yj site=Yj x)by reflexivity.
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj67 input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak D Site Fetch Call X Fe Gap(proj2 L)U P ltac:(lia) (Cells ev rec Ex Fe Gap)Bf)as(Words&Slots).
exact(YGp x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem undo_driver_from_launches input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->dispatch_ready 85(YxY cut)start cut ->dispatch_ready 255 YuX start cut ->Yj6C start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(undo_driver_after_store input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold Yj5b in W;cbn[List.In]in W|-*;intuition lia. }
destruct(Yyu _ W)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia)Bank Work pc u b After Go N1 N2(fun G=>Skip(proj1 G))NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Yj69 input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia) (Cells ev rec Ex Fe Gap)Bf Fe Gap)as(Words&Slots).
exact(YGp x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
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
Import SiteTracker QbE BBCopy Qzy Qbdg Qbbn Qem QzC Qbh7 Qti Qcp9 QcpB QcpJ Qlq QdU Qf1 QcL0.
Import QcpK Q1W QdX Qcp8 QN4 Qb3 Qbbi Qgz Ql9 Qe0 QbN QaG Qbz Qb5 Q8V Qcp QbRv QlQ Qbb QT Qaa Qao Qa6 QuX QbZ QcpL QcpM Qso Qpy QcpD QcpO QpG Qcox Qa3 QaP Qja Qma QgZ QaQ.
Import QG QJ QaH Qbq QaR Qa4 FrameIterationWork Qcot QaF Qab Qcoy Qai QcO Qj3 Qkc Qji Qcoz Qac QY Qcm QQ Qah Qaz Qap Qcp5.
Import lemmas.
Import Qcp6.
Import QQ FrameIterationWork QaF Qab Qaz Qap Qaa Qa6 QJ QG QaH Qbq Qcoy Qah QY Qcm Qac Qa4 Qbz.
Import Ql9 QBW Qao Qad Qe0 Qaw QaP Qcp8 Qbbn Qbbs QbN Qgz Qcp5 Qcp QlQ QcpP.
Open Scope N_scope.
Theorem undo_driver_from_publications input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let cut:=lower+1 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YgY start cut ->YgY start(cut+1) ->dispatch_ready 85(YxY cut)start cut ->dispatch_ready 255 YuX start cut ->Y1M start cut ->Yj6F start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(undo_driver_from_launches input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev&rec&tail&root&stack&Ex&Nest&Spill&_&_&Bf&_).
pose proof(proj1 Ex)as(Ev&Cur&_).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&_).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first(fun z=>exists owns,Y7 z bs tx msg fence first owns/\YjB head msg owns)H(fun _ A=>A))as(_&_&_&Route&_).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia)Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(Yj6E start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdLz.
Module QdM0.
Import QT QJ QdLx.
Import QcpS QcT9.
Import QpG QdX QoD QEl.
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
Import QmJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QhZ QgV Qb7 QY7 Qai Qfa QJ QcO QbS QgU QG QmJ QgA Qem Qqs Qep Qd01 Qd03 Qd05 Qqc QoD Qrn QdLy QdLz.
Open Scope N_scope.
Lemma undo_driver_at_later_cut input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YnL start(lower+1) ->YXs start lower ->Yrp start(lower+1) ->YCe start(lower+1) ->YA5 start(lower+1) ->YiBy start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start U P Hist(Warm&Roll&_)Light Paid Cr Memory.
intro In.
destruct(Ycm _ _ _ U P)as(Up&Pp).
destruct(proj2 Hist(lower+1)ltac:(lia)Up Pp)as(((_&_&Meter) &Sites) &_&NextRoll&_).
destruct(Sites In)as((Seeds&_) &_&_&Heads&_).
pose proof Light as(_&_&Destroy&_&_&Writes&Core).
pose proof(YiGp input ctxt s0 k(lower+1)D U P Warm Core Paid Cr)as Launch.
pose proof(YiPF input ctxt s0 k(lower+1)D U P Warm Light Paid Cr Memory)as Dispatch.
exact(undo_driver_from_publications input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy(YiVK input ctxt s0 k(lower+1)D U P Warm Paid Cr Launch Dispatch) (YjSo input ctxt s0 k(lower+1)D U P Seeds Heads Meter)).
Qed.
Lemma meter_history_undo_driver input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in meter_steps start ->Yoz start ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->lower+1<=clock start ->undo_driver_heads start(lower+1).
Proof.
intros D start Steps(T&Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core&Se&_) &Sender&Create&Self&Transient&Storage&_&Logs&Destruct&Writes).
pose proof(YjTG start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(Ycm _ _ _ U P)as(Up&Pp).
assert(Paid:YCe start(lower+1)).
{ exact(YjSq input ctxt s0 k lower D U P(proj1(proj2(Full lower U P)))Core Sender). }
exact(undo_driver_at_later_cut input ctxt s0 k lower D U P HistL(proj2(Full lower U P)) (conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core))))))Paid Create(proj1(proj2(proj1(Joint lower U P))))).
Qed.
Import QEl.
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
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAJ QgV Qai Qfa QJ QcO QgA QhZ Qrn QIW Qd1B.
Import Qtf Qd0p Qd0m QaR FrameIterationWork Qa4 QaH Qbq.
Import QdX QgU QcK QeT Qdk QtK Qaw QbS QcE Qb7.
Theorem covered_undo_driver_heads:covered_starts(fun _ _ s0 k=>1<=k ->undo_driver_heads(set_clock k s0)1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(YkKj input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(Sites&Steps&Later&Arrays&Merge).
assert(Metered:Qrn.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core&Sender&Create&Self&Transient&Storage&Paid&Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(Ycm _ _ _ U P)as(U1&P1).
apply(YjIx input ctxt s0 k(lower+1+1)D U1 P1).
refine(YjTM input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_&_&_&_&_&_&Pay&_).
exact Pay.
}
pose proof(YjTJ input ctxt s0 k D Metered)as History.
destruct(Ycw input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M&Sites0&_).
pose proof(Yac _ _ _ D)as Bs.
destruct(Yf6(set_clock k s0)M Bs(Yf7 _(proj1 M)Sites0))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
exact(meter_history_undo_driver input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QdM0.
Module QdM1.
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
Import Qxw Qbgh QzT QbjD Qas Qcu Qaa Qao QaG Qa3 QbjR QY Qbs Qui QlD Qv8 Qad QHR Qab QZ QT QQ Qac QJ QcQH QcQG QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQI QcQG QN QG QaT.
Import words alignment.
Import QcQH Qac QZ QT Qcu Qaa Qao QaG QQ QJ QcQR QcQG QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdA QbM Qbb Qit Qai QN QT QJ QaM Qc7 QQ QY QaX Qad Qah QG Qaa Qhf QaJ Qbx QbY Qab Qau Qfw Qa8.
Import Qg7 ProtectedGlobal.
Import Qao Qac QaT QZ.
Import panSem.
Import Qas QT QQ QQf Qac QJ Qab QN QaT Qad QnN Qao QG Qai QcX Qa8 Qaa Qau Qba9 QY Qah.
Import panProps.
Import QcQH QcQI QbLl Qit Qbgf QbXI Qbsa Qbgh Qui Qas QZ QT Q7S Qcu Qaa Qao QbN QaG QQ QJ Qab QcWm QcWi Q63 QcWl QcQj QcQn QN QG Qa3 Qbs Qad QY Qac QjN Qji Qcoo Qcom.
Import SiteTracker QbRC Qxw QcQG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcom Qcoq QbAU Q8K Qac QaP Qao QQ QRn Q4E QFg QeL.
Import SiteTracker QsL QZ QT.
Import QaG Qab QJ.
Import QPP QN Qh8 QzF Qui Qad Qaa.
Import Qti Qji QfW QdKk Qbz QjS Qcm Qa4 QaR QaH Qbq Qu5 QuR Qrs Qzg QtX QgG Qe0 Qjp Qai Qbx FrameIterationWork QbN Qb6.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Import QdKo QdLW QdLT Qcp4 QbM QD7.
Import QdLX QdLy QIb.
Theorem finish_undo input ctxt s0 k(fin:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start 1 ->undo_driver_heads start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->YB QG.entry_call start(0+1) ->YA QG.entry_call start(0+1) ->Yki2 start ->Yki3 start ->reached QG.entry_call start Qcu.finish_body fin ->2<=clock fin ->YbY Qcu.finish_body fin(Yh guestFn_state_restore)YIj.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdD2 start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Ycl head pre Prefix))as Loop.
destruct(Yfe pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdH _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yay _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiEw input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(YdyJ _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ydy4 _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YmL head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj2q input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(Y0g start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yl in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yo by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaL _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YF fin child)by(unfold YF;rewrite Ke;exact Ev).
destruct(Y0g start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yl pre rec 16=panSem.Word kd).
{ unfold Yl in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
assert(K:Yl pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg7D pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaH pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcu.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya8 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact Ready.
Qed.
End QdM1.
Module QdM2.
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
Import Qxw Qbgh QzT QbjD Qas Qcu Qao Qa3 Qbs Qui QlD Qv8 QHR Qab QT QJ QcQH QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQI QN QaT.
Import words alignment.
Import QcQH QT Qcu Qao QJ QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdA QbM Qbb Qit QN QT QJ QaM Qc7 QaX Qaw Qhf QaJ QbY Qab Qau Qfw Qa8.
Import Qg7 ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qas QT QQf QJ Qab QN QaT QnN Qao QcX Qa8 Qau Qba9 Qaw.
Import panProps.
Import QcQH QcQI QbLl Qit Qbgf QbXI Qbsa Qbgh Qui Qas QT Q7S Qcu Qao QJ Qab QcWi QN Qa3 Qbs QjN Qcoo Qcom.
Import SiteTracker QbRC Qxw.
Import Qcom QaP Qao QRn QFg QeL QsL Qab.
Import QPP Qh8 QzF Qui QdKk Qbz Qa4 QaR QaH Qbq.
Import Qtg QdKo QcL Qdk QeT Qgf Qti QN QT QJ Qcm QbL QcE Qaw QdKm Qb7 Qfa Qiu Qtf QbS SiteTracker FrameIterationWork.
Import QdLS QbM QdM0 QIb QdM1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_finish:Ymh Qcu.finish_body(Yh guestFn_state_restore)YIj.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Ybk _ _ _(Yad _ _ covered_undo_driver_heads(Yad _ _ Ygd(Yad _ _ Ykhg(Yad _ _ Ycw YeF))))).
intros input ctxt s0 k(Price&D&Open&Facts&Meter&_) (result&last&Top&_&Ztime)fin LF.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as Bs.
destruct(Yf6(set_clock k s0)M Bs(Yf7 _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQq start(0+1))by(intros q Late R;exact(YH5 input ctxt s0 k(0+1)D(YiC _ _ Setters) (proj1(Ym2 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YQq start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj3y input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3p input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Yki2 start).
{ intros head pre Hd Px On Late Op.
pose proof(Yay _ _ _ _(Qcm.Ycl head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Yki3 start).
{ intros head pre Hd Px On Late Dn;exact(Yj3w input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(evaluate(Qcu.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(Yay _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
exact(finish_undo input ctxt s0 k fin D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))U1 P1 Lv St LF Late).
Qed.
End QdM2.
Module QdM3.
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
Import Qxw Qbgh QbsZ QzT QbjD Qas Qcu Qao QaG Qa3 Qkf Qbs Qui QlD Qv8 QHR Qab QT QJ QcQH QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQI QN QG QaT.
Import words alignment.
Import Qkf QcQH QT Qcu Qao QaG QJ QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdA QbM Qbb Qit Qai QN QT QJ QaM Qc7 QaX QG Qaw Qhf QaJ QbY Qab Qau Qfw Qa8.
Import Qg7 ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qas QT QQf QJ Qab QN QaT QnN Qao QG Qai QcX Qa8 Qau Qba9 Qaw.
Import panProps.
Import QcQH QcQI QbLl Qit Qbgf QbXI Qbsa Qbgh Qui Qas QT Q7S Qcu Qao QaG QJ Qab QcWi QN QG Qa3 Qbs QjN Qji Qcoo Qcom.
Import SiteTracker QbRC Qxw.
Import Qcom QaP Qao QRn QFg QeL QsL QaG Qab.
Import QPP Qh8 QzF Qui QdKk Qbz Qa4 QaR QaH Qbq.
Import QcK QcL Qdk QeT Qgf Qti Qji QN QT QJ Qcm Qai QbL QcE Qaw QdKm Qb7 Qfa Qiu Qtf QbS SiteTracker FrameIterationWork.
Import QbM Qcop Qd0x Qk3 QjS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YkkY(start:state 64 HostMemory.HostMemory):=forall head pre child,reached QG.entry_call start driver head ->Qbq.driver_prefix head pre ->Yan Yar pre=true ->2<=clock pre ->YF(dec_clock pre)child ->~Y0V(dec_clock pre) ->Y5W(dec_clock pre)child.
Theorem YkkZ:covered_starts(fun _ _ s0 k=>YkkY(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ykhg(Yad _ _ Ycw YeF)))).
intros input ctxt s0 k(D&Open&Facts&Meter&_)head pre child At Pre On Time Ev Need.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as Bs.
destruct(Yf6(set_clock k s0)M Bs(Yf7 _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Ycm _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQq start(0+1))by(intros q Late R;exact(YH5 input ctxt s0 k(0+1)D(YiC _ _ Setters) (proj1(Ym2 start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
pose proof(Yay _ _ _ _(Qcm.Ycl head pre Pre))as Bd.
change(clock pre<=clock head)in Bd.
destruct(classic(YmL head))as[Done|Live].
- destruct(Yj3w input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 At Done Pre On ltac:(lia))as(Root& ->).
change(2<=clock head)in Time.
set(cut:=clock head-2).
assert(Bound:cut<=clock start)by(unfold cut;pose proof(Yay _ _ _ _ At);lia).
assert(Higher:YB QG.entry_call start(cut+1) /\YA QG.entry_call start(cut+1)).
{ split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia)A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia)X Y). }
exact(proj2(YjYy input ctxt s0 k cut D Meter Bound(proj1 Higher)(proj2 Higher))head child At ltac:(unfold cut;lia)Done Root Ev Need).
- destruct(Yj3v start head pre 2(Open head At ltac:(lia)Live)Pre On Time)as(_&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&frames&floor&J&Bounds&St&_).
exact(Yj3c _ bs pl rows n bo arr tx log buf msg fence first frames floor child J Bounds St Ev).
Qed.
End QdM3.
Module QdM4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork Qap Qaz QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao QbT FrameIterationWork QaB.
Import Parameters.
Import QbF Qbq.
Import QdE QcR QbT.
Import QaX QdV Qcu.
Definition Ykka:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_first].
Example epi_route:unique_route Ykka(invokes_name(strlit "frame_epilogue"))YR QdE.epilogue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ykkb {F}(iter site:state 64 F):code iter=Yi ->follows_route Ykka YR iter QdE.epilogue_call site ->Yj site=Yj iter.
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
destruct(YaC YE YeC(YaX iter))as(j&W).
destruct(Yahx _ _ j Step W)as[(_&Same&_)|(pc&u&n&_&Call&N&Last&_)].
- rewrite Eq;exact Same.
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yai2(Ybj(YaX iter)pc)u n Code Call N);unfold Ybj,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcU,Ya;cbn[set_var set_locals locals res_var];repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QdM4.
Module QdM5.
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
Import Qbgf QbXI Qbgh Qui Qas QT QU Qcu Qao QaG Qng QQ QJ Qab Q63 QcWl QcQj QcQn QjN QN Qa3.
Import Parameters.
Import SourceSemantics.
Import QIb Qb4.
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
Import QbXH Qxw QzT Qui Qas QT QU Qao QaG Qng QQ Qab QjN QN.
Import QdLu SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcX QT QiP QkC QQ QJ QN QG.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qas QQ QJ QN QG QcWu QcB QU QT.
Import SourceSemantics Parameters.
Import panProps.
Import QcfX QcWr.
Import HostMemory.
Import Lia.
Import Qd0m Qckn Qckq Qcko Qao QJ Qab QQ QBb QaG Qam Qaz6 QdM3 Qbq Qa4 Q5v QdLn Qng Qk3 QaH QaR QIb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma unmodified_credit(s:T)w:mapped s ->Ya s(strlit "snap")w ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->Ybr s(Yh guestFn_state_restore)YIj.
Proof.
intros M Snap J r t k E N W.
pose proof(restore_work s t r k M E N W)as L.
assert(Zero:YB2 s=0).
{ unfold YB2,Ya in*;rewrite J,Snap;cbn[ValWord];lia. }
rewrite Zero,N.mul_0_r in L;eapply N.le_trans;[exact L|unfold YIj,YkkL;lia].
Qed.
Lemma choose_epilogue(start head pre en y:T)flag w:YkkY start ->reached QG.entry_call start driver head ->Qbq.driver_prefix head pre ->Yan Yar pre=true ->2<=clock pre ->mapped en ->Yj en=Yj(dec_clock pre) ->Yj y=Yj en ->eval en(Ybb(strlit "ev")160)=Some(ValWord flag) ->flag<>n2w 0 ->eval en YeY3=Some(ValWord w) ->Ya y(strlit "snap")w ->Ybr y(Yh guestFn_state_restore)YIj.
Proof.
intros Dirty At Prefix On Late M Eq Entry Flag NZ Snap Hw.
assert(My:mapped y)by(change(mapped(Yj y));rewrite Entry;exact M).
destruct(classic(FLOOKUP(globals y)journal_key=Some(ValWord w)))as[Same|Diff].
{ exact(unmodified_credit y w My Hw Same). }
change(eval(Yj en)(Ybb(strlit "ev")160)=Some(ValWord flag))in Flag.
change(eval(Yj en)YeY3=Some(ValWord w))in Snap.
rewrite Eq in Flag,Snap.
assert(Child:exists child,YF(dec_clock pre)child).
{ unfold YF. change(eval pre(Ybb(strlit "ev")160)=Some(ValWord flag))in Flag.
unfold Ybb,YfH in Flag;cbn[eval extra.OPT_MMAP]in Flag.
change(globals(dec_clock pre))with(globals pre).
destruct(FLOOKUP(globals pre)(strlit "ev"))as[[[child]| |]|];try(exists child;reflexivity);try discriminate Flag.
}
destruct Child as(child&Ev).
assert(Need:~Y0V(dec_clock pre)).
{ intros[No|(v&SnapshotRead&J)].
- change(eval(Yj(dec_clock pre))(Ybb(strlit "ev")160)=Some(ValWord(n2w 0)))in No;rewrite Flag in No;injection No as H;exact(NZ H).
- change(eval(Yj(dec_clock pre))YeY3=Some(ValWord v))in SnapshotRead.
rewrite Snap in SnapshotRead;injection SnapshotRead as<-;apply Diff;rewrite(f_equal(@globals _ _)(eq_trans Entry Eq):globals y=globals(dec_clock pre));exact J. }
destruct(Dirty head pre child At Prefix On Late Ev Need)as(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Geo&Live&_).
refine(live_entry_credit(dec_clock pre)y _ _(eq_trans Entry Eq)).
- change(mapped(Yj(dec_clock pre)));rewrite<-Eq;exact M.
- exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QdM5.
Module QdM6.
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
Import Qbgf QbXI Qbgh Qui Qas QT Qcu Qao QQ QJ Qab Q63 QcWl QcQj QcQn QjN QN Qa3.
Import Parameters.
Import SourceSemantics.
Import QIb.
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
Import QbXH Qxw QzT Qui Qas QT Qao QQ Qab QjN QN.
Import Qaq QdLu SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcX QT Qav QiP QkC QQ QJ QN QG.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qas QQ QJ QN QG QcWu QcB QT.
Import SourceSemantics Parameters.
Import panProps.
Import QcfX QcWr.
Import HostMemory.
Import Lia.
Import Qd0m Qckn Qckq Qcko QcC Qav Qao Qaq QJ Qab QQ Qb9 QTJ QBb Qckp Qaz6 QdM3 Qbq Qa4 QaH QaR QIb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qlo QdM5.
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(Yrn restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(YaF(Yip restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb9 QTJ QBb Qckp.
Local Definition epi_members:=Eval vm_compute in grow_preparation 24(source_callees(Yh guestFn_frame_epilogue)).
Local Example epi_scope:List.forallb(YaF YiuP(YdB epi_members))(functions guestAst)=true/\ List.forallb(YaF(fun _=>false)(YdB epi_members))(functions guestAst)=true/\ excludes_site(fun _=>false)(YdB epi_members)(Yh guestFn_frame_epilogue)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem epilogue_restores(start head pre en:T):YkkY start ->reached QG.entry_call start driver head ->Qbq.driver_prefix head pre ->Yan Yar pre=true ->2<=clock pre ->mapped en ->Yj en=Yj(dec_clock pre) ->YbY(Yh guestFn_frame_epilogue)en(Yh guestFn_state_restore)YIj.
Proof.
intros Dirty Begin Prefix On Late M Eq x r t k Path Mx.
destruct(Ygi _ _ _ unique_restore_decl restore_parents(Yh guestFn_frame_epilogue)en x _(proj1 M)ltac:(vm_compute;reflexivity)eq_refl Path eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&Fn&Here&Call& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:YiuP p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct epi_scope as(A&C&B).
pose proof(YNS _ _ _ _ _ _ A C B(proj1 M)At Mark)as Lex.
destruct(YeY6 en u p _ args Lex Here)as(-> &_& -> &flag&Ev&Nz).
destruct(YeY7 en _ ls rt(proj1 M)Call)as(w&Snap&_&Hw&Entry).
exact(choose_epilogue start head pre en _ flag w Dirty Begin Prefix On Late M Eq Entry Ev Nz Snap Hw r t k).
Qed.
End QdM6.
Module QdM7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import QcC QaW Qc9 Qbq Qaq Qav QaX QdV Qcu Qny QdE QdM4.
Definition Ykkc(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual _ _) (Call _ f _)_)_=>bool_decide(f=strlit "state_restore")|_=>false end.
Example concrete_epi_calls:YAU Ykkc Ymt(YbSH(strlit "frame_epilogue")) /\ excludes_site(Yip Ykkc Ymt)(fun _=>true)QG.entry_call=true/\YUL(strlit "frame_epilogue")=[QdE.epilogue_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem Ykkd {F}(start fin:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn_frame_epilogue)fin ->exists head pre site,reached QG.entry_call start driver head/\driver_prefix head pre/\Yan Yar pre=true/\ follows_route Ykka YR(dec_clock pre)QdE.epilogue_call site/\child_run QdE.epilogue_call site(Yh guestFn_frame_epilogue)fin/\Yj fin=Yj site.
Proof.
intros C At;destruct concrete_epi_calls as((D&P) &Initial&Only).
destruct(Ygi _ _ _ D P QG.entry_call start fin _ C Initial eq_refl At eq_refl)as(p&site&Visit&Edge& [Bad|(fn&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbSH in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "frame_epilogue")p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc3(invokes_name(strlit "frame_epilogue"))QG.entry_call start site p C Visit Marked)as Member.
change(List.In p(YUL(strlit "frame_epilogue")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(YeW _ _ _ _ start site epi_route C Visit)as(iter&Hit&Follow).
destruct(Ysz start iter C Hit)as(head&pre&Begin&Prefix&On& ->).
exists head,pre,site;auto 9.
Qed.
End QdM7.
Module QMs.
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
Import Qxw Qbgh QzT QbjD Qas Qcu Qao Qa3 QY Qbs Qui QlD Qv8 QHR Qab QT Qac QJ QcQH QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQI QN QaT.
Import words alignment.
Import QcQH Qac QaJ QdLo QdM2 QT Qcu Qao QJ QY QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdA QbM Qbb Qit QN QT QJ QaM Qc7 QY QaX Qhf QaJ Qbx QbY Qab Qau Qfw Qa8.
Import Qg7 ProtectedGlobal.
Import Qao Qac QaT Qaf.
Import panSem.
Import Qas QT QQf Qac QJ Qab QN QaT Qao QcX Qa8 Qau Qba9 QY.
Import panProps.
Import QcQH QcQI QbLl Qit Qbgf QbXI Qbsa Qbgh Qui Qas QT Q7S Qcu Qao QJ Qab QcWi QN Qa3 Qbs QY Qac QjN Qcoo Qcom.
Import SiteTracker QbRC Qxw.
Import Qcom QaP Qao QRn QFg QeL QsL Qab.
Import QPP Qh8 QzF Qui QdKk Qbz Qa4 QaR QaH Qbq.
Import Qtg QcL Qdk Qgf QN QT QJ Qcm Qaf QY QbL Qfa Qtf SiteTracker FrameIterationWork.
Import QdLS QbM QIb QdM6 QdM3 QdM7 QdM4 Qbx Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem undo_inside_epi:Ymh(Yh guestFn_frame_epilogue) (Yh guestFn_state_restore)YIj.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(Ybk _ _ _(Yad _ _ YkkZ Ycw)).
intros input ctxt s0 k(Dirty&Facts) (result&last&Top&_&Ztime)en Here.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
set(start:=set_clock k s0)in*.
pose proof(proj1 M:code start=Yi)as C.
destruct(Ykkd start en C Here)as(head&pre&site&Begin&Prefix&On&Follow&Edge&Eq).
pose proof(YdH _ _ _ _ _ Follow)as V.
assert(Ci:code(dec_clock pre)=Yi).
{ pose proof(YJ _ _ C _ _ Begin)as Ch.
exact(YJ _ _ Ch _ _(Qcm.Ycl head pre Prefix)). }
pose proof(Ykkb _ _ Ci Follow)as Frame.
destruct(evaluate(Yh guestFn_frame_epilogue,en))as[rr zz]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ Here Top E)as End.
pose proof(Yay _ _ _ _ V)as Hi.
pose proof(YBD _ _ _ _ Edge)as Hi2.
assert(Late:2<=clock pre)by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in Hi;lia).
exact(epilogue_restores start head pre en Dirty Begin Prefix On Late(path_mapped _ _ _ _ M Here) (eq_trans Eq Frame)).
Qed.
Theorem undo_inside_rounds:Ymh YR(Yh guestFn_state_restore)YIj.
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yad _ _ undo_inside_finish undo_inside_epi))).
intros input ctxt s0 k(Facts&F&E)s At en r t j Inside.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(YkkN s en(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(b&u& [-> | -> ] &Hit&Call).
- exact(F u(reached_trans _ _ _ _ _ _ At Hit)en r t j Call).
- exact(E u(reached_trans _ _ _ _ _ _ At Hit)en r t j Call).
Qed.
End QMs.
Module QMt.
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
Import QgV QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QJ.
Import QkI Qkw Qmh Qfb FrameIterationWork Qbf.
Import QiX QcM QdKu.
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
Import Qbb QT Qao Qa6 QuX QbZ Qab.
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
Import QgV QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork QbQ Qva Qa3 Qe4.
Import Qgf QaR QbZ.
Import QJ.
Import QkI Qkw Qmh Qfb FrameIterationWork Qbf.
Import QiX QcM Qga Qvf QMo QIb.
Open Scope N_scope.
Definition restore_given:=List.app new_given[(strlit "state_restore",YIj)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(YbW restore_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YdY(exit_cost(YbW restore_given))revert_exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using YbW YaN Ybo walk known Yey.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(Ya0 root start)restore_given ->Yby round_rate root start Ybo revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok round_rate _ Yey _ root start(Yh9 _ _ _ G) (YiU root start)_ 200%nat _[]_ s(Yel _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ymm;[exact(Yh9 _ _ _ G)|apply YiU|constructor].
- intros x a v A;discriminate A.
Qed.
End QMt.
Module QdM8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaz QbZ Qap QT QN QQ.
Open Scope N_scope.
Import Qb4 Qbf QJ Qrv Qa6g QS4 Qa6h Qa2u QaM QbQ Qa6f Qa6o Qa6p QU QHI QdY Qfb QdJX.
Local Opaque evaluate Yi source_work.
  Definition few_pairs:renv:=[(strlit "n_pairs",(0,Yb4P))].
Definition few_check_price:N:=705731245180577.
Lemma few_computed:match body_price fast_table fast_rows 6000 Yb4V few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Yds F(YaN m) ->List.Forall(row_fine F)T ->match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->Ybr s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite<-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque fast_table fast_rows body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=Yb4P ->Ybr s Yb4V few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(Ydr x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known fast_table fast_rows 6000 Yb4V few_pairs few_check_price s YkXG YkXI few_computed M K).
Qed.
Definition few_wrapper_price:N:=YKa+YE Yv4+few_check_price+Yb5e.
Theorem few_wrapper_work {F} root(start s:state 64 F):reached root start Yl1 s ->mapped s ->Yb5f s ->Ybr s Yl1 few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YE Yv4+(few_check_price+Yb5e)).
assert(Suffix:forall u,caller_path Y7r Yv4 u Yl1 s ->mapped u ->Ybr u Yv4 suffix).
{ intros u Path Mu.
pose proof(YMR _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybr u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb4S YGS) (YE Yv4+(few_check_price+Yb5e))).
apply(Yb5c _ _ _ _ _ few_check_price Yb5e _ Mu).
- intros body ls rt Entry.
destruct(Yb4U _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@Yeg F _ YY1 _ _ post_price). }
pose proof(Yb48 _ _ _ _ YKa suffix s r t k checker_cut(@Yeg F _ YY1 _ _ prefix_price)ltac:(unfold suffix,Yb5e;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in*;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start Yl1 s ->mapped s ->frame_values s ->Ybr s Yl1 few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(Yb5k s M V)). Qed.
End QdM8.
Module QdM9.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY Qmj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma shift_decl:Yk4(strlit "nlz32") [(strlit "x",One)] (Yh guestFn_nlz32)One.
Proof. look_up. Qed.
Lemma big_decl:Yk4(strlit "bn_divmnu") [(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "un",One);(strlit "vn",One)] (Yh guestFn_bn_divmnu)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition down_state(E:env)x c top(l:env) (_:world) (a:N):Prop:=exists i,i<=512/\l=upd x(ValWord(n2w i))E/\a+c*i<=top.
Definition down_with(E:env)x y c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=513/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*i<=top.
Definition up_state(E:env)x m c top(l:env) (_:world) (a:N):Prop:=exists i,i<=m/\l=upd x(ValWord(n2w i))E/\a+c*(m-i)<=top.
Lemma more_left i:i<wrap ->(if word_cmp Lower(n2w 0) (n2w i:word 64)then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<i.
Proof. intros B G;destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]. Qed.
Lemma more_up i m:i<wrap ->m<wrap ->(if word_cmp Lower(n2w i:word 64) (n2w m)then n2w 1 else n2w 0:word 64)<>n2w 0 ->i<m.
Proof. intros A B G;apply YsW in G;cbn[word_cmp]in G;rewrite YpC,!small_word in G by assumption;apply N.ltb_lt;exact G. Qed.
Definition up_with(E:env)x y m c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=m/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*(m-i)<=top.
Definition trial_state(E:env)top(l:env) (_:world) (a:N):Prop:=exists q r g,w2n q<2^32/\l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\a+60*(w2n q+(if g then 1 else 0))<=top.
Lemma trial_down(q x y:word 64):(if word_cmp Lower x(q*y)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<w2n q.
Proof.
intro G;apply YsW in G;destruct(N.eq_dec(w2n q)0)as[Z|];[|lia].
assert(q=n2w 0)as ->by(apply word_eq_w2n;exact Z);cbn[word_cmp]in G.
replace(n2w 0*y)%w with(n2w 0:word 64)in G by(rewrite<-(n2w_w2n y),word_mul_n2w,N.mul_0_l;reflexivity).
rewrite YpC in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;lia.
Qed.
Lemma one_less(q:word 64):0<w2n q ->w2n(q-n2w 1)%w=w2n q-1.
Proof. intro H;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac parts:=match goal with H:YkRO ?v|- _=>destruct H as(? & ? & -> & ?)end.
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
Ltac downs:=match goal with|-context[(n2w ?i-n2w 1)%w]=>rewrite(YkRR i)by(unfold wrap;lia)end.
Ltac lwalk:=repeat first[exact I|parts|downs|progress intros|progress values|shifts|fields|open_tracked|unknown|one_step|match goal with|- _/\ _=>split end].
Lemma span_word m n:n<=m ->m<=512 ->(n2w m-n2w n+n2w 1:word 64)%w=n2w(m-n+1).
Proof. intros A B;apply word_eq_w2n;rewrite sum_value;rewrite ?sub_value;rewrite ?small_word;unfold wrap;try lia;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Definition big_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _)]=>0<w2n n/\w2n n<=w2n m/\w2n m<=width|_=>False end.
Definition big_table:specs:=[(strlit "div64by32",tracked three_words 4000(fun _ _ v _=>YkRO v));(strlit "nlz32",Yfl 200)].
Lemma fixed_low F f n m ps body sh:Yk4 f ps body sh ->Yamz f=Some m ->m<=n ->@spec_ok F f(Yfl n).
Proof.
intros D P Le;refine(Yu8 F f ps body sh n D _);intros s r t k M E Nt W;pose proof(@Yan0 F _ _ _ _ _ D P s r t k M E Nt W);lia.
Qed.
Lemma big_table_ok F:@specs_ok F big_table.
Proof. apply specs_cons;[apply YkRT|apply specs_cons;[|apply specs_nil]]. apply(fixed_low F _ 200 79 _ _ _ shift_decl);[vm_compute;reflexivity|vm_compute;discriminate]. Qed.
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
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
- lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(down_state l(strlit "i")100 60000))end.
{ exists(n-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u1 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(down_state l(strlit "i")100 120000))end.
{ exists(m-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear i Le a Pay;intros l u2 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(down_with l(strlit "j") (strlit "i")big_round((width+1)*big_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+big_round<=(width+1)*big_round+130000)by(unfold big_round in*;lia).
assert(Hx':forall k,k<=a+big_round ->kx k)by(intros;apply Hx;unfold big_price,big_round in*;lia).
lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(trial_state l(a+257698043000)))end.
1,3:do 2 eexists;exists true;split;[|split;[reflexivity|]];[first[assumption|reflexivity]|];cbv iota;unfold after;first[change(w2n(n2w 4294967295:word 64))with 4294967295;lia|match goal with H:w2n ?x<2^32|-context[w2n ?x]=>change(2^32)with 4294967296 in H;lia end].
all:intros l u4 b(qh&rh&g&Small& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try match goal with|L:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- trial_state _ _ _ _ _=>apply trial_down in L;pose proof(one_less x L)as Q1;do 2 eexists;exists true;split;[|split;[reflexivity|]];rewrite Q1;[|unfold after];change(2^32)with 4294967296 in*;cbv iota in*;lia| |- trial_state _ _ _ _ _=>do 2 eexists;exists false;split;[|split;[reflexivity|]];[assumption|unfold after;cbv iota in*;lia]end.
  all:assert(Cost':b<=a+257698043000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(up_with l(strlit "i") (strlit "k")n 100(a+257698100000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_up i1).
  all:assert(Cost1':c<=a+257698100000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye1(up_with l(strlit "i") (strlit "k")n 100(a+257698160000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+257698160000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(up_state l(strlit "j")513 60((width+1)*big_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye1(up_state l(strlit "i")n 100((width+1)*big_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
Qed.
End Size.
End QdM9.
Module QdMA.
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
Import QaR Qe9 Qaz QbZ QT QN QdY QhR Qs5 QBG QB4 QDY QbQ Qa5U Qfb QdJH Qik QdJZ QdJa.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YK1 YaN length_state.
Import QdM9.
Section Narrow.
Variable width:N.
Hypothesis small_width:width<=512.
Definition Ykke:state2:=take trial_text(YK1,[]) (Row 600 "digits_len" [top;(0,width)]).
Definition Ykkf:=22*width+7.
Hypothesis table_len:snd Ykke=[(strlit "digits_len",([top;(0,width)],(Ykkf,(0,width))))].
Lemma Ykkg F:good F Ykke.
Proof. unfold Ykke;apply take_good;[apply trial_text_ok|apply YkXa]. Qed.
Definition mod_table:specs:=[(strlit "digits_len",row_spec[top;(0,width)]Ykkf(0,width));(strlit "memcpy",Yfl copy_price);(strlit "memzero",Yfl clear_price); (strlit "bn_divmnu",tracked(big_args width) (big_price width) (fun _ _ _ _=>True))].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[apply big_spec;exact small_width|apply specs_nil]]]].
- pose proof(proj2(Ykkg F))as R;rewrite table_len in R;exact(YkXY F _ _ _ _(List.Forall_inv R)).
- refine(Yu8 F _ _ _ _ _ copy_decl _);exact(@Yas2 F _ _ _ _ _ copy_decl(f_equal fst leaves_checked)).
- refine(Yu8 F _ _ _ _ _ clear_decl _);exact(@Yas2 F _ _ _ _ _ clear_decl(f_equal snd leaves_checked)).
Qed.
Definition mod_price:N:=(big_price width)+copy_price+clear_price+Ykkf+1000.
Definition mod_args:list rng:=[top;(0,width);top;(1,512);top;top;top;top].
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r/\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Lemma next_range a A x(r:list(panSem.v 64)):List.Forall2 ranged(a::A) (panSem.Val(Word x)::r) ->inside a(w2n x) /\List.Forall2 ranged A r.
Proof. intro H;inversion H as[|? ? ? ? P Q];split;[exact P|exact Q]. Qed.
Theorem bn_mod_spec F:@spec_ok F(strlit "bn_mod") (row_spec mod_args mod_price top).
Proof.
apply(body_ok F mod_table 40 _ _ _ _ _(mod_table_ok F)YkXd eq_refl).
intros vs w kx kr Sh(A&Hx&Hr);unfold mod_args in A.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(u&v1& -> &S1);destruct(next_word _ _ S1)as(m&v2& -> &S2);destruct(next_word _ _ S2)as(v&v3& -> &S3);destruct(next_word _ _ S3)as(n&v4& -> &S4);destruct(next_word _ _ S4)as(r&v5& -> &S5);destruct(next_word _ _ S5)as(q&v6& -> &S6);destruct(next_word _ _ S6)as(un&v7& -> &S7);destruct(next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
(destruct(next_range _ _ _ _ A)as[_ A1];destruct(next_range _ _ _ _ A1)as[M1 A2];destruct(next_range _ _ _ _ A2)as[_ A3];destruct(next_range _ _ _ _ A3)as[N1 _];clear A A1 A2 A3).
(apply YkXe in M1;[|lia];apply YkXe in N1;[|lia]).
assert(Hr':forall v w' k,k<=mod_price ->kr v w' k)by(intros;apply Hr;[assumption|apply top_all]);clear Hr;rename Hr' into Hr.
unfold guestFn_bn_mod,mod_table;cbn[Yh body].
Ltac guards:=match goal with|- List.Forall2 ranged _ _=>constructor;[apply top_all|constructor;[apply inside_of;cbn[fst snd];lia|constructor]]end.
Ltac pay Hx Hr:=solve[apply Hx;unfold after,mod_price in*;lia|apply Hr;unfold after,mod_price in*;lia].
Ltac value:=match goal with|- shape_of ?v=One ->_=>destruct v as[[?]|?|? ?];intro;[|discriminate|discriminate] |H:ranged(0,width) (panSem.Val(Word _)) |- _=>apply YkXe in H;[|lia]end.
(repeat first[pay Hx Hr|guards|value|progress unfold row_spec|progress lwalk]).
  match goal with L:(if word_cmp Lower ?x n then _ else _)=n2w 0|- big_args _ _ _=>apply YzL in L;cbn[word_cmp]in L;rewrite YpC in L;apply N.ltb_ge in L end.
unfold big_args;lia.
Qed.
Definition mod_row:row:=(strlit "bn_mod",(mod_args,(mod_price,top))).
Lemma mod_row_fine F:row_fine F mod_row.
Proof. exact(YkXZ F _ _ _ _(bn_mod_spec F)). Qed.
End Narrow.
Print mod_row_fine.
Eval vm_compute in snd(Ykke 16).
End QdMA.
Module QdMB.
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
Import QaR Qe9 Qaz QbZ QT QN QdY Qs5 QBG QB4 QDY QbQ Qa5U Qfb QdJH Qik QdJZ QdJa.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YK1 YaN length_state.
Import QdJb QdMA.
Definition limits:=[4;8;16;32;64;128;256].
Definition lengths:=List.map(fun d=>snd(Ykke d))limits.
Example length_table:lengths=List.map(fun d=>[(strlit "digits_len",([top;(0,d)],(Ykkf d,(0,d))))])limits.
Proof. vm_compute;reflexivity. Qed.
Definition Ykkh(d:N):list step:=[Row 600 "digits_len" [top;(0,d/2)];Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,d*2);top]].
Definition Ykki:list step:=List.app QdJb.sharp_plan(List.flat_map Ykkh(List.rev limits)).
Definition Ykkj:=List.app(List.map QdMA.mod_row limits)[QdJb.mod_row].
Definition slim:state2:=List.fold_left(take trial_text)Ykki(YK1,Ykkj).
Lemma Ykkk F:List.Forall(row_fine F)Ykkj.
Proof.
unfold Ykkj,limits;cbn[List.map List.app].
constructor;[refine(mod_row_fine 4 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 0%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 8 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 1%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 16 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 2%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 32 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 3%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 64 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 4%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 128 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 5%nat xs[])length_table)|].
constructor;[refine(mod_row_fine 256 ltac:(vm_compute;discriminate)_ F);exact(f_equal(fun xs=>List.nth 6%nat xs[])length_table)|].
constructor;[exact(QdJb.mod_row_fine F)|constructor].
Qed.
Lemma slim_ok F:good F slim.
Proof.
unfold slim;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@Qa5U.Yas2 F)|apply Ykkk].
Qed.
End QdMB.
Module QdMC.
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
Import Qb4 QaR Qe9 Qaz QbZ Qap QT QN QdY Qfb Qpu QJB QHI Qik QJh QQ Qga QcM Qxb QJ.
Import alist.
Import QiX.
Import Qrk QDf Qmh.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition widths:list rng:=[(0,8);(9,16);(17,32);(33,64);(65,128);(129,256);(257,512);(513,18446744073709551615)].
Lemma Ykkl {F}(en:state 64 F)x l:knows en l ->exists a,List.In a widths/\knows en((x,a)::l).
Proof.
intro K;destruct(Ykib en x widths eq_refl)as(a&I&R);exists a;split;[exact I|].
intros y b u;cbn[rassoc];destruct(Yd0 y x)eqn:E.
- intros B U;apply(R y b u);[cbn[rassoc];rewrite E;exact B|exact U].
- exact(K y b u).
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(Yyb T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
  Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint tier fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YE p)) (tier fuel(setr x(range l e)l)q) |Seq a b=>plus(Some 1) (plus(flat_at l a) (tier fuel(behind a l)b)) |DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YE p)) (plus(call_part f args l) (if Yd0 x(strlit "mlen")then most_of(fun i=>grow C T X fuel((x,i)::rdrop x l)q)widths else match args with[e]=>if andb(Yd0 f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else tier fuel(rdrop x l)q|_=>tier fuel(rdrop x l)q end))else None|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YvT root start f args out.
Hypothesis Xs:YBe root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(YkVa p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact R.
- destruct(YkVb a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(Ydr x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem Y4T fuel:forall p l n(s:state 64 F),tier fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yd8 C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yd8 C s q m).
{ intros q m Qm Rq;destruct(YNG T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(Yz8 C s q m Ok M H B). }
destruct p;cbn[tier]in Q;try exact(Fl _ _ Q Re).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YI _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yd8 C s(DecCall y sh f args ?q)_=>assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body a); [intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;exact(proj1(YGj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];assert(Pl:tier fuel(rdrop y l)q=Some b ->Yd8 C s(DecCall y sh f args q) (YE(DecCall y sh f args q)+(a+b))); [intro Qp;apply YkVY;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with(if Yd0 ?y _ then _ else _)=_=>destruct(Yd0 y(strlit "mlen"))eqn:Sp end.
{ apply YkVY;[exact M|exact H|exact Cal|exact Fo|].
intros en Step Me He Oth.
match type of Oth with forall z,z<>?y ->_=>destruct(Ykkl en y _(other_locals l y s en K Oth))as(i&I&R)end.
destruct(YC1 _ _ _ _ Qb I)as(c&Qc&Le).
intros r t k E Nt W.
destruct(grow_ok C T X root start Ts Xs fuel _ _ _ en Qc(reached_child _ _ _ _ _ _ Re Step)Me He R r t k E Nt W)as[B A].
split;[lia|exact A]. }
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with Yd0 ?f _=_=>destruct(Ydr f alloc_name)as[->|];[|discriminate Nm]end.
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
+intros en Step Me He Oth;destruct(YNG T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(Yz8 C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QdMC.
Module QdMD.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ QkI Qkw Qmh Qfb FrameIterationWork.
Import QBS.
Import QiX Qlx QdY QC2 Qga QcM.
Import words.
Import QDf Qrk QdM8 QdJS Qik QdJH Qa6g Qa6p QdMB QdMC.
  Definition lean_rate:N:=16000000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YvT root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YBe root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(YbW Ye6)sharp_rows.
Definition curves:rows_fun:=known YDk YEr.
Definition digits:rows_fun:=least base_rows(known(fst slim) (snd slim)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(Y4T lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 lean_rate s p n) ->Ycf lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycf lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbP:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbP:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YdY(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YdY(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YdY(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:YdY(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YdY(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YdY(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:YdY(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YdY(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
  Definition pre_new:N:=735866798490317.
Lemma new_computed:YdY(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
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
Hypothesis Given:List.Forall(Ya0 root start)Ye6.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yh9 root start Ye6 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YDk YEr YNn YOj)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F slim).
{ exact(slim_ok F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Ycf lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Yel _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Yel _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Yel _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Yel _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Yel _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Yel _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Yel _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Yel _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycf lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yby lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
  Definition pairs_funded:Prop:=forall s,reached root start Yl1 s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yby lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Yel _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yz8 lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdMD.
Module QGs.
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
Import Qbb Qao Qa6 QuX Qab QbT Qsb Qaz QbZ Qbd QgH QlQ Qcp QaF QaR QfR Qap QN QT QQ.
Import FrameIterationWork QJ.
Import QdY Qfb Qik Qga Qoe Qlx Qn1 Qxi QkI Qgf.
Open Scope N_scope.
Import Qsb QA6 QQ Qc6 QcM Qxb QiX Qga Qfb.
Import QaF FrameIterationWork Qcp Qab.
Open Scope N_scope.
Import Qmh.
Definition Yd2 n:YbP:=(strlit "run_precompile",([top],n)).
Definition Ykkm C m R:=YeL C(known m sharp_rows)Yey 200 YL2 R.
Definition YhY R C P skip rs:option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Y7c then let m:=YbW P in option_map(N.add 139) (YwB C m(Ykkm C m R)rs)else None.
Local Opaque evaluate source_work Yi YoV sharp_rows Yey walk YbW YkVc known.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem Ykkn R C P skip rs n:List.Forall(Ya0 root start)P ->List.Forall(Ycf C root start)R ->YhY R C P skip rs=Some n ->forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->has_heap t/\room t<=room s/\ (k+C*room t<=n+C*room s \/(exists b j,List.In(w2n b)skip/\~YbH s t k/\YqT s t b j/\k<=139+j) \/YbH s t k).
Proof.
intros G Valid Q s t k At M Heap Run W;unfold YhY in Q.
destruct(YeB _ s t None YMz M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
destruct(List.forallb _ Y7c)eqn:All;[|discriminate Q];cbv zeta in Q.
destruct(YwB _ _ _ rs)as[m|]eqn:Most;[|discriminate Q];assert(En:n=139+m)by exact(eq_sym(f_equal(fun o=>match o with Some x=>x|None=>0 end)Q));clear Q;subst n.
destruct(classic(YbH s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(YlZ s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybj(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(Yg2 at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\resumes r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yj t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YEv YE 3 _ _ YKS(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yj t)<=room z);rewrite Same;exact(proj1(YeB _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YOs Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (Ykef b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
destruct(YC1 _ _ _ a Most Ia)as(x&X&L).
pose proof(Ykm root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(YiG root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(Ydr y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(YSS a _ Ha). }
unfold YGR in X.
destruct(walk_ok C _ Yey _ root start(Yh9 _ _ P G) (YiU _ _) (Ymm root start C _ _ 200 YL2(Yh9 _ _ P G) (YiU _ _)R Valid)200%nat dispatcher _ x entry X There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J)as[Paid Hz].
specialize(Low(Hz Rs));unfold owed in Paid;rewrite Rs in Paid;change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ C Low);lia.
Qed.
End Round.
End QGs.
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
Import Qb4 QaR Qe9 QU Qaz QbZ Qap QT QN QaO QdY Qfb Qpu QJB QHI Qik QJh QQ Qga Qc6 QcM Qxb QJ.
Import alist.
Open Scope N_scope.
Import QiX.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma at_grow s key sh f args q a b:mapped s ->has_heap s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+1<=room s) ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yd8 C en q b) ->Yd8 C s(DecCall key sh f args q) (YE(DecCall key sh f args q)+(a+(b-C))).
Proof.
intros M H P Ok Less Q r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeB _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaC YE body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd)as Lt.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaC YE q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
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
refine((fun Q=>_)(QdJk.alloc_takes _ z n v(M:mapped(set_locals _(dec_clock s)))H _ E)).
- destruct Q as[Q _];match type of Q with _<=room ?x=>change(room x)with(room s)in Q end;lia.
- unfold Ya;cbn;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(Yyb T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
  Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint grow fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YE p)) (grow fuel(setr x(range l e)l)q) |Seq a b=>plus(Some 1) (plus(flat_at l a) (grow fuel(behind a l)b)) |DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YE p)) (plus(call_part f args l) (match args with[e]=>if andb(Yd0 f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C) (flat_at(rdrop x l)q)else grow fuel(rdrop x l)q|_=>grow fuel(rdrop x l)q end))else None|_=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YvT root start f args out.
Hypothesis Xs:YBe root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(YkVa p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact R.
- destruct(YkVb a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(Ydr x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem grow_ok fuel:forall p l n(s:state 64 F),grow fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yd8 C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yd8 C s q m).
{ intros q m Qm Rq;destruct(YNG T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(Yz8 C s q m Ok M H B). }
destruct p;cbn[grow]in Q;try exact(Fl _ _ Q Re).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YI _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply YgJ in Q as(x0&y0& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with|-Yd8 C s(DecCall y sh f args ?q)_=>assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qb4.Ybr(set_locals ls(dec_clock s))body a); [intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L;exact(proj1(YGj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];assert(Pl:grow fuel(rdrop y l)q=Some b ->Yd8 C s(DecCall y sh f args q) (YE(DecCall y sh f args q)+(a+b))); [intro Qp;apply YkVY;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with Yd0 ?f _=_=>destruct(Ydr f alloc_name)as[->|];[|discriminate Nm]end.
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
+intros en Step Me He Oth;destruct(YNG T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(Yz8 C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QdME.
Module QIH.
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
Import QgV QN QT QQ QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QxM QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ QkI Qkw Qmh Qfb FrameIterationWork.
Import QBS.
Import QiX Qlx QdY QC2 Qga QcM.
Import words.
Import QDf QdME QdM8 QdJS Qik QdJH Qa6g Qa6p.
  Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YvT root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YBe root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(YbW Ye6)sharp_rows.
Definition curves:rows_fun:=known YDk YEr.
Definition digits:rows_fun:=least base_rows(known(fst QdJb.sharp_state) (snd QdJb.sharp_state)).
Local Abbreviation grown T p:=(grow round_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 round_rate s p n.
Proof.
intros H Q s Re M Hp;exact(grow_ok round_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) -> (forall s,reached root start p s ->mapped s ->has_heap s ->Yd8 round_rate s p n) ->Ycf round_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Ycf round_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479911.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127); (strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YbP:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YbP:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YdY(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_sha:YdY(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_ripemd:YdY(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_p256:YdY(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_g1:YdY(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_g2:YdY(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_pairs:YdY(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma check_modexp:YdY(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_cast_no_check(eq_refl true). Qed.
  Definition pre_new:N:=735866798490318.
Lemma new_computed:YdY(walk round_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_cast_no_check(eq_refl true). Qed.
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
Hypothesis Given:List.Forall(Ya0 root start)Ye6.
Lemma base_hold:holds root start base_rows.
Proof. exact(Yh9 root start Ye6 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YDk YEr YNn YOj)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F QdJb.sharp_state).
{ unfold QdJb.sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.Yas2 F)|constructor;[exact(QdJb.mod_row_fine F)|constructor]]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Ycf round_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Yel _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Yel _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Yel _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Yel _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Yel _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Yel _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Yel _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Yel _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Ycf round_rate root start)R ->walk round_rate base_rows no_loops R 200[]run_body=Some n ->Yby round_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok round_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
  Definition pairs_funded:Prop:=forall s,reached root start Yl1 s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yby round_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Yel _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(Yz8 round_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QIH.
Module QLA.
Import Qw5 QpM Q0s QbIN.
Import QDD FirstDirectRows QcJo QcNd QcNT QcJn QcK5 QcJk QZe.
Import QRY QcPM QcPb QcYf QGj Qqo QP8 QzF Qoa QcU QLu QIL QCI QPa QPO Qoz QBF QsL QU5 QE6 QuK Qi2 Qe4 QSV QvO Qzk QfR Qgb QvB QkC QBV Qtb QzD QBy QBW QCD Qj4 QbL QsC.
Import Qmk MessageFields QG5.
Import QIS QJk QuX QbZ QiP Q8V Qh8 QAx QuC QJ6 QjJ.
Import GasLimit.
Import pan_commonProps.
Import rich_list.
Import Qxw QAU QdL QJS QJT QI6 QJU QJG QIl QBb QBD Qzt QIh Qbt8 QbtC QcYg QcYi Qbrn Qos QjB QcYh QcYj Qsp Qbfw QTM QWC QcYr QcYs QgU Qbtf Qbta Qbg4 QcNy Qgv QcYq Qbu7 QcYk QcYl QcYp QnY QhP QcO QbSC QhZ QcOc Qp7 QcMw QsT Qjw QCW Qpy Qha.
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
Import Qiv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjl Qnd QgR Ql8 Qgx QjW.
Import BBCopy.
Import SourceSemantics.
Import BBPc Qso.
Import QgK QUh QW5 Qcnx Qtm Qbsw QB3 QXM QbuL Qbui Qbuo QRA QbFA QcLu QcM3 QbEx Qcr Q49 QcYw QcYy QcVa Qbc5 Qbc8 Qbc4 Qbue QbgF Qbu3 Q2E QcZ1 Qbud Qbc9 QcN9 Q8q Q5Y QcN6 QbcC QbuO QFV Qqh QUx QGM QcLf QcN5 QcNE Qsr QcZ7 Qbf8 QbuR QbuU QbuS QIV QDt QD4 QIQ QbM QbfP QbuW QcYu QW6 QbuZ QHh Qyp QbuT Qbua QHj QzY Qbub QbgP Qbg6 Qas Qy3 QcZ2 QcZ4 QcZ5 QcZ6 QcZ8 QcZ9 QcZA QcYv QcZB QcZ0 Qc5 QbN QoS Qjs Qio Qfo QlF Qvt Qy2 QgI Q4N QGr QeO Qb5 Qgp QbSX QlR Qhn Qep QzC QcI Qem QlQ QVQ QaP Qbs QbJ Qcp QDC Qkt QPj QjT Qcm QRI Qwf Qdu Qkj Qfs Qwi Qa6 Qhw Qub QbW Qd5 Qa3 Qard QgV QmJ Qpg QfG QaH Qa4 Qb6 Qap Qaz QaR Qao.
Import FrameIterationWork Qkr Qbd.
Import Qbq QqC Qcu QbT Qeg Q0J QbCU QbCY QbCX Q9c QbCP QdS QbCe QbK Qo3 QAt Qc7 QaS.
Import ProtectedGlobal.
Import QaX QaT Qaw Qam Qaj Qhf QaJ Qar QbY Qau Qfw Qa8 Qbb Qgz Qf3 QbZ2 QbsE Qbvd Qbvb QbZ1 Qbl5 QbYJ Qbi9 QbiB QdA QZ QT Qan QaF QaG QbE QaM QQ Qbz Qac Qai QJ.
Import Qab QY QN SiteTracker QcL7 Qzy QbEy.
Import Qah QG Qaa QAa Q5t Qx2 Qx4 QxS QhM Qex QbTA QuV Qgk Q59 Qd0A Qbrr Qbrs Qcny QcYz QFX QEo QHk QHt QHu QHw QHs QHv QIX QKx QsU.
Import QsU.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition deep_round {F}(x y:state 64 F)n:=(YkgA(dec_clock x)y/\exists m,Ye5 y m/\m+98<=n) \/ (exists m l,frames x l/\frames y(Datatypes.S l) /\Ye5 y m/\m+196<=n) \/YJt x.
Definition from_deep {F}(s:state 64 F)ev:=N.min 196(Ybn s ev 64).
Definition less196 {F}(s:state 64 F)ev:=set_memory(fun a=>if w2n a=?w2n(ev+n2w 64)%w then panSem.Word(n2w(Ybn s ev 64-from_deep s ev))else if w2n a=?w2n(ev+n2w 192)%w then panSem.Word(n2w(Ybn s ev 192-(196-from_deep s ev)))else memory s a)s.
Lemma Ykko {F}(s:state 64 F)ev:YH ev ->196<=spendable s ev ->spendable(less196 s ev)ev+196=spendable s ev.
Proof.
intros Fr Pos.
pose proof(YkgE s ev 64)as B1;pose proof(YkgE s ev 192)as B2.
assert(A:Ybn(less196 s ev)ev 64=Ybn s ev 64-from_deep s ev).
{ unfold Ybn at 1,Yl,less196;cbn[memory set_memory];rewrite N.eqb_refl,w2n_n2w;apply N.mod_small;lia. }
assert(B:Ybn(less196 s ev)ev 192=Ybn s ev 192-(196-from_deep s ev)).
{ unfold Ybn at 1,Yl,less196;cbn[memory set_memory].
rewrite(proj2(N.eqb_neq _ _)(slot_apart ev 192 64 Fr ltac:(lia)ltac:(lia)ltac:(lia))),N.eqb_refl,w2n_n2w;apply N.mod_small;lia. }
unfold spendable in*;rewrite A,B;unfold from_deep in*;lia.
Qed.
Lemma Ykkp {F}(s x:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (Yei(less196 s ev)x ev rec<->Yei s x ev rec).
Proof.
intros Fr Gap.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall a,YOH ev rec a ->memory(less196 s ev)a=memory s a).
{ intros a(Hit&_);unfold less196;cbn[memory set_memory].
assert(Ne:forall i,i=64 \/i=192 ->a<>(ev+n2w i)%w)by(intros i I;apply YUR;[exact(Ydz6 ev rec a Gap Hit)|exact Top|destruct I as[->| ->];lia]).
destruct(w2n a=?w2n(ev+n2w 64)%w)eqn:Q;[apply N.eqb_eq in Q;exfalso;apply(Ne 64(or_introl eq_refl));apply(proj1(w2n_11 _ _));exact Q|].
destruct(w2n a=?w2n(ev+n2w 192)%w)eqn:R;[apply N.eqb_eq in R;exfalso;apply(Ne 192(or_intror eq_refl));apply(proj1(w2n_11 _ _));exact R|reflexivity]. }
split;intros H a Hit;[rewrite<-(Same a Hit)|rewrite(Same a Hit)];exact(H a Hit).
Qed.
Definition deep_launch {F}(a:state 64 F)ev rec z:=196<=spendable a ev/\Yms(less196 a ev)z ev rec.
Definition deep_result {F}(s t:state 64 F)ev rec:Prop:=Yei s t ev rec/\YdK t ev/\ ((YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev+100<=spendable s ev) \/exists child fresh kind msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yjk t fresh ev rec kind msg/\YdK t child/\ spendable t ev+spendable t child+198<=spendable s ev).
Theorem deep_launch_credit {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:nested_frames origin stack((ev,rec)::tail) ->YaH s ev rec tail ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->YH child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->kind<>n2w 0 ->Yjk t fresh ev rec kind msg ->YdK t ev ->YdK t child ->Yei s t ev rec ->Ygv s ev rec=1 ->spendable t ev+spendable t child+198<=spendable s ev ->YDy s base n ->YCn t base/\(exists next,Ye5 t next/\next+196<=n) /\exists l,frames s l/\frames t(Datatypes.S l).
Proof.
intros Nest(Es&Rs&Spill)Et Rt Frame Room Below NZ Link Parent Child Obs On Drop(Input&e&r&A&C&Al&Ch&Kind).
unfold YF in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as<-;rewrite Rs in C;injection C as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- destruct(YgBZ s t base ev rec Gap Ch Kind Obs)as(Old&Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _(proj1(proj2 Link))Parent Old).
unfold Yl;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:YWN tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaL _ _ _ Old)as(G&_);exact(YbUT parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yg1 t tail=Yg1 s tail).
{ apply(Y6T s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yqs s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yg1 s((ev,rec)::tail)).
{ apply(YE5 s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
split.
+exists(Yg1 t((child,fresh)::(ev,rec)::tail));split;[exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8|].
rewrite N.
change(spendable t child+1+Ygv t child fresh+ (spendable t ev+1+Ygv t ev rec+Yg1 t tail)+196<=spendable s ev+1+Ygv s ev rec+Yg1 s tail).
assert(Bit:forall f q,Ygv t f q<=1)by(intros;unfold Ygv;destruct(_&&_)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
+exists(List.length((ev,rec)::tail));split.
*exists ev,rec,((ev,rec)::tail);auto 8.
*exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
Qed.
Lemma Ykkq {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->196<=spendable s ev ->Yms(less196 s ev)t ev rec ->deep_result s t ev rec.
Proof.
intros Fr Gap Pos(Obs&Len&Cases);pose proof(Ykko s ev Fr Pos)as Eq.
split;[exact(proj1(Ykkp s t ev rec Fr Gap)Obs)|split;[exact Len|]].
destruct Cases as[(A&B&C)|(child&fresh&kind&msg&A&B&C&D&E&G&H&I&J)].
- left;split;[exact A|split;[exact B|lia]].
- right;exists child,fresh,kind,msg.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H(conj I _))))))));lia.
Qed.
Theorem deep_launch_level input ctxt s0 k(byte:word 8)(x y:S)credit j pc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n byte<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in eval en Yaq=Some(ValWord(w2w byte)) ->YbZ start x ->YZ x ->Yln x ->reached QG.entry_call start Yb8 x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Ye5 x credit ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j -> (forall u ev rec,reached QG.entry_call start Yz en ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->mapped en ->YaB x ev rec ->Yid en ev rec ->Yae en ev ->YH ev ->w2n rec+104<=w2n ev -> (forall z rv,evaluate(dispatcher,YaY en(w2w byte))=(Some(panSem.Return rv),z) ->deep_launch en ev rec z) /\ (forall z exn,evaluate(dispatcher,YaY en(w2w byte))=(Some(Exception(strlit "EvmErr")exn),z) ->YjUt en u ev rec)) ->forall e,Ys0(dec_clock x)y e ->YQL e ->YQZ e=false ->YQB e=false ->deep_round x y credit.
Proof.
intros D start NR Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e Event _ _ _.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(proj1(Y0r _ _)Pot)as(d&Input).
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(Ykm _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlZ(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Ykm _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya8 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yid en ev rec).
{ refine(Yry x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(N.lt_ge_cases(spendable x ev)100)as[Poor|Rich].
{ right;right;exists ev,rec;split;[exact Aligned|split;[exact Fr|split;[exact Gap|exact Poor]]]. }
assert(Em:empty_word x)by exact(YeV input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yee x en ev eq_refl Buf)Fr Gap)as(Success&Failure).
destruct(YDa(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Chain:YaH(dec_clock x)ev rec tail)by exact(conj E(conj R(QhM.YhF x(dec_clock x)ev rec _ eq_refl Spill))).
assert(Stay:YjUt en(Yj y)ev rec ->spendable y ev+100<=spendable(dec_clock x)ev ->deep_round x y credit).
{ intros(Obs&_&Et&Rt&_)Debit;left;split.
2:{ assert(Bit:Ygv y ev rec<=1)by(unfold Ygv;destruct(_&&_)%bool;lia).
destruct(Ykfh(dec_clock x)y ev rec tail origin stack credit 100 Nest Chain Et Rt Obs ltac:(change(spendable y ev+1+Ygv y ev rec+100<=spendable(dec_clock x)ev+1+Ygv(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia) (YK9 x(dec_clock x)credit eq_refl eq_refl Pot))as(m&Pm&Le);exists m;split;[exact Pm|lia]. }
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
exact(conj Et(conj Rt Obs)). }
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YCq(dec_clock x)y j q(proj1 Mx)Run W Event).
- pose proof Event as(p1&z&rv&P1&F1&_&Body&Ez).
pose proof(YgW(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
destruct(Success z rv Body)as(Rich2&Res);change(Yms(less196 en ev)(Yj z)ev rec)in Res;rewrite<-Ez in Res.
destruct(Ykkq en(Yj y)ev rec Fr Gap Rich2 Res)as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
+apply Stay;[refine(conj Obs(conj Len(conj Et(conj Rt _))));change(spendable(Yj y)ev<=spendable en ev);lia|exact Pay].
+right;left;destruct Meter as(base&c&Mt&_).
assert(c=credit)as ->by(exact(YE5 x c credit(proj1 Mt)Pot)).
destruct(proj2(deep_launch_credit x y ev rec tail origin stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Mt))as((m&Pm&Le) &n0&Fx&Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
- pose proof Event as(p1&z&exn&P1&F1&_&Body&_).
pose proof(YgW(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
pose proof(Failure z exn Body)as Put;change(YjUt en(Yj u)ev rec)in Put.
assert(End':Yj u=Yj y)by(rewrite End;reflexivity);rewrite End' in Put.
destruct Put as(Ob&Al2&Et&Rt&Sp);apply Stay;[exact(conj Ob(conj Al2(conj Et(conj Rt Sp))))|].
destruct(YfSv(dec_clock x)y(opcode_failed byte q h)j ev rec Mx Em Fr Gap Et Rt Run W Event NC)as[Keep0|Burn].
+exfalso;destruct Keep0 as(p2&u2&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfSy(Ybj(YaX(dec_clock x))pc)_ byte(proj1 Mx)Raise)as Revert.
exact(NR Revert).
+rewrite Burn;exact Rich.
Qed.
Definition range_deep_on(start:S)lower(Kind:S->S->N->Prop):=forall head x y,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->YbZ start x ->YZ x ->Yln x ->forall credit,Ye5 x credit ->forall j,source_work YE YR(dec_clock x)=Some j ->Kind(dec_clock x)y j ->forall e,Ys0(dec_clock x)y e ->YQL e ->YQZ e=false ->YQB e=false ->deep_round x y credit.
Definition dispatch_deep {F}(a u:state 64 F)op ev rec:Prop:= (forall z rv,evaluate(dispatcher,YaY a(n2w op))=(Some(panSem.Return rv),z) ->deep_launch a ev rec z) /\ (forall z exn,evaluate(dispatcher,YaY a(n2w op))=(Some(Exception(strlit "EvmErr")exn),z) ->YjUt a u ev rec).
Lemma deep_dispatch_intro {F}(a u:state 64 F)op ev rec:List.In op[240;241;242;244;245;250] ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->deep_launch a ev rec y) -> (forall h y exn,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Yr0 a y ev rec) ->evaluate(Yz,a)=(None,u) ->dispatch_deep a u op ev rec.
Proof.
intros Kind Fe M Fr Gap Good Bad Call;split.
- refine(YjUz op a u _ Kind Fe M _ Good Call).
intros x z Same(Pos&Res);split;[exact Pos|change(Yms(less196 a ev)(Yj z)ev rec);rewrite Same;exact Res].
- exact(YjUy op a u ev rec Kind Fe M Fr Gap Bad Call).
Qed.
Definition deep_ready_at lower byte(a:S)ev rec:=forall u,evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yae a ev ->YZ a ->YdK a ev ->dispatch_deep a u byte ev rec.
Theorem range_deep_level input ctxt s0 k lower byte:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in byte<>253 ->List.In byte YfS ->dispatch_ready byte(deep_ready_at lower byte)start lower ->range_deep_on start lower(Ywi byte).
Proof.
intros D start NR Writer Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Loop.
refine(deep_launch_level input ctxt s0 k b x y credit j pc D ltac:(rewrite Byte;exact NR)Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(YUA input ctxt s0 k lower byte _ D Writer Ready head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
rewrite<-Byte in Fields.
exact(Fields u Call ltac:(lia)Buf Arena(proj2 Al)).
Qed.
Theorem deep_creation_outcome input ctxt s0 k lower(s d result h t:S)second r ev rec bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->Yj h=Yj s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,d)=(None,result) ->lower<=clock result ->YaK(w2n YG)(globals d) ->YaB s ev rec ->Yq7 r ->YH ev ->w2n rec+104<=w2n ev ->YmP s ev rec s -> (second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->Yidl(less196 s ev)h t second ev rec r ->evaluate(creation_body second,h)=(r,t) ->forall ret,r=Some(panSem.Return ret) ->deep_launch s ev rec t.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run res0 Er.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Dispatch Via))as M.
destruct(YRt h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target YjF[] (creation_body second)=Some(YDm second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yhc _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(YAD _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+discriminate Er.
- destruct(YAD _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YF h ev)by(change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(QbuL.creation_charge_site h u second ev M Fr Path Act)as(next&AfterCharge&Early&Visit&V&Pay).
pose proof(YhCD s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w 2701131776).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M0 Base ltac:(vm_compute;reflexivity)Dispatch)as Scratch.
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:YhCR s h second ev rec).
{ destruct second;[exact(YhCS start s h ev rec M0 AtH Fr Gap)|].
refine(Yidi start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(YiVE input ctxt s0 k lower d result h o ev rec YjF(Yh guestFn_op_create)node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix& (Idx&Target) &_).
exact(Yi62 start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret(proj1 M0)AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(Yidk start s d h u next pre second ev rec M0 AtH ScratchH(proj1(path_mapped _ _ _ _ M0 Dispatch))Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yj h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Pos:196<=spendable s ev)by lia.
pose proof(Ykko s ev Fr Pos)as Less.
assert(Budget:spendable pre ev+2<=spendable(less196 s ev)ev)by lia.
split;[exact Pos|].
pose proof(Tail pre u ls rt mid Exec Eq Path Entry At Out(proj2(Ykkp s pre ev rec Fr Gap)Seen)Len Budget)as Res.
rewrite Er in Res;exact Res.
Qed.
Lemma range_creation_deep input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YA5 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->YdK a ev ->Yidn a(w2n op)ev rec ->YjTf(less196 a ev)a(w2n op)ev rec ->dispatch_deep a u(w2n op)ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail Strict.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQC input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIZ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9Q a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Ypc bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Alloc:YaK(w2n YG)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:YcC bs tx msg fence first a ev)by exact(YfA bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Good:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yj e=Yj a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->Yq7 r ->forall ret,r=Some(panSem.Return ret) ->deep_launch a ev rec t).
{ intros e t r Handler Ea Eval Flow ret Er.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfG d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiEA input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(deep_creation_outcome input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Strict d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval ret Er).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
assert(Bad:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yj e=Yj a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->Yq7 r ->YWr a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfG d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiEA input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(Yidm input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(deep_dispatch_intro a u(w2n op)ev rec Kind _(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- rewrite Fetch;reflexivity.
- intros h z r Hit H Eval;exact(Good h z _ Hit H Eval(or_introl(ex_intro _ r eq_refl))r eq_refl).
- intros h z r Hit H Eval;exact(Bad h z _ Hit H Eval(or_intror(ex_intro _ r eq_refl))).
Qed.
Theorem range_creation_deeply input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yna start lower ->YA5 start lower ->forall byte,(byte=240 \/byte=245) ->range_deep_on start lower(Ywi byte).
Proof.
intros D start U P Warm Creates byte Which.
apply(range_deep_level input ctxt s0 k lower byte D ltac:(destruct Which as[->| ->];discriminate)).
{ unfold YfS;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap u' Body' Low Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same in*;rewrite<-E.
refine(range_creation_deep input ctxt s0 k lower D U P Warm Creates head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len _ _).
1:exact(Yidr input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Gap(Yidv a ev rec Gap(Yidx input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(Yie0 a ev rec Fr Gap(Yie4 input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(Yie6 input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap(Yie8 a ev rec Gap(Yie9 input ctxt s0 k a u lower ev rec D Site U P Body Low Fr Gap)))))))).
exact(YjTh input ctxt s0 k lower(less196 a ev)a u(w2n op)ev rec D U P Site Body Low Gap(YjTk(less196 a ev)a ev rec Gap(YjTm input ctxt s0 k lower(less196 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTo(less196 a ev)a ev rec Fr Gap(YjTq input ctxt s0 k lower(less196 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTs input ctxt s0 k lower(less196 a ev)a u ev rec D U P Site Body Low Fr Gap(YjTu(less196 a ev)a ev rec Gap(YjTw input ctxt s0 k(less196 a ev)a u lower ev rec D Site U P Body Low Fr Gap)))))))).
Qed.
Theorem created_level input ctxt s0 k cut(x y:S)n pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWA start cut ->reached QG.entry_call start Yb8 x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<clock y ->YbZ start x ->YZ x ->Yln x ->Ye5 x n ->forall j,source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j -> (w2n b=240 \/w2n b=245) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->deep_round x y n.
Proof.
intros D start(Layout&U&P&Warm&Light&Paid&Made&Clean&Wide&Above&Flags)At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
assert(C:panSem.code(dec_clock x)=Yi)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(YL3 start x(proj1 M)At)as(head&Top&Past).
destruct(Yap1(dec_clock x)y j C Run W)as(e&Event&_&_).
assert(In:List.In(w2n b)Yg4V)by(rewrite funded_residual_bytes_checked;cbn[List.In];destruct Which as[->| ->];auto 40).
assert(N82:w2n b<>82)by(destruct Which as[->| ->];discriminate).
assert(N83:w2n b<>83)by(destruct Which as[->| ->];discriminate).
assert(NR:w2n b<>253)by(destruct Which as[->| ->];discriminate).
pose proof(YjWD(dec_clock x)y e b pc j C Run W NC Event Pc Fetch)as Kind.
destruct(YjWC b In N82 N83 e Kind)as(Need&Push&Imm).
destruct(classic(YsF(dec_clock x)b \/Yss(dec_clock x)b))as[Short|Long].
- assert(Stay:YkgA(dec_clock x)y)by(apply YkgB;exact(Ykfy input ctxt s0 k b x y n j pc D In Short Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm)).
assert(Rule:charged_call start x y pc b).
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Case':YsF en b \/Yss en b)by exact Short.
destruct(YgEI en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
exact(YjUa en z ev rec b rv In Case' Me Fr(proj1(proj1 Al))Body). }
destruct(charged_round input ctxt s0 k b x y n j pc D NR Pc Fetch Bank Meter At On Run Pot W NC Rule)as[(m&Pm&Le)|Poor]; [left;split;[exact Stay|exists m;split;[exact Pm|lia]]|right;right;exact Poor].
- refine(range_creation_deeply input ctxt s0 k(cut+1)D U P Warm Made _ Which head x y Top Past On Run Next Time Bank Arena Meter n Pot j W _ e Event Need Push Imm).
split;[exact NC|exists pc,b;split;[reflexivity|split;[exact Pc|split;[exact Fetch|split;intro H;apply Long;[left;exact H|right;exact H]]]]].
Qed.
End QLA.
Module QoG.
Import Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab QJ6.
Import QjJ SiteTracker.
Import Basic.
Import Qaw Qe4 Qfy QvS Qy4 QwR Qev.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB3 Qxw Qgx Qjl QT Qkt Qwf QaF Qex Qa4 Qam Qah QaP QAU Qos QQ QdL QHs QHw QJS QJT QI6 QDj QHk QHt QEo QJU QJG QIl QHu QBb QBD Qgk Qac Qzt QgU Qem.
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
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAJ QCn QgV Qic Qfa QcO Qpy QsT QAm QkT QN QFX QGr QIh QI3 Qx3 Qf3 Qhb QaH Qap Qaz.
Import QJ Qbd QfD QbT FrameIterationWork Qcp QlQ.
Import QI8 QaR QzC Qgf QcK QcL Qdk QeT Qxi Qci Qvt QqC QFQ Qar Qa3 QHv QIX QKx Qkw Qaq QH3 Qbc QtO Qdu QfM Qc6 QcM QfH QKu QLA Qua QpY Qmh Qto QsU QtU.
Import Qto QsU QtU.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition plain_calls f:=Yt5 f||arithmetic_reader 8 f.
Definition create_early:=Eval vm_compute in match before Yqd 100 early_table plain_calls[] (Yh guestFn_op_create)with Some n=>n|None=>0 end.
Definition create2_early:=Eval vm_compute in match before Yqd 100 early_table plain_calls[] (Yh guestFn_op_create2)with Some n=>n|None=>0 end.
Lemma create_early_checked:before Yqd 100 early_table plain_calls[] (Yh guestFn_op_create)=Some create_early.
Proof. vm_compute;reflexivity. Qed.
Lemma create2_early_checked:before Yqd 100 early_table plain_calls[] (Yh guestFn_op_create2)=Some create2_early.
Proof. vm_compute;reflexivity. Qed.
Theorem poor_opening {F} fn(h t:state 64 F)ev rec n r k:mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yid h ev rec ->spendable h ev<100 ->before Yqd 100 early_table plain_calls[] (Yh fn)=Some n ->evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh fn)h=Some k ->k<=n.
Proof.
intros M Fr Gap Live Poor Quote Run Nt Paid.
assert(Sites:forall o site f args,plain_calls f=true ->YN site f args ->YhW(Yh fn)h(YH4 h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold plain_calls in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- refine(YjUO _ h ev rec M Fr Gap o site f args _ Here).
unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjUP _ h ev rec M o site f args Ch Here). }
refine(Ykfb Yqd 100 early_table plain_calls(Yh fn)h ev(YH4 h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h) (conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(Y6e h ev rec o x y Eq).
- intros o x W;exact(YjUL h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.QfM.YdgS(Yh fn)h(YH4 h ev rec o)(Y6e h ev rec o)(proj1 M)plain_calls(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
Definition create_cheap:=Eval vm_compute in N.max(YP1 240+(4+create_early)) (YP1 245+(4+create2_early)).
Lemma create_route_steps:Yge(n2w 240:word 64)dispatcher=Some(YP1 240,Some(Ykk(strlit "op_create"))).
Proof. vm_compute;reflexivity. Qed.
Lemma create2_route_steps:Yge(n2w 245:word 64)dispatcher=Some(YP1 245,Some(Ykk(strlit "op_create2"))).
Proof. vm_compute;reflexivity. Qed.
Lemma create_steps_bound:YP1 240+(4+create_early)<=create_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma create2_steps_bound:YP1 245+(4+create2_early)<=create_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_create_round input ctxt s0 k(x y:S)i j pc(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR x ->evaluate(YR,x)=(None,y) ->source_work YE YR x=Some i ->~YbH x y i -> (w2n b=240 \/w2n b=245) ->eval x(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX x)pc in eval en Yaq=Some(ValWord(w2w b)) ->source_work YE dispatcher(YaY en(w2w b))=Some j ->YJt x ->j<=create_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev&rec&Al&Fr&Gap&Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykm _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YlZ x y i(proj1 Mx)Run W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Yaoz x y i(proj1 Mx)Run W)as[Clean|(p&b' &z&j2&P1&F1&J2&Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as<-.
pose proof(YgW x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Ran:exists r,evaluate(dispatcher,YaY en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv&E&_)|(exn&h&E&_)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r&Ran&Nt).
assert(One:forall v f body n,w2n b=v ->Yge(n2w v:word 64)dispatcher=Some(YP1 v,Some(Ykk f)) ->FLOOKUP Yi f=Some([],(Yh body,One)) ->before Yqd 100 early_table plain_calls[] (Yh body)=Some n ->j<=YP1 v+(4+n)).
{ intros v f body n Byte Route Fn Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in*.
pose proof(YPO _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY en(n2w v))))in*.
pose proof(YlD _ _ _ Route(YaY en(n2w v))eq_refl)as(_&Eq&Price).
rewrite Eq in Ran.
destruct(YaC YE(Ykk f)(YaY en(n2w v)))as(l&L);rewrite L,J in Price.
assert(j=YP1 v+l)by exact(Yked _ _ Price);subst j.
destruct(Ykeg f _ _ z r l(Me:mapped(YaY en(n2w v)))Fn Ran Nt L)as(r' &u' &h' &E' &Nt' &H' &Le).
pose proof(poor_opening body h u' ev rec n r' h' (Me:mapped h)Fr Gap(Yry x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
destruct In as[H|H].
- refine(N.le_trans _ _ _(One 240 _ _ _ H create_route_steps _ create_early_checked)create_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 245 _ _ _ H create2_route_steps _ create2_early_checked)create2_steps_bound).
vm_compute;reflexivity.
Qed.
  Definition YIL root(start:S)rate cheap:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->room t<=room s/\ (k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245] /\~YbH s t k/\YqT s t b j/\k<=139+j) \/YbH s t k).
Theorem Ykkr input ctxt s0 k rate cheap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWQ(set_clock(k+3)s0)1 ->YUU QG.entry_call start ->YIL QG.entry_call start rate cheap ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->ledger_rounds QG.entry_call start Ykge 98 cheap rate.
Proof.
intros D start Prem Pay Split Cs Cc s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&Pot' &Fs& ->);pose proof(YE5 s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(Y8n 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply Y8m).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YK2;[exact Run|discriminate]).
assert(On:Yan Yar x=true)by(apply YLU;[exact Act|lia]).
assert(On':Yan Yar y=true)by(apply YLU;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yb8 x)by(rewrite Up;exact(Y6s 3 _ _ _ _ At)).
destruct(YL3 _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjWR _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YJe s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YJe y t i eq_refl eq_refl)).
destruct(YaC YE YR(dec_clock x))as(j2&W2).
destruct(classic(YbH(dec_clock x)y j2))as[Clean|NC2].
{ destruct(Ykgg input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(Ywa x _ _ Fx Fa)as ->.
exists(m+98*N.of_nat l');split;[exists m,l';exact(conj Pm(conj(Back _ Fb)eq_refl))|].
right;lia. }
assert(NC:~YbH(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(Ykgh 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Arena:YZ x).
{ destruct Drops as(_&U&P&_).
exact(Ymi(set_clock(k+3)s0)x Yb8(1+1)Mu(Qaw.Yac _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YGe;exact Pc|].
rewrite Dx;change(Ybj(YaX(more 3(dec_clock s)))pc)with(more 3(Ybj(YaX(dec_clock s))pc));rewrite YGe;exact Fetch. }
pose proof(Ykgd input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Ylo 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Ykge t p' /\p'<=c+98*N.of_nat l).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+98*N.of_nat l);split;[exists m,l;exact(conj Pm(conj(Back _(YgS _ x y l Bank Stay Fx))eq_refl))|lia].
- pose proof(Ywa x _ _ Fx Fa)as<-.
exists(m2+98*N.of_nat(Datatypes.S l));split;[exists m2,(Datatypes.S l);exact(conj(YiF 3 t m2 Pm2)(conj(Back _ Fb)eq_refl))|lia]. }
assert(Cheap:j<=cheap ->exists p',Ykge t p' /\((p'<=c+98*N.of_nat l/\j+rate*room t<=cheap+rate*room s) \/p'+98<=c+98*N.of_nat l)).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[| |contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[84;85] \/(w2n b=240 \/w2n b=245))by(cbn[List.In]in In|- *;destruct In as[H|[H|[H|[H|[]]]]];symmetry in H;auto 6).
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
destruct Which as[In2|Which].
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+98*N.of_nat l);split;[exists m3,l;exact(conj Pm3(conj(Back _(YgS _ x y l Bank Stay Fx))eq_refl))|right;lia].
+exfalso;pose proof(YgW(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yoq in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Ylo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+98*N.of_nat l);split;[exists m3,l;exact(conj(YiF 3 t m3 Pm3)(conj(Back _(YgS _ x y l Bank Stay Fx))eq_refl))|right;lia].
+pose proof(Ywa x _ _ Fx Fa)as<-.
exists(m3+98*N.of_nat(Datatypes.S l));split;[exists m3,(Datatypes.S l);exact(conj(YiF 3 t m3 Pm3)(conj(Back _ Fb)eq_refl))|right;lia].
+apply Cheap.
assert(Poor':YJt(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Yry x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
Qed.
  Theorem Ykks rate cheap dear:139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>YIL QG.entry_call(set_clock k s0)rate cheap) ->Yjy YR dear ->Yx9 rate(Yh guestFn_run_frames) (ledger_total 98 cheap dear YEc(YEc+98)).
Proof.
intros Cs Cc Split Dear.
refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Split)(Yad _ _(Yad _ _ Dear Ykgi) (Yad _ _ Ycw(Ykfs _ 3(Yad _ _ Ycw YeF)))))).
intros input ctxt s0 k((D&Rounds) & (Row&Fund) &Facts&Late&Meter&_).
unfold start_setup in D;unfold YeT in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(Ykfr input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ Ykge 98 cheap dear rate ltac:(lia)Pay(Ykkr input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc) (Yr3 rate _ _ YR dear YMz Row)_ _ _ Fund).
intros s t q Me G;exact(Ykgf s t q Me G).
Qed.
Theorem Ykkt:YjS Ye6 ->covered_starts(fun _ _ s0 k=>YIL QG.entry_call(set_clock k s0)round_rate YkfS).
Proof.
intro G;refine(Ybk _ _ _ G);intros input ctxt s0 k H s t j At M Heap E W.
exact(proj2(YkfU YR s(H s At)s t j(reached_root _ _)M Heap E W)).
Qed.
Definition Ykku:=Eval vm_compute in ledger_total 98 YkfS YkfL YEc(YEc+98).
Theorem Ykkv:YjS Ye6 ->Yx9 round_rate(Yh guestFn_run_frames)Ykku.
Proof.
intro G;change Ykku with(ledger_total 98 YkfS YkfL YEc(YEc+98)).
refine(Ykks round_rate YkfS YkfL _ _(Ykkt G) (Ykgr G));vm_compute;discriminate.
Qed.
End QoG.
Module QtB.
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
Import QG QgV QN QT QJ QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import QcK Qgf Qll QzV QaR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzZ QBk QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QAB QBu QBd QBh.
Import QyQ QkI Qkw Qmh Qfb FrameIterationWork.
Import QBS.
Import QiX QdY QC2 Qga QcM.
Import words.
Import QDf.
Import QGs.
Definition Ykkw n:=YhY[Yd2 n]round_rate Ye6[84;85;240;245]paid_ranges.
Import QIH QcK.
Local Opaque Yi.
Lemma pre_entry {F} root(start:state 64 F)n:Yby round_rate root start run_body n ->Ycf round_rate root start(Yd2 n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QxI.run_decl)). subst body.
exact(P s R M H).
Qed.
Local Opaque YhY YbW walk.
Definition Ykkx:N:=10941966071885925.
Lemma funded_check:YdY(Ykkw pre_new)Ykkx=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition all_pairs:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YR s ->pairs_funded YR s).
End QtB.
Module QvP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaj Qaf Qaq QT QN QJ QaM Qbo Qcx Qkp SiteTracker Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Through.
Context {F:Type}(mark:prog 64->bool)(named allow:funname->bool).
Hypothesis closed:forallb(YaF mark allow)(functions guestAst)=true.
Local Abbreviation ok:=(excludes_site mark(fun f=>named f||allow f)).
Lemma Ykky(p:prog 64)(s:state 64 F)q u:ok p=true ->lchild p s q u ->ok q=true.
Proof.
intros O L;destruct L;cbn[excludes_site]in O;repeat rewrite andb_true_iff in O;try tauto.
- destruct(negb(bool_decide(w=n2w 0)));tauto.
- cbn[excludes_site];repeat rewrite andb_true_iff;tauto.
Qed.
Theorem YjR(root:prog 64)(s:state 64 F)q u:code s=Yi ->ok root=true ->reached root s q u ->mark q=true ->exists f c x args b ls rt,named f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u.
Proof.
intros C O R Q.
assert(I:(lreach root s q u/\ok q=true) \/(excludes_site mark allow q=true/\code u=Yi) \/exists f c x args b ls rt,named f=true/\lreach root s c x/\YN c f args/\QJ.entry_call x f args b ls rt/\ reached b(set_locals ls(dec_clock x))q u).
{ clear Q;induction R as[|p v q u R IH Edge];[left;split;[apply lr0|exact O]|].
destruct IH as[(L&K)|[(X&Cv)|(f&c&x&args&b&ls&rt&N&Lc&Here&En&In)]].
- destruct(YdMv _ _ _ _ Edge)as[Down|(f&args&ls&rt&Here&En& ->)].
+left;exact(conj(lrs _ _ _ _ _ _ L Down)(Ykky _ _ _ _ K Down)).
+pose proof(Ydb _ _ _ _ C L)as Cv.
assert(A:named f||allow f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site]in K;apply andb_true_iff in K as[_ K].
- destruct o as[[? [[? [? ?]]|]]|];try(apply andb_true_iff in K as[K _]);exact K.
- apply andb_true_iff in K as[K _];exact K. }
destruct(named f)eqn:N.
*right;right;exists f,p,v,args,q,ls,rt;repeat split;try assumption;apply reached_root.
*right;left;split;[exact(YeP mark allow closed v f args q ls rt Cv En A)|exact Cv].
- right;left;split.
+exact(YAN mark allow closed p v q u Cv Edge X).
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
Lemma YZL(p:prog 64):free p=true ->site p=false.
Proof. destruct p;cbn[excludes_site];rewrite andb_true_iff,negb_true_iff;tauto. Qed.
Lemma YZM(p:prog 64)(s:state 64 F)q u:free p=true ->lreach p s q u ->free q=true.
Proof.
intros O L;induction L as[|a v q u L IH Down];[exact O|].
destruct Down;cbn[excludes_site]in IH;repeat rewrite andb_true_iff in IH;try tauto.
- destruct(negb(bool_decide(w=n2w 0)));tauto.
- cbn[excludes_site];repeat rewrite andb_true_iff;tauto.
Qed.
Lemma YZI(p:prog 64)(s:state 64 F)q u:lreach p s q u ->(q=p/\u=s) \/exists a v,lchild p s a v/\lreach a v q u.
Proof.
induction 1 as[|a v q u L IH Down];[left;auto|].
destruct IH as[(-> & ->)|(b&w&E&Later)];right.
- exists q,u;split;[exact Down|apply lr0].
- exists b,w;split;[exact E|exact(lrs _ _ _ _ _ _ Later Down)].
Qed.
Theorem Ykkz(p target:prog 64):prefix_target cut[]p=Some target ->free(before_mark cut p)=true ->forall(s:state 64 F)q u,site q=true ->lreach p s q u ->exists v,caller_path cut target v p s/\lreach target v q u.
Proof.
induction p;intros T O st q u Q L;cbn[prefix_target]in T;match type of T with context[if cut ?x then _ else _]=>destruct(cut x)eqn:Cut end;try solve[injection T as<-;exists st;split;[apply at_mark;exact Cut|exact L]];try discriminate T;cbn[before_mark]in O;rewrite Cut in O;cbn[excludes_site]in O;repeat rewrite andb_true_iff in O;rewrite negb_true_iff in O;destruct(YZI _ _ _ _ L)as[(-> &_)|(a&v&E&Later)].
- rewrite(head_dec _ _ _ _ p)in O;destruct O;congruence.
- inversion E;subst;cbn in T.
match goal with H:eval st _=Some _|-_=>pose proof H as Ev end.
destruct(IHp T(proj2 O)_ _ _ Q Later)as(w&Path&In).
exists w;split;[eapply after_dec;eauto|exact In].
- rewrite(head_seq _ _ p2)in O;destruct O as(O&_);congruence.
- destruct(_&&_)%bool in T;[|discriminate T];destruct O as(_&O1&O2).
inversion E;subst.
+exfalso;pose proof(YZL _(YZM _ _ _ _ O1 Later));congruence.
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
intros T O Q L;destruct(Ykkz p target T O s q u Q L)as(v&Path&In).
destruct(YfM _ _ _ _ _ Path)as(pre&Run&Same).
exists v,pre;exact(conj In(conj Path(conj(cut_path_reaches _ _ _ _ _ Path)(conj Run Same)))).
Qed.
End Cut.
  Definition Ylk(names:list funname)(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>existsb(fun g=>bool_decide(g=f))names|_=>false end.
Lemma Yu7 names c f args:YN c f args ->existsb(fun g=>bool_decide(g=f))names=true ->Ylk names c=true.
Proof. intros H N;destruct c;cbn in H;try contradiction;destruct H as[->_];exact N. Qed.
End QvP.
Module QdMF.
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
Import QBC Qk9 Qql QZ QT QkX Qaw QaF Qaa Qao Qbo Qah Qkg Qqh QQ QfO Qax Qac Qai Qgv Qaq QJ QfM QY QN Qkl SiteTracker QG QdS Qn2 QcLR.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl0 {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhW(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxf _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMX start a Yz lower site' x args Map(Qaw.Yac _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKJ(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSt(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YX6(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
split.
- refine(YfxI x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia)Cap Gm _(proj1 Ix)).
intros addr A;apply Outside;unfold Yye;lia.
- apply(Yjs x z ev);[| |exact(proj2 Ix)].
+change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+intros i I;unfold YnG in I;unfold Yl;apply Outside;unfold Yye;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdMF.
Module QdMG.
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
Import QIP QBC Qk9 Qql QT QcLR QkX Qaw QaF Qao Qbo Qah QQ QfO Qac QXn Qai Qgv Qaq QJ Q4h QfM Qpz QY Qnl QN Qkl SiteTracker Qds QG Qn2 QcRN. Import QdMF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl1 {ow} input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhW(before_mark mark body)h(Ytj a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
pose proof(Ykl0 input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxf _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMX start a Yz lower site' x args Map(Qaw.Yac _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKJ(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YX6(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSt(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia.
}
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia.
}
destruct(YiKV a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz&Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1(proj1(proj1 Ix))))Idx)_ _ Dom Byte Keep)).
+intros key I;cbn[YmU List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(YiV a x z _ _ _ _ _ _ Pack _).
apply YhON;[|intros b _ L;exact(Keep b L)].
intros X R;refine(Yje x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[Yzf List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdMG.
Module QXu.
  Import Classical.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import QZO Q2f QU5 QE6 Qa3D.
Import Base.
Import QSV Qas.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Qgb Ql8.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qeg Qo7 Qi7 QeL Qrl Qo3.
Import list.
Import Qqo.
Import ffi.
Import QnJ QsL Qh5 Qbb Qgn Qhz QhQ Qoa QLu QaF QLT QCI QT Qj4 QbL Qbd QsC Qmk QG5 Qab QG Qa6 Qau QJ Qbo QN Qaq Qao QkX QbM QsF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YEU {ow} {F}(a u e x z:state 64 F)mark body site f args p ls rt r lower:reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->reached(before_mark mark body)e site x ->YN site f args ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->lower<=clock z/\reached Yz a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
assert(Rp:reached Yz a p(set_locals ls(dec_clock x)))by exact(reached_child _ _ _ _ _ _ R'(YPs x site' f args p ls rt H' Enter)).
pose proof(Ya8 _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End QXu.
Module QdMH.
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
Import Qbw QW6 QgL QwQ QIP QdA Qb3 Qez QT QU Qky QcLH QDt QAO QcLP QcMg Qxy Qan QaF Qao Qbo Qgo Qkg Qte QsF QQ QbM QfO Qac Qai Qaq QJ Q9G QcR6 Q4h QfM QY QN Qkl Qdf SiteTracker QG Qae QcRL. Import QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Ykl2 {ow} input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Yto Yc4) ->reached YbU en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YI8 h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhW root h(Ytj a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Bank&Quiet&Words&Ix&Pack)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YPs x site _ args p ls rt Here Enter)).
- exact(proj2(YEU a u h x z Yto Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)).
}
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route.
}
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi95 h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiL3 x child bs pl rows n bo arr tx log builder msg fence first(YiAw h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal.
}
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QW6.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yj1(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdA.Yct bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yci x c _ _ _ _ _ _(Qb3.Ya4 x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qkg.qbb o ev rec z).
{ refine(Yi4O input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Yqe o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))).
}
destruct(Yfq x ev rec(proj1(proj1 Bank)))as(sp&Sp&LowSp&Hi).
destruct(Yi45 input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post&High).
destruct(YiKV a e o x z ev rec Fr Gap Bank Bz(fun q H=>High q ltac:(lia)ltac:(lia))Quiet Words)as(Q&W).
pose proof(proj1(YYc input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit(proj1 Tc)J))as Order.
refine(conj Bz(conj Q(conj W(conj(YiKd z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(YiV a x z _ _ _ _ _ _ Pack _).
refine(YiV x c z _ _ _ _ _ _(Ypo x c _ _ _ _ _ _ eq_refl)_).
exact(YiKf input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End QdMH.
Module QdMI.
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
Import QjI QT Qao QbFB Qbo QRL QQ Qbd Q9a Qdc Qac Qai Qaf Qaq QJ Qab QN Qkl QG QaT Qak QSp QsF Qkg QaF SiteTracker QfM QcLO QcLd QcLe QbcY QfO Qfn QbM QgT QY QnN Qan QaK QU Qte QcLf. Import QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl3 {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->YVk(before_mark mark body)h(strlit "account_deployable")deploy_seed ->YhW(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YEU a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4z input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yqe o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QdMI.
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
Import QbcC QUx QT QcLp Qky QcLf QcLg QcLO QcLq Q9p Q5Y QaF Qbo QQ QbM Qac Qai Qkm QJ QjN QY QN SiteTracker QG QcLr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Ykl4 {ow} input ctxt s0 k lower(a u s:S)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->Yi5D s ev ->YVk(before_mark gc_m2 Yhs)s(strlit "account_deployable")deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYU,YgYY in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(Yi5k input ctxt s0 k lower w z b l ty val D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M) (Yi5F s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in*.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &_&_&_&_&_&child&_&Active).
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5p child q x site args Mq Active Rest Here)as(G&Names& ->).
apply Yi54.
exact(Yi5G x(strlit "account_deployable")p ls rt(Yh guestFn_account_deployable)Mx(Yi5l q x child Post Active G Names)ltac:(vm_compute;reflexivity)Enter).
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
Import Qbw QbcC QUx QgL QIP Qb3 QT QU Qky QcLf QcMf QcLr QcLq Q9p Q9q Q8q Q5Y QkJ Qcl QaF Qao Qbo QaG QaU Qsr QsF QQ QbM QfO Qac Qai Qbm Qkm Qaq QJ Qab QcRG QcRH QcRJ Q4h Qbu QfM QjN QY QN Qkl SiteTracker QG QcRK. Import QdMI QdMJ QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Ykl5 {ow} input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8i s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->YhW(before_mark gc_m2 Yhs)s(Ytj a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi5D s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F.
}
pose proof(Ykl3 input ctxt s0 k lower a u s o ev rec gc_m2 Yhs site args D U P Site R DRun Low M Fr Gap Here(Ykl4 input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YEU a u s x z gc_m2 Yhs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYU,YgYY in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9P s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi58 s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycn s ev 168 M Fr ltac:(lia)eq_refl)(Ybt s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw), (YYo en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKx input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5p ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKy q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci x en bs tx msg fence first ca(Ya4 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfq x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(YiL0(fun _ _=>True)input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass&High).
destruct(Yi94 input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_&Post&_).
destruct(YiKV a e o x z ev rec Fr Gap Ix0 Iz(fun h H=>High h ltac:(lia))Quiet Words)as(Q&WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(YiV a x z _ _ _ _ _ _ Pack _).
exact(YiV x en z _ _ _ _ _ _(Ypo x en _ _ _ _ _ _ eq_refl)Pass).
Qed.
End QdMK.
Module QdML.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbw QW6 QbgF QdA Qb3 Qkp QZ QT Qky QcLx QcMW QcMX Q5Y QaF Qaa Qao QaG Qsr QQ QbM Qac QxL QTM QSp QXn Qai QJ Qab QY QN QG Qa6.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QQM QlD Qbe9 QcLv QgL Q9p QkJ Q9q.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ykl6 {ow} input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->Y8q h ev bs tx msg fence first ->reached YbU h Yhs w ->Yi5A w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Ycj h bs tx msg fence first ca ->Ykx h msg 152 ->Yi8i w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygil h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8d h x ev Fr Clear)as Outer.
destruct(YC3 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5r x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res.
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Yct bs tx msg fence first c addr).
{ refine(Ymo bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya4 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)).
}
destruct(Yi6N input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(YfE z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yl w ev 168=Yl w msg 152).
{ split;[exact(Yi5B w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Ykx w msg 152).
{ apply(Y6Z z w msg Frame);apply Linked;apply(Y6Z x c msg eq_refl).
refine(Yi65 h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia.
}
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yt1 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8e Yi8g warming_closed YbU warming_spine h w Yhs(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(Yeja(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yci z w bs tx msg fence first ca(Ya4 z w _ _ _ _ _ Frame) (Yci c z bs tx msg fence first ca Move(Yci x c bs tx msg fence first ca(Ya4 x c _ _ _ _ _ eq_refl) (YTX h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMB c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|split].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymo bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya4 z w _ _ _ _ _ Frame X(Move X R)).
}
change(Yl(Yj w)ev 168=Yl(Yj w)msg 152);rewrite Frame.
change(Yl z ev 168=Yl z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yl z ev 168=Yl x msg 152).
assert(MsgX:Yl x msg 152=Yl h msg 152).
{ unfold Yl;apply Writes;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
}
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yl x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YKd input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yl;apply Keep;intros i In E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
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
Import QT Qod QaF Qao Qbo Qkg Qte QQ QbM Qbd Qac Qai Qaq QJ QY QN Qkl QG Qak QSp QfM SiteTracker QcLO.
Import alignment.
Import QcLg. Import QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Ykl7 {ow} input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->YVk(before_mark mark body)h(strlit "is_account_alive")Y8L ->YhW(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YEU a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqe o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi51 input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QdMM.
Module QdMN.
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
Import Qbw QUx QgL QIP Qb3 QT QU QcLb Qky Q5e QcLg Q9p Q9q Q8q Q5Y Qod QkJ QaF Qao Qbo QaU Qsr QsF QQ Qac Qai Qkm Qaq QJ Qab QcR8 Q4h QcRA QcRF QfM QjN QY QN Qkl SiteTracker QG QcRG. Import QdMM QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Ykl8 {ow} input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8i s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->YhW(before_mark gc_m2 Yhs)s(Ytj a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi5D s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F.
}
pose proof(Ykl7 input ctxt s0 k lower a u s o ev rec gc_m2 Yhs site args D U P Site R DRun Low M Fr Gap Here(Yi5I s ev M Read)x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YEU a u s x z gc_m2 Yhs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YfU _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
}
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9P s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yis(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body).
}
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci w en bs tx msg fence first ca(Ya4 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfq w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiKh(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
pose proof(proj1(Yi4v input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia)Index Cx Addr))as Post.
destruct(YiKV a e o w z ev rec Fr Gap Ix0 Iz(fun q H=>High q ltac:(lia))Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiV a w z _ _ _ _ _ _ Pack _).
exact(YiV w en z _ _ _ _ _ _(Ypo w en _ _ _ _ _ _ eq_refl)Pass).
Qed.
End QdMN.
Module QdMO.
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
Import QjI QT QU Qod Qao QbFB Qbo QRL Qte QQ Qbd Q9a Qdc Qac Qai Qaf Qaq QJ QgT Qab QY QaK QN Qkl QG Qak QcLN QSp QsF Qkg QaF SiteTracker QfM QcLO. Import QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykl9 {ow} input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->YVk(before_mark mark body)h(strlit "get_account")Y8L ->YhW(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YEU a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqe o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi40 input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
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
Import QjI Qbw Q71 QW6 QIP QbgF QdA QFa QT Qky QcLO QcLx QcMW QcMZ Qod Qan QaF QbK Qao Qbo QaG Qgo Qfs Qkg QQ Qa9 Qac QxL QTM QSp Qai Qaq QJ QcPK QfM QY QN Qkl SiteTracker QG Qak.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Q4h. Import QdMO QXu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklA {ow} input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->empty_word h ->Yd7 h bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YN site(strlit "get_account")args ->YhW(before_mark gc_m1 YbU)h(Ytj a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(Ix0&Quiet&Words&Index&Pack)Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(Ykl9 input ctxt s0 k lower a u h o ev rec gc_m1 YbU site args Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
}
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi8c h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygil h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8d h x ev Fr Clear)as Outer.
destruct(YC3 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YEU a u h x z gc_m1 YbU site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Index))(Yi5r x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res.
}
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yi1 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymo bs tx msg fence first h c addr(Yvp h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(Yi6N input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_&Post&_).
destruct(Yfq x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(YKd input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Sp ltac:(lia)ltac:(lia)U P Body Lz).
}
destruct(YiKV a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YiV a x z _ _ _ _ _ _ Pack _).
refine(YiV x c z _ _ _ _ _ _(Ypo x c _ _ _ _ _ _ eq_refl)_).
exact(YiG3(fun _ _=>True)input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(Yxg bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic).
Qed.
End QdMP.
Module QdMQ.
  Import Qc0 QRG QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qbw Q71 QW6 QFG QbgF QdA Qas QT Qky Q5e QcMW Qod Qan QaF QbK Qao Qbo QaG Qah QaE Qgo Qbn QQ Qa9 QtS Qn9 Qac QxL Qai Qaq QJ QbX QcOI QzU Q4h QRZ QcPK QfM QnN QY QN SiteTracker QG Qak Qlf QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QcTd. Import QXu QdMP.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklB {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->empty_word h ->Yd7 h bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YN site(strlit "get_account")args ->YhW(before_mark gc_m1 YbU)h(Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(YklA input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&_).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi8c h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygil h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8d h x ev Fr Clear)as Outer.
destruct(YC3 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YEU a u h x z gc_m1 YbU site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yi1 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymo bs tx msg fence first h c addr(Yvp h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(YQ guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr/\ Yfn c bs addr \/Yfr c tx 8 20 addr/\Yfr c bs 72 20 addr).
{ destruct(Yxg bs tx msg fence first c addr Kc(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Ygr c bs tx addr(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YpS c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left].
}
destruct(YiRV input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yq1 tx cacheTag)items addr rv ws item kb Decl M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Lz)as(Post&Next).
split.
2:{ exact(Ycg a x z bs tx Snap(Ycg x c z bs tx(Yd5 x x c bs tx eq_refl(Yjh x bs tx)) (Y1E input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor(proj1 Ic)addr Mode Addr))).
}
split.
+exact(proj1(YiG3 sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(Yxg bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YklC {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcC bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->evaluate(before_mark gc_m1 YbU,h)=(r,t) ->YaZ r ->Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiRo cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r Y1e(proj1 YiDH)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold Y1e in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YklB sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QdMQ.
Module QdMR.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdA Qcx Quz QjP QBj Qky Q5e Qao Qbo QaE QaU QCS Qbn QaM QQ Qac Qaq QJ Qab Qaj QzU QcTd Q9f QfM QN QSE QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QcTe. Import QdMQ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Live:=(Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Local Lemma creation_registered_stage(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Live y) ->Yjp YL6(YGD arm)yes=true -> (forall u,reached YbU en yes u ->forall site f args,arm f=true ->YN site f args ->YhW yes u Live site f args) ->reached YbU en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached YbU en b m/\Live m/\evaluate(b,m)=(r,last) /\Yj t=Yj last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached YbU en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhc _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEL _ _ _ Cut _ _ _ _ _ _ Root Run).
}
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiRj cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity.
}
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaZ v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiRo cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu.
}
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiRj cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
End TrackCache.
End QdMR.
Module QdMS.
  Import QcTc Qc0 QLj QaC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw Qbc QUx QgL Qb3 QbcO Qas QT QU Qky Q9p Q9q Q8q Q5Y Qod Qan QaF Qao Qbo Qah QaE Qgo Qsr QQ QbM Qac Qai Qkm Qaq QJ QbX Qab QcRG QcR8 QzU QcTe QcTf QlN QQ3 QfM QjN QY QN Qkl SiteTracker QG Qlf QjE Qau.
Import Parameters SourceSemantics.
Import extra.
Import QcTg. Import QdML QXu QdMN QdMR.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Theorem created_alive_rows_placed input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@YwO HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya6 start ws ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\account_snapshot en z bs tx.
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
pose proof(Ya8 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yi1 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YlY x bs tx msg fence first target(Yci en x _ _ _ _ _ _(Ya4 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
destruct(YiRp input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_intror(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YHj bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgYs input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiRT input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Layout Sponge target(or_intror(conj Kp Kb))eq_refl Cache Place).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Ycg en x _ bs tx(Yd5 en en x bs tx eq_refl(Yjh en bs tx))_).
refine(Ycg x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(Yd5 y last st bs tx eq_refl _)end.
refine(Y3L y _ bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data).
}
apply(Y1k bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Lemma YklD {ow} sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8i s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->YhW(before_mark gc_m2 Yhs)s(Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(Ykl8 input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YEU a u s x z gc_m2 Yhs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YfU _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
}
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9P s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yis(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body).
}
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci w en bs tx msg fence first ca(Ya4 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfq w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiKh(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yq1 tx cacheTag)ca ws item items D Site Rp U P Lz Floor Before After Work Index Addr Cx(conj Rows Place)Body)as((Next&Post) &Step).
split;[|exact(Ycg a w z bs tx Snap(Ycg w en z bs tx(Yd5 w w en bs tx eq_refl(Yjh w bs tx))Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
End TrackCache.
End QdMS.
Module QdMT.
  Import QRG Qc0.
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
Import Qbw QbcC QbaF QUx QgL QbcY Qb3 Qas QT QU Qky QcLq QcLx Q9p Q9q Q8q Q5Y QkJ Qan Qcl QaF Qao QQM Qbo QaG Qah QaE Qgo QaU Qsr QsF QQ QbM Qa9 QfO Qac Qai Qbm Qkm Qaf Qaq QJ QbX Qab QcTb QcRH QcRK QzU QcTg QRZ QcPK Qbu QfM Qfn QnN QjN QY QN Qkl SiteTracker QG Qd1 QcY QOX Qlf QjE Qau QcTh. Import QXu QdMK QdMS.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof.
reflexivity.
Qed.
Local Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Yda cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qc0.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya8 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yci en e bs tx msg fence first target(Ya4 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6N input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yci e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWy mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YMB e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya8 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlY e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(YiRU input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yq1 tx cacheTag)items target value ws item kb D Origin Map Sys(reached_trans _ _ _ _ _ _ Sub ReadSite)U P(conj Place Rows)Before After Sponge Work(or_intror(conj Tx Bl))eq_refl Get ltac:(lia))as(Placed&Next).
pose proof(YiG3 sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
assert(Px:Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiRg cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Sys(reached_trans _ _ _ _ _ _ Sub Post)Work Before After U P Tail ltac:(lia)Sx Floor Sponge Key(YoN mid x _ _ _ _ eq_refl Bk)Ixx Px)as(Last&Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(Y1E input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge(proj1 Ie)target(or_intror(conj Tx Bl))eq_refl)as Read.
exact(Yd5 en last z bs tx Frame(Ycg en x last bs tx(Yd5 en mid x bs tx eq_refl(Ycg en e mid bs tx(Yd5 en en e bs tx eq_refl(Yjh en bs tx))Read))Snap)).
}
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YklE {ow} sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8i s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->YhW(before_mark gc_m2 Yhs)s(Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(Ykl5 input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YEU a u s x z gc_m2 Yhs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYU,YgYY in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9P s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi58 s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycn s ev 168 M Fr ltac:(lia)eq_refl)(Ybt s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw), (YYo en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKx input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5p ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKy q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci x en bs tx msg fence first ca(Ya4 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfq x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first D(fun p u=>Y7K input ctxt s0 k a p u D Site)Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ycg a x z bs tx Snap(Ycg x en z bs tx(Yd5 x x en bs tx eq_refl(Yjh x bs tx))Step))).
Qed.
End TrackCache.
End QdMT.
Module QdMU.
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
Import QbcC QFV QUx QwQ QGM QdA Qez QT Qky QcMf QcN6 QcN3 QcMb QcMk Qb3b QaF Qao QQ QbM Qbd Qac QxL QXn Qai QJ Q9G QY QN QG.
Import extra.
Import QcOX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YklF {ow} msg input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped en ->reached YbU en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbU en Yhs w ->evaluate(YuG,w)=(None,s) ->YiDu msg a s) ->exists child,YI8 t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8z en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYU,YgYY in E,Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye3x _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiDw msg input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9D ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiDv msg a q x ev Post Active Gas Names)as X.
unfold YHi in PathX,Reach.
destruct(Ye3x _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3b.YUv _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiDx msg input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QdMU.
Module QdMV.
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
Import QjI Qbw QW6 QUx QgL QSS Qbe9 QbgF QdA Qb3 Qkp QZ QT QU Qky QcLx Q2E QDt QcN8 QcLv QcMc QcMW Q8q QcMX Q5Y QkJ QlD QaF Qaa Qao QQM QaG Quh Qsr QQ QbM Qac QxL QTM QSp QXn Qai QJ Qab Qaj Q9G QcOX QY QN Qdf QG Qae Qbs Qa6 QcOY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YklG {ow} input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped h ->YK3 a h ev bs tx msg fence first ->reached YbU h Yhs w ->Yi5A w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Ycj h bs tx msg fence first ca ->Ykx h msg 152 ->YiDz msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygil h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8d h x ev Fr Clear)as Outer.
destruct(YC3 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5r x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res.
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Yct bs tx msg fence first c addr).
{ refine(Ymo bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya4 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)).
}
destruct(Yi6N input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(YfE z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yl w ev 168=Yl w msg 152).
{ split;[exact(Yi5B w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Ykx w msg 152).
{ apply(Y6Z z w msg Frame);apply Linked;apply(Y6Z x c msg eq_refl).
refine(Yi65 h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia.
}
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yt1 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8e Yi8g warming_closed YbU warming_spine h w Yhs(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(Yeja(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yci z w bs tx msg fence first ca(Ya4 z w _ _ _ _ _ Frame) (Yci c z bs tx msg fence first ca Move(Yci x c bs tx msg fence first ca(Ya4 x c _ _ _ _ _ eq_refl) (YTX h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMB c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|].
split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymo bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya4 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yn x hp);unfold Yn;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia.
}
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Ysm h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yef z w _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi43 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(Y1f input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Contract Floor Body ltac:(lia))).
}
change(Yl(Yj w)ev 168=Yl(Yj w)msg 152);rewrite Frame.
change(Yl z ev 168=Yl z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yl z ev 168=Yl x msg 152).
assert(MsgX:Yl x msg 152=Yl h msg 152).
{ unfold Yl;apply Writes;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
}
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yl x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YKd input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yl;apply Keep;intros i In E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
End QdMV.
Module QdMW.
  Import QcVi Qc0.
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
Import Qbw QW6 QgL QwQ QdA Qb3 Qez Qas QT QU Qky Q2E QAO QcMg Qxy Q9q QkJ QaF Qao Qbo QaE QaU QsF QQ QbM QfO Qac Qai Qaq QJ QbX Qab Q9G QcRL QzU QcTh QcOX QcOY QfM QY QN Qdf SiteTracker QG Qay Qlf QjE Qau QcVj. Import QXu QdMH QdMT QdMU QdMV.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YklH {ow} sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Yto Yc4) ->reached YbU en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YI8 h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhW root h(Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(Ykl2 input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YPs x site _ args p ls rt Here Enter)).
- exact(proj2(YEU a u h x z Yto Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)).
}
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route.
}
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi95 h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiL3 x child bs pl rows n bo arr tx log builder msg fence first(YiAw h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal.
}
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QW6.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yj1(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdA.Yct bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yci x c _ _ _ _ _ _(Qb3.Ya4 x c _ _ _ _ _ eq_refl)Created)).
destruct(YiVf cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ycg a x z bs tx Snap(Ycg x c z bs tx(Yd5 x x c bs tx eq_refl(Yjh x bs tx))Step))).
Qed.
End TrackCache.
End QdMW.
Module QdMX.
  Import Qc0 Qss.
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
Import QgL QI2 Qcx Quz Qas QBC QjP Qkp Qk9 Qql QT QU Qky Q5e Q2E Qxy QcLT QkX Qaw QkJ QaF Qao Qbo Qah QaE QaU QCS Qbn QaM QQ QfO Qac Qai Qgv Qaq QJ QbX Qab Qaj QcRN QzU QcVj QcOL Qmq QfM QY QN Qkl SiteTracker QG Qay QSE Qn2 QjE Qau QcVk. Import QdMG QdMW.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yto Yc4).
Lemma YklI {ow} sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhW(before_mark mark body)h(Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(Ykl1 input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxf _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMX start a Yz lower site' x args Map(Qaw.Yac _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKJ(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
}
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YX6(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSt(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia.
}
split;[|exact(Ycg a x z bs tx Snap(Y4g cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(YiQe cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x(set_locals ls(dec_clock x))z(YC6 x(set_locals ls(dec_clock x))eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.
End TrackCache.
End QdMX.
Module QdMY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QgL QwQ Qyp QKp QHA QGM Qy3 QdA Qb3 Qez QZ QT QU Qky QIV QD4 QAO QIQ QKZ Qxy QbW QaF Qao Qbj QaG Qah QQ QbM Qac QxL Qai QJ Qab QzS QY Qnl QN QG Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics SourceAllocation.
Import lemmas.
Import extra.
Import QS8 Qu7 Qk9 Qql Qn2 Qax Qbd Qbk Q9G SiteTracker QjN Qkm Qaq Qh6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma marker_reach(s x:S)k f g q c:code s=Yi ->FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->lreach(DecCall k One f[]q)s c x ->YN c(strlit "start_child")Yfxf ->exists v,FLOOKUP(globals s)g=Some v/\lreach q(set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))))c x/\ reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s)))).
Proof.
intros C Fn L Here.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[_ E];discriminate E. }
assert(Step:reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)z)))by exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run];eexists;split;[exact E|split;[exact Tail|exact Step]].
Qed.
Lemma message_reach(x w:S)c ev sp fp ca sender:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->lreach Y7C x c w ->YN c(strlit "start_child")Yfxf ->exists m,reached Y7C x c w/\ Ya w(strlit "cm")m/\Ya w(strlit "contract_address")ca/\ Ya w(strlit "child_mark")sp/\Ya w(strlit "child_mem_mark")fp/\ memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\ globals w=globals x|+ (strlit "scratch_ptr",ValWord m) /\ Yl w m 16=panSem.Word sender/\Yl w m 32=panSem.Word ca/\ Yl w m 152=Yl x ev 168/\Yl w m 160=Yl x ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory w a=memory x a).
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark L Here.
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKJ(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(Yggd x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd3j en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)as(m& -> &Valid&Low&High&A&B).
destruct(YgLk en t fp sp gas bank sender ca(ValWord m) (proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YSt en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YX6 en t fp sp gas bank(ValWord m) (proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
assert(w=set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)).
{ destruct(YeE _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- inversion In as[|p1 s1 q1 u1 Before Step];subst;[reflexivity|exfalso].
assert(Stop:forall p2 s2,lreach Yit(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t))p2 s2 ->p2=Yit).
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
intros a H;apply Outside;unfold Yye;lia.
Qed.
Theorem site_contract_for msg input ctxt s0 k lower(d s w:S)ev rec c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->late_run lower Yz d ->YI8 s ev msg ->YaB s ev rec ->lreach Yc4 s c w ->YN c(strlit "start_child")Yfxf ->Ywv w msg.
Proof.
intros D start U P Root Rd Late I Stack L Here.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq Y12(nonce_tail false))))s c w)in L.
destruct(YmG _ _ _ _ _ _ _ L)as[(-> &_)|(v&V&Sh&L1)];[contradiction Here|].
set(x:=set_var(strlit "reservoir")v s)in L1.
assert(X:reached Yc4 s(Seq store(YOG false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact Sh]]. }
assert(G:YgZ2 ev store)by(apply YgZ5;vm_compute;reflexivity).
pose proof(proj1(proj1 Stack))as A.
assert(Lx:Y1D s x).
{ intros k0 I0;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I0 as[->| ->];reflexivity. }
destruct(YeE _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Write&L2)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(G x y None M A(or_introl eq_refl)Write)as(Gas0&Loc0).
pose proof(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))as Path.
assert(Names:Y1D s y)by(intros k0 I0;exact(eq_trans(Loc0 eq_refl k0 I0)(Lx k0 I0))).
assert(Gas:gas_step s y ev)by exact Gas0.
destruct(YiAw s y ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YeE _ _ _ _ _ L2)as[(-> &_)|[Bad|(after&Call&L3)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(Ydi y after None _ _ Call)as(pc&l&sh&rv&fin& (vs&Args&Lookup&Tick) &Nonce&Out&Loc).
assert(Enter:QJ.entry_call y(strlit "increment_nonce")QW6.sender_args pc l sh)by(exists vs;auto).
cbn[QW6.sender_args extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Nonce with evaluate(_,?z)=_=>set(en:=z)in*end.
assert(Site:reached(YOG false)y(Yh guestFn_increment_nonce)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter]. }
assert(Next:reached(YOG false)y(nonce_tail false)after).
{ eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]. }
assert(Init:Yj en=Yj y)by reflexivity.
assert(Arg:Ya en(strlit "addr")sender)by reflexivity.
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(late_reached _ _ _ _ _ Late Visit _ _ Nonce)as Time.
destruct(YoH y en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Yct bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yci y en _ _ _ _ _ _(Ya4 y en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals y);exact J).
destruct(Yi9g input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce Time)as(Tf&Keep).
destruct(YoH fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yci en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
pose proof(path_mapped _ _ _ _ M Pa)as Ma.
pose proof Stack as((_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in A.
assert(Keys:forall name,List.In name[strlit "ev";strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals after)name=FLOOKUP(globals s)name).
{ pose proof(proj1 Gas)as Gs.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals y),Gs;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi4J en fin sp rv Me Spe Nonce name ltac:(cbn in H|- *;tauto)),(f_equal globals Init:globals en=globals y),Gs;reflexivity. }
assert(Ea:FLOOKUP(globals after)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact A).
assert(Sa:FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
assert(Cla:Ya after(strlit "contract_address")ca)by(unfold Ya;rewrite Loc;exact Ca).
assert(Sna:Ya after(strlit "sender_address")sender)by(unfold Ya;rewrite Loc;exact Addr).
assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je. }
assert(Ra:Yct bs tx msg fence first after sender).
{ destruct Read as[Sep|R];[now left|right].
exact(Yci fin after _ _ _ _ _ _(Ya4 fin after _ _ _ _ _ Out) (Yci en fin _ _ _ _ _ _ Keep R)). }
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
assert(KeepW:Ycb after w bs tx msg fence first).
{ intros owns R.
refine(Yje after w bs tx msg fence first owns R(YbJ _ _ _ _ NextW) (reached_byte_order _ _ _ _ NextW)_ _).
- intros k0 In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(Yggi after w _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp NextW Ta Gl Low Outside) (conj _(conj Floor(conj Cm(conj To(conj(Yci after w _ _ _ _ _ _ KeepW Ka)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact Ja. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Ra as[Sep|R];[now left|right;exact(Yci after w _ _ _ _ _ _ KeepW R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
End QdMY.
Module QdMZ.
Import QcVi Qss.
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
Import Qbw QW6 QgL QwQ QdA Qb3 Qez Qas QT Qky Q2E QcMg Qxy Q9q QaF Qao Qbo QaE QsF QQ QbM Qac Qai Qaq QJ QbX Qab Q9G QcTW QcRL QzU QcTh QcOX Qmq QcOY QY QN Qdf SiteTracker QG Qay.
Import Qlf QjE Qau.
Import SourceSemantics.
Import QcVj QXu QdLM QgO Qh6 QdLI.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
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
  Theorem sender_nonce_destroys {ow} sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Yto Yc4) ->reached YbU en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YI8 h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->forall x p ls rt,lreach root h site x ->Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x ->QJ.entry_call x(strlit "increment_nonce")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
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
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YPs x site _ args p ls rt Here Enter)).
- exact(proj2(YEU a u h x z Yto Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
assert(Late:late_run lower p(set_locals ls(dec_clock x))).
{ intros r0 t0 Run;pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Run)as Bound;lia. }
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi95 h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiL3 x child bs pl rows n bo arr tx log builder msg fence first(YiAw h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);pose proof(one_local _ _ _ _ _ _ _ _ Fn Lookup)as Only;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QW6.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Kc:QdA.Yct bs tx msg fence first c sender).
{ destruct Key as[Sep|Created];[now left|right].
exact(Yci x c _ _ _ _ _ _(Qb3.Ya4 x c _ _ _ _ _ eq_refl)Created). }
assert(Shaped:amount_shaped c).
{ split;[|split];intros v V.
- pose proof(Only(strlit "amount")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "amount")=Some v)in V;congruence.
- pose proof(Only(strlit "h")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "h")=Some v)in V;congruence.
- exact(code_hash_word input ctxt s0 k _ c D(reached_trans _ _ _ _ _ _ Site Visit)v V). }
exact(nonce_pinned_destroys cacheTag sel ws kb input ctxt s0 k a c sender lower bs pl rows n bo arr tx log buf msg fence first D Work High Site Visit U P Mx Shaped Tc Addr Kc J Floor Late(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle)).
Qed.
End TrackCache.
End QdMZ.
Module QdMa.
Import Qss.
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
Import QI2 Qas QT Qky Q5e Q2E Qxy QcLT Qao Qbo QaM Qgv Qaq QJ Qab QcRN QzU QcVj QcOL Qmq QN SiteTracker QjE Qau QcVk.
Import Ast HostMemory.
Import QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf QlN.
Import QcVi QW6 QdA Qas QT Qky QcMg Qao QbM Qaq QJ Qab QcRL QcTh QcOX QN Qlf Qau QcVj.
Import QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QBj Q9f Q5e QcLT Qxy QjE Qbo QzU QcTg QcOL QcOY Q9G Q9q Q2E Qy3 QjN Qkm SiteTracker Qav QvP QdMY QdMZ Qh6.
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
Local Abbreviation creation_calls:=(Ylk[strlit "increment_nonce";strlit "start_child"]).
Local Abbreviation nonce_only:=(Ylk[strlit "increment_nonce"]).
Local Abbreviation child_only:=(Ylk[strlit "start_child"]).
Local Abbreviation free m:=(excludes_site m(fun _=>true)).
Definition nonce_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "increment_nonce")|_=>false end.
Example generic_shape:free creation_calls(before_mark gc_m1 YbU)=true/\free creation_calls YfY9=true/\ free creation_calls(before_mark gc_m2 Yhs)=true/\free child_only gc_col=true/\free nonce_only(nonce_tail true)=true/\free nonce_only(nonce_tail false)=true/\ free child_only(before_mark Yto Yc4)=true/\free nonce_only(before_mark nonce_cut Yc4)=true/\ always_ends YfY9=true/\always_ends gc_col=true/\ prefix_target nonce_cut[]Yc4=Some(YOG false) /\gc_col=YOG true/\ Yjp YL6(YGD(fun _=>false))(before_mark nonce_cut Yc4)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma free_site(m:prog 64->bool)p(s:S)q x:free m p=true ->lreach p s q x ->m q=true ->False.
Proof. intros O L Q;pose proof(YZL m m q(YZM m m p s q x O L));congruence. Qed.
Lemma lone_call o f a(s:S)q x:match o with Some(_,Some _)=>False|_=>True end ->lreach(panLang.Call o f a)s q x ->q=panLang.Call o f a/\x=s.
Proof.
intros Plain L;induction L as[|p v q u L IH Down];[auto|exfalso].
destruct(IH)as[-> ->];inversion Down;subst;exact Plain.
Qed.
Lemma nonce_first hit(s:S)c x args:lreach(YOG hit)s c x ->YN c(strlit "increment_nonce")args ->c=Y12/\x=s.
Proof.
intros L Here;destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- refine(lone_call _ _ _ _ _ _ _ In);exact Logic.I.
- exfalso;refine(free_site nonce_only _ _ _ _ _ In(Yu7[strlit "increment_nonce"]_ _ _ Here eq_refl)).
destruct generic_shape as(_&_&_&_&A&B&_);destruct hit;[exact A|exact B].
Qed.
End QdMa.
Module QKI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qam QbfP QlV Qhh QT QU QD4 QcLZ QcOP QCA QzQ QJ Qab Qbk QN QcN0 QdA.
Import lemmas.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QZ QT QU Qc5 QQ QzQ Qab QN.
Import QaI QaN Qam Qbk SiteTracker QjN Qav Qkm Qaq QlV QCA Qm4 Qhh Qa2 Qm8 QJ Qa5v Qa6 QvP QdMa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation root:=(Yh guestFn_start_child).
Definition start_calls:=Ylk(List.map strlit["destroy_storage";"increment_nonce";"frame_start"]).
Example start_shape:root=Dec(strlit "csnap")One(panLang.Const(n2w 0))(Seq YgM(Seq(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)(Seq panLang.Skip Yfi))) /\ excludes_site start_calls(fun _=>true)(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)=true/\ Yfi=Seq(panLang.Call(Some(None,None))(strlit "frame_open")Y53)Ynz.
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
Theorem start_walk {F}(e x:state 64 F)c:lreach root e c x ->start_calls c=true -> (lreach YgM(YiP e)c x/\reached root e YgM(YiP e)) \/exists z,evaluate(YgM,YiP e)=(None,z) /\reached root e YgM(YiP e) /\reached root e Yfi z/\lreach Yfi z c x.
Proof.
intros L Want;destruct start_shape as(Shape&Guard&_).
assert(P:reached root e YgM(YiP e)).
{ rewrite Shape at 1;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(B:reached root e(Seq YgM(Seq(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)(Seq panLang.Skip Yfi)))(YiP e)).
{ rewrite Shape at 1;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
rewrite Shape in L at 1.
destruct(YmG _ _ _ _ _ _ _ L)as[(-> &_)|(v&V&_&L1)];[discriminate Want|].
injection V as<-;change(set_var(strlit "csnap")(ValWord(n2w 0))e)with(YiP e)in L1.
destruct(YeE _ _ _ _ _ L1)as[(-> &_)|[In|(z&Run&L2)]];[discriminate Want|left;exact(conj In P)|right].
pose proof(reached_child _ _ _ _ _ _ B(seq_right_run _ _ _ _ Run))as R2.
exists z;split;[exact Run|split;[exact P|]].
destruct(YeE _ _ _ _ _ L2)as[(-> &_)|[Bad|(z1&Run1&L3)]];[discriminate Want| |].
{ exfalso;pose proof(YZL start_calls start_calls c(YZM start_calls start_calls _ _ c x Guard Bad));congruence. }
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run1))as R3.
pose proof(guard_passed _ _ Run1)as ->.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[Bad|(z2&Run2&L4)]];[discriminate Want| |].
{ exfalso;pose proof(YZL start_calls start_calls c(YZM start_calls start_calls panLang.Skip _ c x eq_refl Bad));congruence. }
pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ _ _ Run2))as R4.
pose proof(skipped _ _ Run2)as ->.
exact(conj R4 L4).
Qed.
Lemma plain_call {F} o f a(s:state 64 F)q x:match o with Some(_,Some _)=>False|_=>True end ->lreach(panLang.Call o f a)s q x ->q=panLang.Call o f a/\x=s.
Proof.
intros Plain L;induction L as[|p v q u L IH Down];[auto|exfalso].
destruct(IH)as[-> ->];inversion Down;subst;exact Plain.
Qed.
Lemma fill_walk {F} fields:forall(s x:state 64 F)c args rec,mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) -> (forall off key,List.In(off,key)fields ->off<104/\exists w,Ya s key w) ->lreach(fill_resume fields)s c x ->YN c(strlit "frame_start")args ->mapped x/\globals x=globals s/\args=[] /\(forall a,~YKi rec a ->memory x a=memory s a) /\ YaxQ fields s x rec.
Proof.
induction fields as[|[off key]rest IH];intros s x c args rec M Rec Keys L Here.
- change(lreach(Seq(Call(Some(None,None))(strlit "frame_start")[])(panLang.Return(panLang.Const(n2w 0))))s c x)in L.
destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl)].
assert(E:c=Call(Some(None,None))(strlit "frame_start")[] /\x=s)by(refine(plain_call _ _ _ _ _ _ _ In);exact Logic.I).
destruct E as(-> & ->);destruct Here as[_ Ar];split;[exact M|split;[reflexivity|split;[exact(eq_sym Ar)|split;[reflexivity|intros slot H;reflexivity]]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
change(lreach(Seq(Store(YfH(strlit "cur_cont")off)(Var Local key))(fill_resume rest))s c x)in L.
destruct(YeE _ _ _ _ _ L)as[(-> &_)|[Bad|(u&Put&Tail)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl)|].
destruct(YbQ s u _(Var Local key)_ w(YdJ _ _ _ _ Rec)W Put)as(_&Cell&Other).
destruct(Ybm _ _ _ _ Put)as(Lu&Gu).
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
++rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(YdC rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence.
Qed.
  Theorem resume_walk {F}(s x:state 64 F)c args rec:mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiW s(strlit "csnap"::YfT) ->lreach Ynz s c x ->YN c(strlit "frame_start")args ->mapped x/\globals x=globals s/\args=[] /\(forall a,~YKi rec a ->memory x a=memory s a) /\ (forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yl x rec k=Yl s rec k).
Proof.
intros Map Rec Keys L Here;pose proof(proj1 Map)as C.
change(lreach(Seq panLang.Skip(Seq panLang.Skip YaxP))s c x)in L.
destruct(YeE _ _ _ _ _ L)as[(-> &_)|[Bad|(s1&Run1&L1)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl)|].
pose proof(skipped _ _ Run1)as ->.
destruct(YeE _ _ _ _ _ L1)as[(-> &_)|[Bad|(s2&Run2&L2)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl)|].
pose proof(skipped _ _ Run2)as ->.
change(lreach(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](fill_resume YKh))s c x)in L2.
destruct(Ygc _ _ _ _ _ _ _ _ L2)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E _];discriminate E. }
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:J in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
destruct v0 as[[w]|fs|ty fs];try discriminate Ty.
lazymatch type of Tail with lreach _ ?y _ _=>set(u:=y)in*end.
assert(Ks:forall off key,List.In(off,key)YKh ->off<104/\exists y,Ya u key y).
{ intros off key In;cbn[YKh List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfT List.map List.In];clear;repeat(first[left;reflexivity|right])))as(y&X);exists y end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(fill_walk YKh u x c args rec Map Rec Ks Tail Here)as(Mx&Gx&Ar&Upper&Fields).
refine(conj Mx(conj Gx(conj Ar(conj Upper _)))).
intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
  Theorem open_walk {F}(z x:state 64 F)m kd ev rec c args:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->lreach Yfi z c x ->YN c(strlit "frame_start")args ->exists en opened child cr,reached Yfi z(Yh guestFn_frame_open)en/\Yj en=Yj z/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")kd/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ mapped x/\globals x=globals opened/\args=[] /\ FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\Yjk x cr ev rec kd m/\(forall a,~YKi cr a ->memory x a=memory opened a).
Proof.
intros M Cm Kind Sc Ev Cur L Here.
rewrite(proj2(proj2 start_shape))in L|-*.
destruct(YeE _ _ _ _ _ L)as[(-> &_)|[Bad|(ready&Run&Rest)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl)|].
destruct(Ydi z ready None _ _ Run)as(p&ls&sh&frame&opened&Enter&Open&B&Lr).
change(locals ready=locals z)in Lr.
assert(Path:reached(Seq(panLang.Call(Some(None,None))(strlit "frame_open")Y53)Ynz)z p(set_locals ls(dec_clock z)))by exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter)).
destruct Enter as(vs&Args&Look&_).
cbn[Y53 extra.OPT_MMAP eval]in Args;rewrite Cm,Kind in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YaeG in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Open with evaluate(_,?y)=_=>set(en:=y)in*end.
assert(Me:mapped en)by exact M.
assert(Msg:Ya en(strlit "msg")m)by reflexivity.
assert(Tag:Ya en(strlit "kind")kd)by reflexivity.
destruct(Y5A en opened ev rec kd m frame(proj1 Me)Ev Cur Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbQB en opened ev kd m _ Me Ev(ex_intro _ rec Cur)Tag Msg Open)as(c1&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite B;exact(YI _ _ _ _ Open Me)).
assert(Sr:YiW ready(strlit "csnap"::YfT))by(unfold YiW,Ya;rewrite Lr;exact Sc).
destruct(resume_walk ready x c args cr Mr ltac:(rewrite G;exact C)Sr Rest Here)as(Mx&Gx&Ar&Upper&Links).
rewrite G in Gx.
exists en,opened,child,cr.
refine(conj Path(conj eq_refl(conj Msg(conj Tag(conj Open(conj Mx(conj Gx(conj Ar _)))))))).
rewrite Gx;refine(conj Act(conj C(conj Gap(conj _ _)))).
- unfold Yjk.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yl x cr j=Yl opened cr j).
{ intros j J;rewrite(Links j J);unfold Yl;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yl in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto.
- intros a H;rewrite(Upper a H);now rewrite W.
Qed.
Lemma prologue_walk {F}(s x:state 64 F)c args:lreach(Yh guestFn_frame_start)s c x ->YN c(strlit "frame_prologue")args ->Yj x=Yj s/\args=[].
Proof.
intros L Here;cbn[Yh guestFn_frame_start body]in L.
destruct(YmG _ _ _ _ _ _ _ L)as[(-> &_)|(v&_&_&L1)];[contradiction Here|].
destruct(YmG _ _ _ _ _ _ _ L1)as[(-> &_)|(v1&_&_&L2)];[contradiction Here|].
destruct(YeE _ _ _ _ _ L2)as[(-> &_)|[In|(z&_&Bad)]];[contradiction Here| |exfalso;exact(YfU _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(YZI _ _ _ _ In)as[(-> & ->)|(a&y&Down&Later)].
- split;[reflexivity|exact(eq_sym(proj2 Here))].
- exfalso;inversion Down;subst;exact(YfU _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)).
Qed.
End QKI.
Module QKO.
Import lemmas.
Import asm.
Import HostMemory.
Import QdA QlN QD5.
Import SiteTracker Qab Qqd QpM Qdu Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBJ Qdw QgL QAS QHM Qb3 QEj Qf7 Qez Qas QZ QT Qag Qaw QcF Qao Qbj QaW QaG Qah Qa7 Qm2 QaE QwL Qcg Qbg QQ QbM Qa9 Qac Qai Qbm Qdh QdC Qyt Qaf QsE QJ QbX QFB QY QN Qat Qdf QG Qay Qby Qlf QjE Qau Qss QlS Qjr QG7 Qqf QGf QgO QBp QGc Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
    Definition prologue_users:list funname:=[strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "clear_account_preserving_balance";strlit "create_ether";strlit "create_finish";strlit "depth0_prepare";strlit "destroy_account";strlit "destroy_storage";strlit "execute_block";strlit "frame_start";strlit "generic_call";strlit "generic_create";strlit "increment_nonce";strlit "main";strlit "modify_state_commit";strlit "process_checked_system_transaction";strlit "process_create_message";strlit "process_general_purpose_requests";strlit "process_message";strlit "process_message_call";strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals";strlit "run_attempt";strlit "set_account_balance";strlit "set_code";strlit "set_delegation";strlit "start_child";strlit "verify_stateless_new_payload"].
Definition prologue_family:=Eval vm_compute in Yn3 prologue.
Definition prologue_reach f:=in_list prologue_family f&&negb(in_list prologue_users f).
Example prologue_destroy_table:forallb(Ytg[strlit "move_ether"]Yls prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_destroy_root:Qav.excludes_site Yls prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_destroys {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiQ en msg ->cheap_destroys prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(cheap_through[strlit "move_ether"]prologue_reach prologue en prologue_destroy_table prologue_destroy_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(YhrS en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:Ygj).
  Theorem prologue_destroys buf ws X kb input ctxt s0 k lower en ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yda cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya6 start ws ->Step en ->late_run lower prologue en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (YcG bs sender \/YhQ en bs tx anchor fence first sender) -> (YcG bs recipient \/YhQ en bs tx anchor fence first recipient) ->cheap_destroys prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Qdw.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YFv input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yzz start st M(Yac _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlH;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(cheap_through[strlit "move_ether"]prologue_reach prologue en prologue_destroy_table prologue_destroy_root(YJ _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QHM.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y2l en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycn en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yef en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(YtW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcG block key \/YhQ en block tx anchor fence first key ->YcG block key \/YhQ m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yoh en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:Yda cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(YuB cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YrN j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(transfer_destroys_any input ctxt s0 k ws item inner m lower buf address(Yq1 tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End QKO.
Module QBw.
Import byte.
Import QFW Qaj QlN QD5 Qqd Qq5 QpM Qdu Qav QdC Qlf QjE Qau QBp Qcl Qc5 Qjv QgM Qp2 Qju Qk6 QwY Qje Qxz QJm Qpz Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QcQ QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp Qa0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QU QIV QD4 QIQ QKZ Qaa Qao Qbj QaG Qah Quh QQ Qac QxL Qai QJ Qab QzS QY Qnl QN Qdf QG Qae Qba Qqf QFH QGf QKz QJM Qag Qcf QcF Qxj Qb3 QDr Qaf Qhh QzQ Qm4 Qa2 Qaq QjN Qkm.
Import SiteTracker Qpf Qs4 QzY QCT Qar Qjr QbM.
Import QvP QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Definition more_users(l:list funname):list funname:=List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)).
  Definition storage_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "destroy_storage"].
Definition safe f:=negb(in_list storage_users f).
Example safe_closed:forallb(YaF Yls safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cheap_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site Yls(fun f=>named names f||safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys root s.
Proof.
intros C O All e At.
destruct(YjR Yls(named names)safe safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma open_geometry(s opened entry:S)m K ev rec child cr:mapped s ->YZ s ->empty_word s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ya s(strlit "msg")m ->Ya s(strlit "kind")K ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) -> (forall a,~YKi cr a ->memory entry a=memory opened a) ->YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\ Yl entry child 112=panSem.Word m/\ (forall a,w2n m<=w2n a ->memory entry a=memory s a) /\ (forall a,w2n a<scratchStart ->memory entry a=memory s a) /\ (forall hp,Yn s hp ->Yn entry hp) /\ Yeq(w2n cr)(globals entry) /\Yhw entry child(cr+n2w 103)%w.
Proof.
intros M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Em Fr Ev Prev Ptr Room Before Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaI s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:Yq6 s)by(exists rec;exact Prev).
pose proof(YHC s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)Open)as CodeRoom.
destruct(Y7T s opened ev fp m _(proj1 M)Ev Fp Ptr Floor Low Before Fr Open)as(c& [= <-] &Child&_).
pose proof(YH2 s opened _ M(ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord))))Open Logic.I)as Post.
destruct(YVO s opened ev K m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)CodeRoom Open Post)as(cc&rc& [= <-] &_&Cur&Bottom&Gap&_).
rewrite G,Cur in C;injection C as<-.
destruct(YVs s opened ev K m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)CodeRoom(Ybt s m 40)(Ybt s m 48)Open)as(ch&Preserve& [= <-] &_&Cut&Cell&_).
destruct(YXc s opened ev K m hp fp m _ M Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ev Cont Kind Msg Open)as(Ho&Heap&_).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yo in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj High(conj _ _))))))).
- unfold Yl;rewrite Above;[exact Cell|rewrite Yo by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i&I& ->);rewrite Yo in A by lia;lia].
- split.
2:{ split.
- destruct(YbVY s opened ev K m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite G;exists fp0,sp0;auto.
- destruct(YfRZ s opened ev K m fp m(ValWord child)M Ev Cont Kind Msg Fp Ptr Floor Low ltac:(destruct Ord as(_&_&_&_&Ceiling&_);exact Ceiling)Open)as(ch&cr0& [= <-] &_&C0&_&_&Fresh).
rewrite Cur in C0;injection C0 as<-.
apply(Yuy opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i&I& ->);rewrite !Yo in Later by lia;lia. }
intros q H;unfold Yn in*;rewrite Hp in H;injection H as<-;rewrite G;exact Ho.
Qed.
Lemma entry_tables(pre opened entry:S)child bs pl rows n bo arr tx log builder msg fence first:mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->evaluate(Yh guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened -> (forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->Ybu pre bs pl rows n bo arr tx log builder msg fence first ->Yn9 pre entry bs tx msg fence first/\ Ybu entry bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low(R&Ix&Fld&Links).
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yzf ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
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
pose proof(Ysm pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yje pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[Qa0.tx_rows List.In];tauto.
- split;[exact Tables|].
+assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite G,(YbN _ _(YbK _ 10)_ Check pre opened _(proj1 M)Open);reflexivity.
Qed.
Lemma frame_start_cheap(entry:S):code entry=Yi -> (forall p,reached Yh3 entry prologue p ->Yj p=Yj entry ->cheap_destroys prologue p) ->cheap_destroys Yh3 entry.
Proof.
intros C All.
refine(cheap_lexical[strlit "frame_prologue"]Yh3 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcf.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
  Definition open_facts(z x:S)m child:=mapped x/\YF x child/\YH child/\Yl x child 112=panSem.Word m/\ (forall a,w2n m<=w2n a ->memory x a=memory z a) /\(forall a,w2n a<scratchStart ->memory x a=memory z a) /\ (forall hp,Yn z hp ->Yn x hp) /\ exists op opened,Yj op=Yj z/\mapped op/\evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) /\globals x=globals opened.
Theorem open_cheap(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfi z prologue p ->open_facts z p m child ->cheap_destroys prologue p) ->cheap_destroys Yfi z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(cheap_lexical[strlit "frame_start"]Yfi z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yh3)by(rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_cheap;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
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
  Theorem open_quiet_cheap(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiQ z m ->cheap_destroys Yfi z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_cheap z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
refine(quiet_prologue_destroys p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(Yfzg p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yl in*;rewrite Upper;[exact Flag|rewrite Yo by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
  Section Pins.
Context(cacheTag:Ygj).
Theorem open_site_cheap ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yfi z ->late_run lower Yfi z ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Yct bs tx msg fence first z sender ->Yct bs tx msg fence first z recipient ->cheap_destroys Yfi z.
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
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yef z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfc z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yda cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YIX cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZA key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yo by lia;lia. }
exact(prologue_destroys cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To) (YFG _ _ _ _ _ _ _(YgL z p _ _ _ _ _ sender Pass Sender)) (YFG _ _ _ _ _ _ _(YgL z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End QBw.
Module QTT.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpM Qdu Qlf QjE Qau QBp QwY Qje Qbs Qss QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM QcF Qxj QDr.
Import Qaf Qaq SiteTracker Qpf Qs4 QzY QCT.
Import QKO Qh6 Qql QJI.
Import QtG QaM MessageFields Qax Qa6.
Import Qam QaY.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QIV QD4 QIQ QKZ QbM QxL QJ Qab QzS QY.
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
Import Qao QQ Qaa QKI Qpl QmO Qk4 QaO Qk9 Qu7 Qn2 Qkm QjN Quc Qsu QsO QJL Qqp Qjr QBw.
Import Quc Qsu QsO QJL Qqp Qjr QBw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=QtG.child_msg_site.
  Lemma lexical_marker(s x:S)k f g q c a h:code s=Yi ->FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->f<>h ->lreach(DecCall k One f[]q)s c x ->YN c h a ->exists v z,FLOOKUP(globals s)g=Some v/\z=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\lreach q z c x/\reached(DecCall k One f[]q)s q z.
Proof.
intros C Fn Ne L Here.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&v&z&Entry&Run&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E _];congruence. }
assert(Step:reached(DecCall k One f[]q)s q(set_var k v(set_locals(locals s)z)))by exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
eexists _,_;split;[exact E|split;[reflexivity|split;[exact Tail|exact Step]]].
Qed.
Definition message_tail:prog 64:=match snd YyG with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition data_exp:exp 64:=match snd YyG with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example message_shape:snd YyG=Dec(strlit "call_data")One data_exp message_tail/\ message_tail=DecCall(strlit "child_mark")One(strlit "scratch_mark")[](DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]message_site) /\ hasc(strlit "start_child")YWZ=false/\hasc(strlit "start_child")YF6=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem generic_walk(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybl s c x ->YN c(strlit "start_child")a ->exists v,reached Ybl s message_site v/\lreach message_site v c x/\YCd YgLm s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybl s)as Root;rewrite begin_generic_shape in L;change(reached Ybl s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YF6(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yap6)))s)in Root.
destruct(YmG _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeE _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNJ y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmG _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YTj _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWZ(snd YyG))u c x)in L3.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here N1)|].
destruct(YapY _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybl s(snd YyG)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmG _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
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
assert(Other:framed key YF6=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YF6 Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Lemma message_slot(m:word 64)i:ordinaryDomain m ->w2n m+176<=2965299200 ->i<176 ->i mod 8=0 ->ordinaryDomain(m+n2w i)%w.
Proof.
intros Dm Hi Fit Mod;pose proof(YJ6 m Dm)as Al;apply aligned_iff in Al;change(w2n m mod 8=0)in Al.
assert(Low:2701131776<=w2n m).
{ apply pan_globalsProof.in_addresses in Dm as(j&E&B);change(j<3888119741)in B;change(m=(n2w sourceBase+n2w j*n2w 8)%w)in E.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(2701131776<=(2701131776+j*8)mod 18446744073709551616);rewrite N.mod_small by lia;lia. }
pose proof(Yo m i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
apply pan_globalsProof.in_addresses;exists((w2n m+i-sourceBase)/8);split.
- change((m+n2w i)%w=(n2w sourceBase+n2w((w2n m+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(m+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n m+i-2701131776)/8<3888119741);lia.
Qed.
Theorem message_walk(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->exists m,reached message_site v c x/\c=panLang.Call(Some(None,None))(strlit "start_child")a/\ a=[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)] /\ Ya x(strlit "cm")m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals x=globals v|+ (strlit "scratch_ptr",ValWord m) /\ transfer_arguments v x m/\(Ymv v ->YiQ x m) /\(memaddrs x m/\memaddrs x(m+n2w 136)%w) /\ (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory x q=memory v q).
Proof.
intros M E Sp Fp Ord Side Fr L Here.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold QtG.child_msg_site,Ybl in L;rewrite YapW in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKJ(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSt en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
destruct(YX6 en t fp sp gas bank(ValWord m) (proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
destruct(Yd3j en t ev fp sp gas bank(ValWord m) (proj1 M)E Sp Fp Ord Side ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m1& [= <-] &Valid&_).
pose proof(YgLl v t vs ls rt fp sp gas bank m(proj1 M)Args Fn Sp Fp Ord Typed Body)as Addr.
unfold launch_tail in Tail.
destruct(YeE _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YfU(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
destruct Here as[_<-].
exists m;split;[exact Visit|split;[reflexivity|split;[reflexivity|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
refine(conj Low(conj High(conj Globals(conj Addr(conj _(conj _ _)))))).
- intro Q;exact(YdDd v t vs ls rt fp sp gas bank m(proj1 M)Q Args Fn Sp Fp Ord Typed Body).
- assert(Dt:memaddrs t=ordinaryDomain).
{ destruct(evaluate_invariants _ _ _ _ Body)as(Dx&_);rewrite Dx;exact(proj2 M). }
split;[change(memaddrs t m);rewrite Dt,<-(proj2 M);exact Valid|].
change(memaddrs t(m+n2w 136)%w);rewrite Dt;apply message_slot;[rewrite<-(proj2 M);exact Valid|lia|lia|reflexivity].
- intros q H;apply Outside;unfold Yye;lia.
Qed.
End QTT.
Module QdMb.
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
Import QjI QeF Qbw QaD QT QU Qod QaF Qao QQM QbFB QEJ Qbo Qah QbO2 QRL Qkg Qte Qqh QsF QQ QbM Qbd Q9a QQf Qdc Qac Qai Qaf Qaq QRr QJ QbD QgT Qab Qbk QhJ QnN QY QaK QN Qkl QtL QrE QG QaT Qak Qaiu QajT QSp. Import QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YklJ {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8L(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\Y8L(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YEU a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))).
}
pose proof(Yi41 input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(Yg9m input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yg9k Yg9l Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QdMb.
Module QdMc.
  Import Qc0 QRG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qlz QB3 QFG QdA Qas QZ QT QcLu QcLt QcLz QcM3 Qod Qan QaF Qaa Qao Qah QaE Qgo Q49 Qqh QQ Qa9 QtS Qn9 Qac QSp QXn Qai Qaq QJ QbD QbX QcVl QRZ QcPK QnN QY QN Qkl QG Qak Qlf QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import QcVm. Import QXu QdMb.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklK {ow} sel q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YcR(creation_prefix false)e(YiVk cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Seed&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(YklJ input ctxt s0 k lower a u e x ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi62 start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter').
}
destruct(YEU a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6S start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi61 start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yi1 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YKd input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time).
}
assert(Empty:Yfm e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key/\ Yfn c bs key \/Yfr c tx 8 20 key/\Yfr c bs 72 20 key).
{ destruct(Yxg bs tx msg fence first c key Key(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Ygr c bs tx key(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YpS c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left].
}
destruct(YiRV input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yq1 tx cacheTag)items key rv ws item kb D M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Time)as(Post&Next).
split.
2:{ exact(Ycg e x z bs tx Snap(Ycg x c z bs tx(Yd5 x x c bs tx eq_refl(Yjh x bs tx)) (Y1E input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor(proj1 Ic)key Mode Addr))).
}
split.
+exact(proj1(YiG3 sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(Yxg bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End QdMc.
Module QdMd.
  Import Qss Qc0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QCi QB3 Qbbr Qbcq QdA QN5 Qas QcM3 QkX Qaw QdZ QdU Qan QaF Qao QbE Qah QaE QaU Qfs QbEx Qcr Q49 Qbn Qsr Qpx Qqh QQ Qa9 Qbz Qac Qai Qaq QJ QbX Qab Qaj QZn QcR0 QcVm QcVl QyJ QcQz QY QN QG Qp7 Qar Qa6 Qlf QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import QcVn. Import QdMc.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma expand_create_bundle sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec q ->YiVk cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiVk cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiKL start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiKN start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(YiVO x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:Yfm x x bs tx msg fence first).
{ intros own R;exists own;split;auto.
}
destruct(YiVU cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r Cs Root Here Mx Fr Gap Enter Body Fl Before After(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as((((_&Stored&_) &_) &_) &Step).
assert(Empty:Yfm e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
exact(conj(conj(conj(conj Empty Cz)(conj Stored(Ycg e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.
Lemma YklL {ow} sel ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yda cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->forall q,YeR ev rec q ->Ye9 ev rec q ->cellP e ev rec q(memory e q) ->YiVk cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qc0.account_snapshot e x bs tx).
assert(Shift:forall x z,Ypj x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap);split.
- exact(YuB cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- destruct D0 as((_&Dom&Byte&Below) &_).
exact(Ycg e x z bs tx Snap(Y4g cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)).
}
refine(Yga5 e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiVl cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgX YjF _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YklK cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfm e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(Yjh e bs tx)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma YklM {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yda cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Yda cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qc0.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target pre r Run Flow.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity.
}
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))).
}
destruct(YkL e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.YdC in Alias;change(dimword 64)with 18446744073709551616 in*;lia.
}
destruct(YklL sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)as(((_&Stored&Snap) &_) &_).
exact(conj Stored(Ycg a e pre bs tx(Yd5 a a e bs tx Ea(Yjh a bs tx))Snap)).
Qed.
End TrackCache.
End QdMd.
Module QdMe.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QB3 QIP QdA QZ QT QcLu QcLx QcLz QcM3 Qod Qan QaF Qaa Qao Qgo Q49 Qqh QQ Qa9 Qac QSp Qai Qaq QJ QbD QcQy QcPK QY QN Qkl QG Qak.
Import SourceSemantics Parameters.
Import extra.
Import QcR1. Import QXu QdMb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklN {ow} sel q input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->YcR(creation_prefix false)e(YiKJ e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Index&Pack) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(YklJ input ctxt s0 k lower a u e x ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi62 start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter').
}
destruct(YEU a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6S start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yi1 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yi6N input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YKd input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time).
}
assert(Empty:Yfm e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- refine(YiV e x z _ _ _ _ _ sel Pack _).
refine(YiV x c z _ _ _ _ _ sel(Ypo x c _ _ _ _ _ sel eq_refl)_).
exact(YiG3 sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(Yxg bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QdMe.
Module QdMf.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QCi QB3 QbYy Qc1u Qbbr QIP Qbcq QFa QI2 QN5 QcM3 QkX QdZ Qan QaF Qao Qgo Qfs Qcr Q49 Qbn QQ Qa9 Qac Qai QJ QcR0 QcR1 QcQy Q6p QY QN QG Qp7 Qa6.
Import SourceSemantics Parameters.
Import extra.
Import QcR2. Import QdMe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklO {ow} sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->forall q,YeR ev rec q ->Ye9 ev rec q ->cellP e ev rec q(memory e q) ->YiKJ e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ YlP e x bs tx msg fence first sel).
assert(Shift:forall x z,Ypj x z ev ->Layout x ->Layout z).
{ intros x z D0(Ix&Lx);split.
- exact(YgS4 x z _ _ _ _ _ _ _ _ _ _ _ _(proj1 D0)Ix).
- exact(YiV e x z _ _ _ _ _ sel Lx(YhOV x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))).
}
refine(Yga5 e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiKK e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgX YjF _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(YiKO sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YklN sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfm e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia.
}
exact(conj(conj(conj(conj Empty Cell)(conj Ix(Ypo e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma YklP {ow} sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->YPV e pre ev/\record_words e pre rec/\ Yd7 pre bs pl rows n bo arr tx log builder msg fence first/\ YlP e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(YklO sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(YkL e ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.YdC in Alias;change(dimword 64)with 18446744073709551616 in*;lia.
}
destruct(Watch _ Cls Hand Cell)as(((_&Result) &_) &Words).
exact(conj Words Result).
Qed.
End QdMf.
Module QdMg.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB3 QIP QdA QFa QcM3 Qaw QdU Qan QaF QbE Qah Qgo QbEx Qcr Qbn Qsr Qpx Qqh QQ Qbz Qac Qai QJ Qab Qaj QcQw Qfs Q6p QcR2 QcQu QeC QY QN QG Qp7 Qar.
Import SourceSemantics Parameters.
Import extra.
Import QcR3. Import QdMf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklQ {ow} root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Y1L a pre ev rec tail/\YPV a pre ev/\record_words e pre rec/\ Yd7 pre bs pl rows n bo arr tx log builder msg fence first/\ YlP a pre bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Chain pre r Run Flow.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity.
}
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))).
}
destruct(YklP(fun _ _=>True)input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells&Words&Index&Pack).
assert(Q:YPV a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
rewrite<-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _(f_equal(@Yx HostMemory.HostMemory)Ea)Cell).
}
pose proof(YiV a e pre _ _ _ _ _ _(Ypo a e _ _ _ _ _ _ Ea)Pack)as Pass.
exact(conj(YiKG a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass) (conj Q(conj Words(conj Index Pass)))).
Qed.
End QdMg.
Module QdMh.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB3 QdA QZ QT QcLu QcLx QcLy QcLz QcM3 Qod Qan QaF Qaa Qao Q49 Qqh QQ Qa9 Qac QSp Qai Qaq QJ QbD QY QN Qkl QG Qak QcLv.
Import SourceSemantics Parameters.
Import extra.
Import QcM4. Import QXu QdMb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklR {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcR(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Here x p ls rt r z At(Ix&Live)Enter Body Fl.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(YklJ input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi62 start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter').
}
split;[exact Iz|].
destruct(YEU a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6S start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
destruct Live as(Live&Slot&Msg&Links).
destruct(Yi6P ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic&Tc).
destruct(Yi6N input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(YKd input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time).
}
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(Y6Z x c msg eq_refl(Links H))))).
unfold Yl;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
split;[exact Post|].
refine(YghS bs tx msg fence first c z ev _(conj(Cells 32 ltac:(lia))_)_ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold Yl;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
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
Import QB3 QT QcLz QcM3 Qod Qan QaF Qao Q49 QQ Qa9 Qac Qai Qaq QJ QbD QY QN QG Qak.
Import SourceSemantics Parameters.
Import extra.
Import QcM4 QcNB Qdf QSS QDt QcNC. Import QdMh QXu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklS {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcR(creation_prefix false)e(YiAC e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(Ix&Live&Tables)Enter Body Fl.
pose proof(YklR input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(conj Ix Live)Enter Body Fl)as(Iz&Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YEU a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6S start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yef x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(Yi43 input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(Y1f input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Created Floor Body Time)).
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
Import QT Qky Qab QcMT QcM3 Qan QaF Qao Qcr QQ Qa9 Qai QJ Qaj QY QN QG Qp7.
Import SourceSemantics Parameters.
Import extra.
Import QdJ Qkh Qa0 Qgo QcNB QcNC Qdf QcND. Import QdMi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklT {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yb7 e tx -> (forall spec,List.In spec tx_rows ->Ygy e tx spec) ->forall en,reached(YfG d)e YbU en ->Yb7 en tx/\ forall spec,List.In spec tx_rows ->Ygy en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(YZN d e en(proj1 M)At)as(pre&Run&Frame).
pose proof(proj1(proj2 Seed))as(Ix&_).
assert(Initial:YiAC e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))).
}
assert(Post:YiAC e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(YiAF e ev rec bs pl rows n bo arr tx log msg fence first builder start d false C Root M Floor Fr Gap Scratch _ e None pre(reached_root _ _)Initial Run Logic.I).
intros ->site args Here.
exact(YklS input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here).
}
exact(proj2(proj2(Yef pre en bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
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
Import QB3 QT QcLu Qky QcM4 QU QgL Qbcq QcMV Qkl QZ Qab QcMT QcMY QcLy QcMZ QcM3 Qan QaF Qao Qcr Q49 Qqh QQ Qa9 Qai QJ QbD Qaj QY QN QG Qp7 QcLv.
Import SourceSemantics Parameters.
Import extra.
Import Q2E QdJ Qkh Qa0 Qgo QcNA. Import QdMh QdMb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklU {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall en,reached(YfG d)e YbU en ->Yb7 en tx/\ forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yej(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ forall en,reached(YfG d)e YbU en ->Yi8m en/\ (Yl e ev 168=Yl e msg 152 ->YK3 a en ev bs tx msg fence first) /\ Yi63 e en msg/\ exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8l start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(YklJ input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi62 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YZN d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6i e ev rec bs pl rows n bo arr tx log msg fence first builder start d early C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(YklR input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here).
}
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi6P ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y6Z pre en msg Frame(Links H))|].
refine(Yi8a e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))).
}
intros Link.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F&L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal).
}
change(Yl(Yj en)ev 168=Yl(Yj en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QdMk.
Module QdMl.
  Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import QZO QDC Q2f Qqh Qtb QBF QU5 Qa9F QE6 Qa3D.
Import Base.
Import QSV Qhx Qas.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import Qadp.
Import extra.
Import Qj7.
Import option.
Import panProps.
Import Qgb QvB QlD Ql8.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qcu Qeg Qo7 Qi7 QeL SiteTracker Qrl QbDO Qo3.
Import list.
Import QdL Qqo.
Import ffi.
Import QnJ QsL Qbs Qh5 Qbb Qgn QaP QXJ QbD2 Qfv QhQ Qdu Qc7 Qak Qac QbY Qfw Qa8 Qoa QLu QbD QIL Q0h QaF QaR Qa4 QLT QCI Qj4 QbL Qbd QsC Qmk QG5 Qab Qah QG Qa6 Qau Qg7 ProtectedGlobal QJ QaM Qbo QY Qao.
Import finite_map alist.
Import Qvw Qaq Qq4 Qa97 Qv2 QkC Qav QAE Qoz Qbr Qar QN QT QQ Qhz QBU Qt1 Qls QrZ QsF Qai Ql7 Qaw QRL. Import QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YklV {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(Yfxw(before_mark mark body)e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
exact(conj Bz(conj Pz(Yg9m input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)warm_safe Yg9j Body Fl Lz(proj2(proj2 Ix))))).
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
Import Parameters.
Import QT Qod QaF Qao Qbo Qah QsF QQ Qac QSp Qai QcLV Qaq QJ QY QN Qkl QG Qak QcNs QcNt.
Import SourceSemantics.
Import QcNw. Import QdMl QXu QdMb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YklW {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x))) ->YiCC(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YklV input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
exact(YiCA _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma YklX {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8L(set_locals ls(dec_clock x))) ->YiCC(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YklJ input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YKd input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yis(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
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
Import QB3 Qbfx QdA QT QcLu QcLt QcM3 Qan QaF Qao Qcr Q49 Qbn QQ Qa9 Qac QxL QcNw QTM QXn Qai QJ QcOF QcOD QRh QcOa QY QN QG Qp7.
Import SourceSemantics Parameters.
Import extra.
Import QcOb. Import QXu QdMm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YklY {ow} input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb6 e Yc1 Yc0 YG ->QcM3.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yhyt e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor).
}
refine(YiD6 msg 32 start e pre e d ev rec r(or_intror(Yhyv e msg Msg))C Root M Fr Gap _(YiD4 e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YklX input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi62 start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(YEU a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi61 start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YC3 e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YMa 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymo bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(Yghn e x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
exact(YiE6 input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QdMn.
Module QdMo.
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
Import QdA QZ QcND QcNA QcLv Qaw QbW QkJ Qan QaF Qao QbE Qah Qzy Qgo QbEx QbEy Qcr Qsr Qqh QQ Qac Qai QJ Qab Qaj Q9G QcOY QY QN Qdf QG QdJ Qkh Qa0 Qar QB3 Qky Q2E QgL QU Qbn QcOD Qp7 QcOc. Import QdMj QdMk QdMn.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YklZ {ow} input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yae a ev ->YZ a ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Yl a ev 168=Yl a msg 152 ->Ykx a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) ->forall d e,reached Yz a(YfG d)e ->Yj e=Yj a -> (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre) /\ (forall en,reached(YfG d)e YbU en ->YK3 a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Ycj en bs tx msg fence first ca/\Ykx en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity.
}
pose proof(YHT start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQC input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb6 e Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
pose proof(Yef a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(YklY input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
}
intros en AtG.
pose proof(YklT input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YklU input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfA bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link.
}
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y6Z a e msg Ea Init))))].
Qed.
End QdMo.
Module QdMp.
Import Qss.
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
Import QgL QI2 Quz Qas QT QU Qky Q5e Q2E Qxy QcLT QkJ QaF Qao Qbo QaE QaM QQ Qac Qai Qgv Qaq QJ QbX Qab Qaj QcRN QzU QcVj QcOL Qmq QfM QY QN SiteTracker QG Qay QjE Qau QcVk.
Import Ast HostMemory.
Import QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf QlN.
Import QcVi QW6 QgL QdA Qas QT Qky QcMg QaF Qao QaE QbM Qac Qai Qaq QJ QbX Qab QcRL QcTh QcOX QfM QY QN QG Qay Qlf Qau QcVj.
Import QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU Q5e QcLT Qxy QjE QU QQ QkJ Qbo QzU QcTg QcOI QcOL QaG QzS QcOY Q9G Q9q Q2E Qy3 QjN Qkm SiteTracker QvP QdMY QdMZ QgO Qh6.
Import QdMa.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Local Abbreviation nonce_only:=(Ylk[strlit "increment_nonce"]).
Local Abbreviation child_only:=(Ylk[strlit "start_child"]).
Local Abbreviation creation_calls:=(Ylk[strlit "increment_nonce";strlit "start_child"]).
Section Round.
Context(sel:word 64->N->Prop)(ws kb:word 64)(ow:option(result 64)) (input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N) (a u en o e:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ca:word 64).
Local Abbreviation start:=(set_clock k s0).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis Work:Ya6 start ws.
Hypothesis High:w2n(YD bs)+64<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis P:YA QG.entry_call start lower.
Hypothesis Site:reached QG.entry_call start Yz a.
Hypothesis R:reached Yz a YbU en.
Hypothesis DRun:evaluate(Yz,a)=(ow,u).
Hypothesis Low:lower<=clock u.
Hypothesis M:mapped en.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Seed:YK3 a en ev bs tx msg fence first.
Hypothesis Arg:Ya en(strlit "contract_address")ca.
Hypothesis Key:Ycj en bs tx msg fence first ca.
Hypothesis Link:Ykx en msg 152.
Hypothesis Journal:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Local Abbreviation Q:=(Ysc cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Hypothesis Init:Q en.
Lemma round_frame:YH ev.
Proof. destruct Seed as(? & ? & ? & ? & ? & ? & ? & ? &Fr&_);exact Fr. Qed.
Lemma round_sender:Y8q en ev bs tx msg fence first.
Proof.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa.
Qed.
Lemma round_move(x z:S):Yx z=Yx x ->reached YbU en YbU z \/mapped z ->mapped x ->be x=be en ->be z=be en ->Q x ->Q z.
Proof.
intros G Mz Mx Bx Bz Qx.
assert(Mz':mapped z)by(destruct Mz as[Rz|Mz];[exact(path_mapped _ _ _ _ M Rz)|exact Mz]).
refine(YiRj cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x z round_frame Gap G _ _ Qx).
- rewrite(proj2 Mz'),(proj2 Mx);reflexivity.
- rewrite Bx,Bz;reflexivity.
Qed.
Lemma prefix_move p s(pre z:S)target:reached YbU en p s ->evaluate(target,s)=(None,pre) ->Yx pre=Yx z ->reached YbU en p s -> (exists q,reached p s q z) ->Q pre ->Q z.
Proof.
intros Rs Run Same _(q&Rz)Qp.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(round_move pre z(eq_sym Same)(or_intror(path_mapped _ _ _ _ Ms Rz))(YI _ _ _ _ Run Ms)_ _ Qp).
- rewrite Byte;exact(reached_byte_order _ _ _ _ Rs).
- rewrite(reached_byte_order _ _ _ _ Rz);exact(reached_byte_order _ _ _ _ Rs).
Qed.
Lemma round_first c(x:S):lreach YbU en c x ->creation_calls c=true ->exists m,lreach Yhs m c x/\reached YbU en Yhs m/\Q m.
Proof.
intros L Want.
destruct generic_shape as(F1&Rej&_&_&_&_&_&_&End1&_).
destruct gc_cut1 as(C1&S1).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbU gc_t1 en c x C1 F1 Want L)as(v&pre&In&Path&Rv&Run&Same).
pose proof round_sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
assert(Qp:Q pre)by exact(YklC cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first pre None D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Init Run Logic.I).
assert(Qv:Q v)by exact(prefix_move YbU en pre v _(reached_root _ _)Run Same(reached_root _ _)(ex_intro _ _ Rv)Qp).
rewrite S1 in In,Rv.
destruct(YeE _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
- discriminate Want.
- exfalso;destruct(YZI _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want).
- pose proof(passed_skip _ _ _ _ End1 Test)as ->.
exists v;exact(conj Tail(conj(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))Qv)).
Qed.
Lemma round_reads(m:S):reached YbU en Yhs m ->forall site f args,YPy f=true ->YN site f args ->YhW(before_mark gc_m2 Yhs)m Q site f args.
Proof.
intros At site f args Name Here.
pose proof round_frame as Fr.
pose proof(proj2(Ykl6 input ctxt s0 k lower a u en m ev bs tx msg fence first D U P Site R DRun Low M round_sender At)ca Arg Key Link)as Named.
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rm.
unfold YPy in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Named as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Lk&T&Ag&C&_).
exact(YiRv cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args Before After Mm Fr Gap Lk T Ag C Here).
- apply bool_decide_spec in A;subst f.
exact(YklD cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site Rm DRun Low Mm Fr Gap Named Here).
- apply bool_decide_spec in B;subst f.
exact(YklE cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site Rm DRun Low Mm Fr Gap Named Here).
Qed.
Lemma round_second c(x:S):lreach YbU en c x ->creation_calls c=true ->exists m,Q m/\((lreach gc_col m c x/\reached YbU en gc_col m) \/(lreach Yc4 m c x/\reached YbU en Yc4 m)).
Proof.
intros L Want;destruct(round_first c x L Want)as(m&Lm&Rm&Qm).
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct generic_shape as(_&_&F2&_&_&_&_&_&_&End2&_).
destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yhs gc_t2 m c x C2 F2 Want Lm)as(v&pre&In&Path&Rv&Run&Same).
assert(Qp:Q pre).
{ refine(YiRo cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None YPy(proj1(proj2(proj2 YiDH)))Mm round_frame Gap Qm _ Run Logic.I);exact(round_reads m Rm). }
assert(Qv:Q v)by exact(prefix_move Yhs m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)Qp).
rewrite S2 in In,Rv.
pose proof(reached_trans _ _ _ _ _ _ Rm Rv)as Rb.
exists v;split;[exact Qv|].
destruct(YeE _ _ _ _ _ In)as[(-> &_)|[Arm|(z&Test&Tail)]].
- discriminate Want.
- left;destruct(YZI _ _ _ _ Arm)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Rb(seq_left_run _ _ _))(Ytz _ _ _ _ Down))as Rw.
inversion Down;subst;destruct(negb _)in Later,Rw;[exact(conj Later Rw)|].
exfalso;exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want).
- right;pose proof(passed_skip _ _ _ _ End2 Test)as ->.
exact(conj Tail(reached_child _ _ _ _ _ _ Rb(seq_right_run _ _ _ _ Test))).
Qed.
Lemma round_contract branch(h:S):reached YbU en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YI8 h child msg.
Proof.
intros At Kind;refine(YklF msg input ctxt s0 k lower a u en h branch D U P Site R DRun Low M At Kind _).
intros w s Hit Warm.
refine(YiE0 msg a w s ev(path_mapped _ _ _ _ M Hit)_ Warm).
exact(proj2(YklG input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R DRun Low M Seed Hit)ca Arg Key Link).
Qed.
Lemma nonce_path(m x:S):lreach Yc4 m Y12 x ->Q m ->reached YbU en Yc4 m ->lreach(before_mark Yto Yc4)m Y12 x/\Q x.
Proof.
intros L Qm Rm.
destruct generic_shape as(_&_&_&_&_&_&_&F3&_&_&Cut&_&Plain).
destruct(cut_state nonce_only nonce_cut ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ m Y12 x Cut F3 eq_refl L)as(v&pre&In&Path&Rv&Run&Same).
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct(nonce_first false v Y12 x _ In(conj eq_refl eq_refl))as(_& ->).
split.
- set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(caller_path nonce_cut(YOG false)v(Dec(strlit "reservoir")One slot(Seq store(YOG false)))m)in Path.
inversion Path as[|k1 sh1 e1 b1 s1 v1 Off1 V1 Sh1 P1| |];subst.
inversion P1 as[Bad| |a2 b2 s2 z2 Off2 Run2 P2|];subst;try discriminate Bad.
inversion P2 as[| |a3 b3 s3 z3 Off3 Run3 P3|];subst;try discriminate Off3.
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq Y12(before_mark Yto(nonce_tail false)))))m Y12 z2).
eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|apply l_dec;[exact V1|exact Sh1]]|apply l_seqr;exact Run2]|apply l_seql].
- refine(prefix_move Yc4 m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)_).
refine(YiRo cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None(fun _=>false)Plain Mm round_frame Gap Qm _ Run Logic.I).
intros site f args Bad;discriminate Bad.
Qed.
Theorem creation_nonce_site c(x:S)args p ls rt:lreach YbU en c x ->YN c(strlit "increment_nonce")args ->QJ.entry_call x(strlit "increment_nonce")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros L Here Enter.
pose proof round_frame as Fr.
pose proof(sender_nonce_destroys cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site R DRun Low M Fr Gap)as Nonce.
destruct(round_second c x L(Yu7[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl))as(m&Qm& [(In&Rm)|(In&Rm)]).
- destruct generic_shape as(_&_&_&_&_&_&_&_&_&_&_&Col&_).
pose proof In as In2;rewrite Col in In2.
destruct(nonce_first true m c x args In2 Here)as(-> & ->).
exact(Nonce gc_col m gc_col(or_introl(conj eq_refl eq_refl))Rm Journal(round_contract _ _ Rm(or_introl eq_refl))Y12 args Here m p ls rt In Qm Enter).
- assert(c=Y12)as ->.
{ destruct generic_shape as(_&_&_&_&_&_&_&F3&_&_&Cut&_).
destruct(cut_state nonce_only nonce_cut ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ m c x Cut F3(Yu7[strlit "increment_nonce"]_ _ _ Here eq_refl)In)as(v&pre&Arm&_).
exact(proj1(nonce_first false v c x args Arm Here)). }
destruct(nonce_path m x In Qm Rm)as(Route&Qx).
exact(Nonce Yc4 m _(or_intror(conj eq_refl eq_refl))Rm Journal(round_contract _ _ Rm(or_intror eq_refl))Y12 args Here x p ls rt Route Qx Enter).
Qed.
Theorem creation_child_site c(x:S)args:lreach YbU en c x ->YN c(strlit "start_child")args ->c=Yit/\Q x/\Ywv x msg/\reached YbU en Yit x.
Proof.
intros L Here.
pose proof round_frame as Fr.
pose proof(Yu7[strlit "start_child"]_ _ _ Here eq_refl)as Want.
destruct(round_second c x L(Yu7[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl))as(m&Qm& [(In&Rm)|(In&Rm)]).
{ exfalso;destruct generic_shape as(_&_&_&Fc&_);exact(free_site child_only _ _ _ _ Fc In Want). }
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct(round_contract _ _ Rm(or_intror eq_refl))as(child&Packet).
assert(Facts:exists child,YI8 m child msg)by(exists child;exact Packet).
pose proof(YklH cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site R DRun Low M Fr Gap Yc4 m _(or_intror(conj eq_refl eq_refl))Rm Journal Facts)as Inc.
destruct generic_shape as(_&_&_&_&_&_&F4&_).
destruct(cut_state child_only Yto ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ m c x sc_cut F4 Want In)as(v&pre&Arm&Path&Rv&Run&Same).
assert(Qp:Q pre).
{ refine(YiRo cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None YUY YiDR Mm Fr Gap Qm _ Run Logic.I).
intros site f ar Name Hc;unfold YUY,YRq in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site ar Hc).
- exact(YklI cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first Yto Yc4 site ar D Before After U P Site(reached_trans _ _ _ _ _ _ R Rm)DRun Low Fr Gap Hc). }
assert(Qv:Q v)by exact(prefix_move Yc4 m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)Qp).
assert(Eq:c=Yit/\x=v).
{ destruct(YeE _ _ _ _ _ Arm)as[(-> &_)|[Go|(z&_&Bad)]].
- contradiction Here.
- refine(lone_call _ _ _ _ _ _ _ Go);exact Logic.I.
- exfalso;exact(free_site child_only(panLang.Return(panLang.Const(n2w 1)))_ _ _ eq_refl Bad Want). }
destruct Eq as(-> & ->).
assert(args=Yfxf)as ->by exact(eq_sym(proj2 Here)).
split;[reflexivity|split;[exact Qv|split]].
- pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1(proj1(proj1 Qm))))as St.
pose proof(proj1(proj1 St))as Active.
unfold YF in Named,Active;rewrite Active in Named;injection Named as<-.
assert(Late:late_run lower Yz a)by(intros r0 t0 E;rewrite DRun in E;injection E as _<-;exact Low).
exact(site_contract_for msg input ctxt s0 k lower a m v ev rec Yit D U P Site(reached_trans _ _ _ _ _ _ R Rm)Late Packet St In(conj eq_refl eq_refl)).
- exact(reached_trans _ _ _ _ _ _ Rm(Yaa _ _ _ _ In)).
Qed.
End Round.
End TrackCache.
End QdMp.
Module QdMq.
Import QcVi Qss.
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
Import Qbw QW6 QgL QwQ QdA Qez Qas QT QU Q2E QcMg Q9q QaF Qao QsF QQ QbM Qac Qai Qaq QJ QbX Qab Q9G QcTW QcRL QzU QcTh QcOX Qmq QcOY QY QN Qdf SiteTracker QG Qay.
Import Qlf QjE Qau.
Import SourceSemantics.
Import QcVj QdLM QgO Qh6 QdLI QcVi QcVq.
Import Parameters SourceSemantics.
Import QgL QwQ QbfY Qez Qas QlV QZ QcLI QD4 QcLQ Qan QaF QQ QbM Qac Qai QJ QbX QY QN Qdf QG Qay Qlf QjE QcVr.
Import QbfB QbfV QdA SiteTracker QjN Qkm Qaq QdMa QdMZ QdLM QgO Qh6 QdLI QsF Qaf QD8 Qab QU QcLH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Example Ykla:YgM=If(match YgM with If g _ _=>g|_=>panLang.Const(n2w 0)end)YggF panLang.Skip/\ YggF=Seq Yggv(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))Yggx).
Proof. split;reflexivity. Qed.
  Theorem new_nonce_path(s x:S)c m ca args:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yl s m 32=panSem.Word ca ->lreach YgM s c x ->YN c(strlit "increment_nonce")args ->exists a b c0 v,Yj a=Yj s/\Yi4Q s ca(Yh guestFn_destroy_storage)a b/\ Yj c0=Yj b/\Yi4Q s ca(Yh guestFn_mark_account_created)c0 v/\ Yj x=Yj v/\Ya x(strlit "target")ca/\args=[Var Local(strlit "target")].
Proof.
intros C Cm Kind Cell L Here.
assert(Site:reached YgM s YggF s).
{ eapply reached_child;[apply reached_root|].
unfold YgM;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>exact(branch_run g a b s(n2w 1)ltac:(cbn[eval];rewrite Kind;reflexivity))end. }
rewrite(proj1 Ykla)in L.
destruct(YE3 _ _ _ _ _ _ L)as[(-> &_)|(g&_&L1)];[contradiction Here|].
destruct(negb _)in L1;[|exfalso;exact(YfU _ _ _ _ _ _ L1 Here ltac:(vm_compute;reflexivity))].
rewrite(proj2 Ykla)in L1.
destruct(YeE _ _ _ _ _ L1)as[(-> &_)|[Bad|(u&Snap&L2)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(Yggy _ _ _ C Cm Snap)as(Eq&M).
destruct(YmG _ _ _ _ _ _ _ L2)as[(-> &_)|(v0&Arg&Sh&L3)];[contradiction Here|].
assert(v0=ValWord ca)as ->.
{ destruct(YZ0 _ _ _ _(Ybg _ _ _(n2w 32)M)Arg)as(w& -> &Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem;unfold Yl in Cell;congruence. }
set(y0:=set_var(strlit "target")(ValWord ca)u)in L3.
assert(Target:Ya y0(strlit "target")ca)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:reached YgM s Yggx y0).
{ refine(reached_trans _ _ _ _ _ _ Site _);rewrite(proj2 Ykla).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Snap))(dec_run _ _ _ _ _ _ Arg Sh)). }
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[Bad|(y&Delete&L4)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
destruct(YeE _ _ _ _ _ L4)as[(-> &_)|[Bad|(w&Mark&L5)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(Ygh0 y0 y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca(YJ _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(Ygh0 y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca(YJ _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c0&d&v' &Q&E&Adr&Mk&F&Tw).
assert(Last:c=Yggw(strlit "increment_nonce") /\x=w)by(refine(lone_call _ _ _ _ _ _ _ L5);exact Logic.I).
destruct Last as(-> & ->).
exists a,b,c0,d;split;[exact(eq_trans A Eq)|split;[|split;[exact(eq_trans E B)|split;[|split;[exact F|split;[exact Tw|]]]]]].
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- cbn in Here;destruct Here as[_ H];congruence.
Qed.
Section TrackCache.
Context(cacheTag:Ygj).
Theorem new_account_nonce {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s:S)c x args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Ycj s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->Yda cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->lreach YgM s c x ->YN c(strlit "increment_nonce")args ->QJ.entry_call x(strlit "increment_nonce")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Seed L Here Enter.
destruct(YYc input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
destruct(new_nonce_path s x c m ca args(proj1 M)Cm Kind Cell L Here)as(a&b&c0&v&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E&Target& ->).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Visit:reached Yz d p(set_locals ls(dec_clock x))).
{ exact(reached_trans _ _ _ _ _ _ Rd(reached_child _ _ _ _ _ _(Yaa _ _ _ _ L)(YPs x c _ _ p ls rt Here Enter))). }
assert(Late:late_run lower p(set_locals ls(dec_clock x))).
{ intros r0 t0 Run;pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Run)as Bound;lia. }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as Mx.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoH s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3x input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoH b c0 bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUF c0 v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yci c0 v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YiW1 cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&_).
destruct(YiW0 cacheTag c0 v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark(pinned_frame cacheTag b c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&_).
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(one_local _ _ _ _ _ _ _ _ Fn Lookup)as Only;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Target in Args;injection Args as<-.
set(e:=set_locals ls(dec_clock x))in*.
assert(Ev:Yj e=Yj v)by exact E.
destruct(YoH v e bs pl rows n bo arr tx log builder msg fence first ca Ev Tv Kv)as(Te&Ke).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Visit(proj1 journal_globals_fixed))Jd).
assert(Shaped:amount_shaped e).
{ split;[|split];intros v1 V.
- pose proof(Only(strlit "amount")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "amount")=Some v1)in V;congruence.
- pose proof(Only(strlit "h")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "h")=Some v1)in V;congruence.
- exact(code_hash_word input ctxt s0 k _ e D(reached_trans _ _ _ _ _ _ Root Visit)v1 V). }
exact(nonce_pinned_destroys cacheTag sel ws kb input ctxt s0 k d e ca lower bs pl rows n bo arr tx log buf msg fence first D Work HighLog Root Visit U P Mx Shaped Te Arg(or_intror Ke)Je Floor Late(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ev Pv)).
Qed.
End TrackCache.
End QdMq.
Module QdMr.
  Import QcVi QcVq.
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
Import QgL Qas QlV QZ QU QcLH QD4 QcLQ Qan QaF QbM Qac Qai QJ QbX QN Qdf QG Qay QcVr.
Import QbfB QbfV SiteTracker QjN Qkm QzL Qlf QjE QQ.
Import Qaq Qab QgO.
Open Scope N_scope.
  Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklb(s:S)m c x args:code s=Yi ->Ya s(strlit "cm")m ->lreach YgM s c x ->YN c(strlit "destroy_storage")args ->Yj x=Yj s.
Proof.
intros C Cm L Here.
assert(In:lreach YggF s c x).
{ change YgM with(If(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))YggF panLang.Skip)in L.
destruct(YfQC _ _ _ _ L)as[(-> &_)|(q&y&Dn&More)];[contradiction Here|].
inversion Dn;subst.
match type of More with lreach(if ?t then _ else _)_ _ _=>destruct t end;[exact More|exfalso;exact(YfU _ _ _ _ _ _ More Here ltac:(vm_compute;reflexivity))]. }
change(YggF)with(Seq Yggv(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))Yggx))in In.
destruct(YeE _ _ _ _ _ In)as[(-> &_)|[Bad|(u&Snap&L2)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(Yggy _ _ _ C Cm Snap)as(Eq&_).
destruct(YmG _ _ _ _ _ _ _ L2)as[(-> &_)|(v&_&_&L3)];[contradiction Here|].
change(lreach(Seq(Yggw(strlit "destroy_storage"))(Seq(Yggw(strlit "mark_account_created"))(Yggw(strlit "increment_nonce"))))(set_var(strlit "target")v u)c x)in L3.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[Now|(z&_&L4)]];[contradiction Here| |exfalso;exact(YfU _ _ _ _ _ _ L4 Here ltac:(vm_compute;reflexivity))].
destruct(YfQC _ _ _ _ Now)as[(_& ->)|(q&y&Dn&_)];[exact Eq|exfalso;inversion Dn].
Qed.
Theorem Yklc {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s:S)c x args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Ycj s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->Yda cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->lreach YgM s c x ->YN c(strlit "destroy_storage")args ->QJ.entry_call x(strlit "destroy_storage")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Seed L Here En e In.
destruct(YYc input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
pose proof(Yklb s m c x args(proj1 M)Cm L Here)as Fr.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ykhq x args p ls rt(proj1 Mx)En)as(-> &a&A).
destruct(Qqf.YjOv(set_locals ls(dec_clock x))_ e(proj1 Mx)In ltac:(vm_compute;reflexivity))as(_& ->).
destruct(Qlf.pinned_frame cacheTag s(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Fr Seed)as(_&item&address&inner&_&_&_&_&Rows&_).
assert(My:mapped(set_locals ls(dec_clock x)))by exact Mx.
exact(Ykht(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a My Rows A).
Qed.
End TrackCache.
End QdMr.
Module QdMs.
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
Import QgL QwQ QJn QbfY Qez QlV QZ QcLI QcLP QcLQ QaF Qao QbO2 Qkg Qte QQ QbM Qac Qai QJ Qab QY QN Qkl QG Qad QcLX QcLW QD4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ykld {ow} input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->Yi4l s ->qbb o ev rec s ->evaluate(YgM,s)=(None,z) ->qbb o ev rec z/\Yl z ev 112=Yl s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&T&J&Floor&Cm&Kind&Cell&K)I Pre.
destruct(Yi4S s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(YoH s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3x input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&_&High&_).
destruct(YoH b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUF c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&_).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoH v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya8 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:Yi4N e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd)Floor)))).
}
destruct(Yfq s ev rec(proj1(proj1 I)))as(sp&_&Bound&Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n Yy)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia].
}
assert(Ie:qbb o ev rec e).
{ refine(YDs o s e ev rec Fe Gap _ Preserve(proj1 I)(proj2 I)).
+intros key In.
rewrite(f_equal globals E:globals e=globals v), (YggK c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (YggK a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(YhJ o f z ev rec F(Yi4O input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie)).
- rewrite(f_equal(fun state=>Yl state ev 112)F:Yl z ev 112=Yl f ev 112).
refine(Yi4i(Some s)input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie _).
refine(Yi4g(Some s)s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QdMs.
Module QdMt.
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
Import QgL QwQ Qc2N QIP QFl QbfY Qez QlV QZ QU QcLI QD4 QcLQ Qan QaF QQ QbM Qac Qai QJ QcR6 QY QN Qdf QG QcR7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ykle {ow} bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Ycj s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgM,s)=(None,z) ->YlP s z bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi4S s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(YoH s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3x input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoH b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUF c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoH v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya8 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(YhPC c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(YiKf input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as Nonce.
refine(YiV s e z _ _ _ _ _ _ _(YiV e f z _ _ _ _ _ _ Nonce(Ypo f z _ _ _ _ _ _ F))).
assert(Move:YsS s e bs tx msg fence first).
{ refine(Yq2 s a e _ _ _ _ _(YwG s a _ _ _ _ _ A)_).
refine(Yq2 a b e _ _ _ _ _(proj2 Step)_).
refine(Yq2 b c e _ _ _ _ _(YwG b c _ _ _ _ _ B)_).
exact(Yq2 c v e _ _ _ _ _ Marked(YwG v e _ _ _ _ _ E)).
}
intros X Rx;destruct(Move X Rx)as(Re' &W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End QdMt.
Module QdMu.
  Import QcVi QcVq Qc0.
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
Import QgL QwQ QbfY Qez Qas QlV QZ QU QcLI QcLH QD4 QcLQ Qan QaF QQ QbM Qac Qai QJ QbX QY QN Qdf QG Qay Qlf QjE QcVr.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yklf {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Ycj s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgM,s)=(None,z) ->Yda cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(YYc input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
destruct(Yi4S s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(YoH s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3x input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoH b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUF c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoH v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya8 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
destruct(YiW1 cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&Ab).
destruct(YiW0 cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&Av).
destruct(YiVf cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r D Work HighLog Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia) (pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf&Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(Ycg s a b bs tx(Yd5 s s a bs tx A(Yjh s bs tx))Ab)as Sb.
pose proof(Ycg s c v bs tx(Yd5 s b c bs tx B Sb)Av)as Sv.
exact(Yd5 s f z bs tx F(Ycg s e f bs tx(Yd5 s v e bs tx E Sv)Af)).
Qed.
End TrackCache.
End QdMu.
Module QdMv.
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
Import QgL QwQ QJn QdA Qb3 QbfY Qez QlV QZ QU QcLI QDt QD4 QAO QcLQ QIQ Qan QaF Qao QQ QbM QcN0 Qac Qai QJ QcNP QY QN Qdf QG Qad Qat QzS.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yklg {ow} bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(ow,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Ycj s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgM,s)=(None,z) -> (forall a,YC msg 176 a ->memory z a=memory s a) /\ Ybu z bs pl rows n bo arr tx log builder msg fence first/\ Ycj z bs tx msg fence first ca/\Ycb s z bs tx msg fence first/\ Y1g s z/\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi4S s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J.
}
destruct(YoH s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3x input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoH b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUF c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoH v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya8 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:Y1g s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v), (YggK c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (YggK a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity.
}
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(Yi9f input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep&Tf&N).
pose proof(proj2(Yi45 input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(YoH f z bs pl rows n bo arr tx log builder msg fence first ca F Tf(Yci e f _ _ _ _ _ _ N Ke))as(Tz&Kz).
assert(All:Ycb s z bs tx msg fence first).
{ intros owns R.
apply(Ya4 f z _ _ _ _ _ F),N,(Ya4 v e _ _ _ _ _ E),Keep, (Ya4 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya4 s a _ _ _ _ _ A owns R))).
}
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C), (f_equal memory E:memory e=memory v),(MarkKeep addr C), (f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f), (Yi4J e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yy)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v), (Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End QdMv.
Module QdMw.
  Import Qss.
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
Import QgL QwQ Qbff QIP Qez Qas QZ Qhh QU QcLH QD4 QcLZ Qxy QaF Qaa Qao Qah QaE Qte Qsr QQ QcOQ Qac Qai QzQ QJ QbX Qab QH6 QcR6 QcR7 QzU Q4h QcVr QcOR QzS QY QN Qkl QG QF9 Qay Qar Qlf QjE Qau QcVs. Import QdMs QdMt QdMu QdMv.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End TrackCache.
End QdMw.
Module QdMx.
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
Import QbfP QlV QcOP QCA QxG QcN0.
Import QCT QHh QHj QEk QdA Qb3 QT Qag Qcf QiS QbK Qbj QbM Qaf Qmq QKr QKs QKj QKt Qfp Qs4 Qae.
Import Qss QgL QwQ Qbff Qez Qas QZ Qhh QU QD4 QcLZ Qxy QaF Qaa Qao Qah QaE Qte Qsr QQ QcOQ Qac Qai QJ QbX Qab QH6 QcR6 QcR7 QzU Q4h QcVr QcOR QzS QY QN Qkl QG Qay Qar Qlf QjE Qau QcVs.
Import QbfB QbfC SiteTracker QjN Qkm Qav QdC QvP QdMa QKI QdMq QdMr QKO QdMs QdMt QdMu QdMv QdMw QgO Qh6 Qqf QDr QcF QzY Qpf QJM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
  Local Abbreviation root:=(Yh guestFn_start_child).
Definition body_names:=List.map strlit["destroy_storage";"increment_nonce";"frame_start"].
Definition body_reach:=Eval vm_compute in List.map strlit["state_snapshot";"mark_account_created";"frame_open"]++Yn3(Yh guestFn_mark_account_created)++Yn3(Yh guestFn_frame_open).
Definition frame_reach:=Eval vm_compute in strlit "frame_exception"::Yn3(Yh guestFn_frame_exception).
Example body_closed:forallb(YaF Yls(in_list body_reach))(functions guestAst)=true/\ excludes_site Yls(fun f=>in_list body_names f||in_list body_reach f)root=true.
Proof. vm_compute;split;reflexivity. Qed.
Example frame_closed:forallb(YaF Yls(in_list frame_reach))(functions guestAst)=true/\ excludes_site Yls(fun f=>in_list[strlit "frame_prologue"]f||in_list frame_reach f)(Yh guestFn_frame_start)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma named_one names f:in_list names f=true ->List.In f names.
Proof. unfold in_list;intros H;apply existsb_exists in H as(g&I&E);apply bool_decide_spec in E;now subst f. Qed.
Section TrackCache.
Context(cacheTag:Ygj).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem frame_start_destroys(entry:S):code entry=Yi -> (forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->cheap_destroys prologue en) ->cheap_destroys(Yh guestFn_frame_start)entry.
Proof.
intros C Step d At.
destruct(YjR Yls(in_list[strlit "frame_prologue"])(in_list frame_reach)(proj1 frame_closed)(Yh guestFn_frame_start)entry _ d C(proj2 frame_closed)At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
destruct(named_one _ _ N)as[<-|[]].
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(b=prologue)as ->.
{ rewrite(Qcf.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity. }
exact(Step _ Ry E d In).
Qed.
Theorem start_child_destroys {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ysc cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywv w msg ->QJ.entry_call w(strlit "start_child")Yfxf p ls rt ->cheap_destroys p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yit w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6k w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QbfP.create_args=Some vs)in A.
cbn[QbfP.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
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
set(s:=YiP en0).
assert(Frame:Yj s=Yj w)by reflexivity.
assert(Seed:Yi9i s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YoH w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yci w s _ _ _ _ _ _(Ya4 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YiP,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDi w s msg Frame Seed Launch)as Start.
destruct(YXa s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
intros d To.
destruct(YjR Yls(in_list body_names)(in_list body_reach)(proj1 body_closed)root en0 _ d(proj1 Men)(proj2 body_closed)To ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls1&rt1&N&Lx&Here&En&In).
assert(Want:start_calls c=true).
{ apply(Yu7 _ c f args Here);destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
-   pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgM s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]].
+exact(Yklc cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s c x args b ls1 rt1 D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Bs Lp Here En d In).
+exact(new_account_nonce cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s c x args b ls1 rt1 D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Bs Lp Here En d In).
+exfalso;exact(YfU _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   assert(f=strlit "frame_start")as ->.
{ destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]];[| |reflexivity];exfalso;exact(YfU _ _ _ _ _ _ Lz Here ltac:(vm_compute;reflexivity)). }
clear N Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgM s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y9N en0 z).
{ apply YggH;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YgM,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YgM Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiW z(strlit "csnap"::YfT)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4l s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ykld input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhJ e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ykle bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yklg bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfq s ev rec(proj1(proj1(YhJ e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yklf cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YZz input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yl;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Lz))as At.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoH z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Lz)).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yo by lia;lia]. }
assert(ReadZ:Yct bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yci s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(Yfc z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Yda cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YIX cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZA key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(frame_start_destroys entry(proj1 Mx)_ d In).
intros en1 Pro Eq1.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit AtB)Pro)as Vp.
assert(Cells1:forall q i,Yl en1 q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
destruct(YoH entry en1 bs pl rows n bo arr tx log builder msg fence first ca Eq1 Te Ke)as(T1&K1).
refine(prologue_destroys cacheTag buf ws sel kb input ctxt s0 k lower en1 child m bs pl rows n bo arr tx log msg fence first sender ca D U P(reached_trans _ _ _ _ _ _ Root Vp)Work(pinned_frame cacheTag entry en1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq1 Placed)_ _ Fc(eq_trans(Cells1 _ _)Link)T1 ltac:(rewrite G1;exact JournalE)(eq_trans(Cells1 _ _)Sent)(eq_trans(Cells1 _ _)To2) (YFG _ _ _ _ _ _ _(YgL entry en1 _ _ _ _ _ sender(Ya4 entry en1 _ _ _ _ _ Eq1)SenderEntry)) (YFG _ _ _ _ _ _ _(or_intror K1))).
+intros r8 t8 Run;pose proof(Ya8 _ _ _ _ _ _ _ _ Vp Body Run)as Low1;lia.
+change(FLOOKUP(globals en1)(strlit "ev")=Some(ValWord child));rewrite G1;exact Act.
Qed.
End TrackCache.
End QdMx.
Module Qt3.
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
Import Qss QXM QgL Qyp QFa QI2 QZ QcMT Qfs Qte Qsr Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p QjE Qau Qqd QnK Qan Qa4 Qao QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm QhP Qha QY QjB QT QvL Qsp QfJ QwV Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QeC QN QG Qp7 Qar.
Import QdJ Qaf QIP QzU Qc0 Qlf Qkh Qa0 QkJ QcOF Qky Qxy QzS Q2E Qay Qqf Qav SiteTracker QcF QdMd QdMg QdMo QvP QdMp QdMx Qlm QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Definition handler_names:=[strlit "generic_create"].
Definition creation_names:=[strlit "increment_nonce";strlit "start_child"].
Definition skipped_names:=[strlit "generic_create";strlit "increment_nonce";strlit "start_child"].
Fixpoint clean(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|Datatypes.S n=>match todo with[]=>seen|f::rest=>if in_list seen f||in_list skipped_names f then clean n seen rest else clean n(f::seen)(ep_callees(match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end)++rest)end end.
Definition handler_reach:=Eval vm_compute in clean 4000[](ep_callees(YfG true)++ep_callees(YfG false)++ep_callees YbU).
Example handler_closed:forallb(YaF Yls(in_list handler_reach))(functions guestAst)=true/\ excludes_site Yls(fun f=>in_list handler_names f||in_list handler_reach f)(YfG true)=true/\ excludes_site Yls(fun f=>in_list handler_names f||in_list handler_reach f)(YfG false)=true/\ excludes_site Yls(fun f=>in_list creation_names f||in_list handler_reach f)YbU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:Ygj).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_destroys {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->Yj e=Yj a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yl a ev 168=Yl a msg 152 ->Ykx a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) ->Yda cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->cheap_destroys(YfG d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle t To.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ok:excludes_site Yls(fun f=>in_list handler_names f||in_list handler_reach f)(YfG d)=true)by(destruct d;[exact(proj1(proj2 handler_closed))|exact(proj1(proj2(proj2 handler_closed)))]).
destruct(YjR Yls(in_list handler_names)(in_list handler_reach)(proj1 handler_closed)(YfG d)e _ t(proj1 Me)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&N&L&Here&Enter&In).
destruct(named_one _ _ N)as[<-|[]].
pose proof(Yaa _ _ _ _ L)as Rc.
assert(b=YbU)as ->.
{ rewrite(Qcf.entry_body caller _ _ _ _ _(YJ _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbD _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZN d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(YklQ root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YklZ input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(YklM cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Ysc cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yd5 a pre en bs tx Eq Spre))].
refine(conj(YhJ e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiV a pre en _ _ _ _ _ _ Pass(Ypo pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(YjR Yls(in_list creation_names)(in_list handler_reach)(proj1 handler_closed)YbU en _ t(proj1 Men)(proj2(proj2(proj2 handler_closed)))In ltac:(vm_compute;reflexivity))as(f&c1&x&args1&b&ls1&rt1&N1&L1&Here1&Enter1&In1).
destruct(named_one _ _ N1)as[<-|[<-|[]]].
- exact(creation_nonce_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 b ls1 rt1 L1 Here1 Enter1 t In1).
- destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=Yfxf)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_destroys cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 t In1).
Qed.
End TrackCache.
End Qt3.
Module Qyb.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpM Qdu Qlf QjE Qau QBp QwY Qje Qbs Qss QHh QHj QEk Qas QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM Qcf QcF Qxj QDr.
Import Qaq SiteTracker Qpf Qs4 QzY QCT.
Import Qar QvP QKO QgO Qh6 QJI.
Import QtG QaM MessageFields Qa6.
Import QaY.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA Qb3 QIV QD4 QIQ QKZ Qbj Qah Quh QbM Qac QxL Qai QJ Qab QzS QY Qnl Qdf QG Qae Qba.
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
Import Qao QQ Qaa QKI Qk4 Qkm QjN Quc QCA QxG QzQ Qhh QlV Qpz QJL Qqp Qjr QBw.
Import Quc QCA QxG QzQ Qhh QlV Qpz QJL Qqp Qjr QBw QTT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=QtG.child_msg_site.
  Lemma low_frame cacheTag(x z:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:memaddrs z=memaddrs x ->be z=be x ->(forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals z)key=FLOOKUP(globals x)key) -> (forall a,w2n a<scratchStart ->memory z a=memory x a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybu x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\Ycb x z bs tx msg fence first.
Proof.
intros D B G Low Before After(R&Ix&Fld&Links)Bundle.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yzf ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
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
split;[exact(Ysm x z _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|split].
- refine(YIX cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Hz Al(conj(N.le_refl _)Lim)D B _ Before After _ Bundle).
+intros key I;apply G;intro E;subst key;repeat destruct I as[I|I];try contradiction I;discriminate I.
+intros q _ Bound0;apply Low;lia.
- intros owns Rt;exact(Yje x z _ _ _ _ _ _ Rt D B K L).
Qed.
  Lemma child_binding_call(x:S)a b ls rt m:mapped x ->Ya x(strlit "cm")m ->a=[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)] ->QJ.entry_call x(strlit "start_child")a b ls rt ->b=child_body/\Ya(set_locals ls(dec_clock x))(strlit "cm")m/\Ya(set_locals ls(dec_clock x))(strlit "kind")(n2w 1) /\YiW(set_locals ls(dec_clock x))YfT.
Proof.
intros M Cm ->Enter.
pose proof Enter as(vs&Args&Look&_).
split;[rewrite(Qcf.entry_body x _ _ _ _ _(proj1 M)Enter);reflexivity|].
pose proof(Yb6k x vs b ls rt(proj1 M)Look)as Sc.
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Cm in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yb6j in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Sc]].
Qed.
Lemma prelude_no_call(e x:S)c f a:Ya e(strlit "kind")(n2w 1) ->lreach YgM(YiP e)c x ->YN c f a ->False.
Proof.
intros K L Here.
assert(V:eval(YiP e)(Var Local(strlit "kind"))=Some(ValWord(n2w 1))).
{ unfold YiP;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Q:forall q u,lreach YgM(YiP e)q u ->(q=YgM \/q=panLang.Skip) /\u=YiP e).
{ intros q u R;induction R as[|p v q u R IH Down];[auto|].
destruct IH as[[->| ->] ->];[|inversion Down].
inversion Down;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |-_=>assert(w=n2w 0)as ->by(cbn[eval]in H,V;rewrite V in H;cbn in H;injection H as<-;reflexivity)end.
right;reflexivity. }
destruct(Q c x L)as([-> | ->] &_);contradiction Here.
Qed.
Lemma start_one(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfi(YiP e) ->cheap_destroys Yfi(YiP e)) ->cheap_destroys child_body e.
Proof.
intros C K All.
refine(cheap_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yu7 _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yapb e K))in Run;injection Run as<-.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
  Definition generic_open(g z:S)m ev rec:=mapped z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 1) /\YiW z(strlit "csnap"::YfT) /\ FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ YZ z/\empty_word z/\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\w2n m+176<=dimword 64/\w2n m<=w2n ev/\ memaddrs z(m+n2w 136)%w/\(Ymv g ->YiQ z m) /\transfer_arguments g z m/\ (forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals z)key=FLOOKUP(globals g)key) /\ (forall q,w2n q<scratchStart ->memory z q=memory g q).
Theorem generic_cheap(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybl g Yfi z ->generic_open g z m ev rec ->cheap_destroys Yfi z) ->cheap_destroys Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(cheap_lexical[strlit "start_child"]Ybl g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbD _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YiP e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YiP e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YiP e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJ6;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDc g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLm;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
  Theorem generic_quiet_cheap(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymv g ->cheap_destroys Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_cheap g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_cheap z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
  Section Pins.
Context(cacheTag:Ygj).
Theorem generic_paid_cheap ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl g ->late_run lower Ybl g ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yda cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->cheap_destroys Ybl g.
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
exact(open_site_cheap cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgL g z _ _ _ _ _ sender Pass Sender)(YgL g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End Qyb.
Module QSZ.
Import byte.
Import QFW QD5 QpM Qdu QBp QwY Qbs QHh QHj QEk QH6 QzU Qmq QKr QKs QKj QKt QFH QGf QJM Qxj QDr Qaq Qpf Qs4 QzY.
Import QCT QKO MessageFields.
Import Qa6 QFV Qyp QKp QGM Qy3 QIV QD4 QIQ QKZ QxL QzS QKI QjN Qqp QTT QiP QLT QaM Qgn Qss QE5 QED Qfo Qpx QFZ QyJ QFy Qk4.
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
Import Qqd Qq5 QlN Qsl Qsk Qr2 Qsm QvL Qsp QwV Qsd QoM QlH QoJ Qrr QoV Qq8 QoQ Qaj QqQ Qok Qlr Qnt QhP Qha QoF Qrb Qp1 QjB Qqn QpG Qq3 Qou QnY QoI Qo1 Qrz Qjw Qao.
Import SiteTracker Qf2 QdL Qcu QaX.
Import Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn QT Qag Qcf QiS Qje Qn3 QmG Qol QbJ QbM QaH Qac Qm3 Qjz Qnr QY Qnw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qtf Qfa Qmx Qav QcF Qlm QcL.
Import QvD QwK Qvm QwF IRBackCapBuilderShift.
Import QgO Qh6 Qv6 QdA Qas.
Import QaF FrameIterationWork Qah QQ Qbz Qiv Qai.
Import QJ Qab Qwk Qsc QfY Qfp QpV QN QG Qlf Qau Qvv QjE Qt3 QPc QEZ Qly Qjy Qck Qkl QbW QvP Qkm QvM Quk.
Import QBw Qyb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition quiet_op(b:bool):N:=if b then 244 else 250.
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
Definition quiet_tail b:prog 64:=match prefix_target YgC[](quiet_body b)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example Yklh b:prefix_target YgC[](quiet_body b)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Ypt(quiet_op b))))(quiet_tail b)) /\ hasc(strlit "generic_call")(quiet_tail b)=false/\ excludes_site(Ylk[strlit "generic_call"])(fun _=>true)(Ydw(quiet_body b))=true/\ excludes_site Yls(fun f=>named[strlit "generic_call"]f||safe f)(quiet_body b)=true/\ keeps_key(strlit "cur_cont")Ynj(Ydw(quiet_body b))=true.
Proof. destruct b;vm_compute;repeat split;reflexivity. Qed.
Theorem quiet_site b(h x:S)c a:lreach(quiet_body b)h c x ->YN c(strlit "generic_call")a ->a=fst(Ylp(Ypt(quiet_op b))) /\exists pre,evaluate(Ydw(quiet_body b),h)=(None,pre) /\Yx pre=Yx x.
Proof.
intros L Here.
destruct(Yklh b)as(Cut&N1&Fr&_).
destruct(cut_state(Ylk[strlit "generic_call"])YgC ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(quiet_body b)_ h c x Cut Fr(Yu7[strlit "generic_call"]_ _ _ Here eq_refl)L)as(v&pre&In&_&_&Run&Same).
destruct(Ygc _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls&rt&val&t&_&_&_&_&Tail)].
- destruct Here as[_ E];split;[first[exact E|exact(eq_sym E)]|exists pre;auto].
- exfalso;exact(YfU _ _ _ _ _ _ Tail Here N1).
Qed.
Theorem quiet_round b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s ->cheap_destroys(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeA x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfq h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yklh b)as(_&_&_&Ok&Kc).
refine(cheap_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybl)as ->.
{ rewrite(Qcf.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybl g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybl,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywc input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydw(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymv g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdE4(quiet_op b)y vs Ybl ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_cheap g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(YeV input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma quiet_covered b f k:bodyof f=quiet_body b ->opcode_cheap f k.
Proof.
intros B;unfold opcode_cheap,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds Ynt)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(quiet_round b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem delegatecall_covered:opcode_cheap(strlit "op_delegatecall")244.
Proof. apply(quiet_covered true);vm_compute;reflexivity. Qed.
Theorem staticcall_covered:opcode_cheap(strlit "op_staticcall")250.
Proof. apply(quiet_covered false);vm_compute;reflexivity. Qed.
End QSZ.
Module QdMy.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpM Qdu Qav Qlf QjE Qau QBp QwY Qje Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QT QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QN QG Qqf QFH QGf QJM Qcf QcF Qxj QDr Qaq QjN Qkm.
Import SiteTracker Qpf Qs4 QzY QCT QbM.
Import QvP QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaq QJ QN.
Import QBw Qa6g Qa6p Qa2j QaA3 QfD QacV Qbp QbH.
Local Opaque evaluate Yi guestAst.
    Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark Yl1=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaF pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s Yl1 e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site pair_mark(fun f=>named names f||apart f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(YjR pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
  Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykk name,s)=(None,t) ->False.
Proof.
unfold Ykk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykk name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykk name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Ykk in L;destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YZI _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YfU _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YfU _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YZI _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YfU _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
  Example wrapper_inside:match Yl1 with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached Yl1 s Yl1 e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct Yl1 eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaU pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YOP s.
Proof.
intros C V;refine(pairs_lexical[check_name]YOP s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=Yl1)as ->by(rewrite(Qcf.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdMy.
Module QdMz.
Import QcVJ Qss.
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
Import Qbkz QdA Qas QT QU QaF QbM QJ Qab Qmq Qpf QnN QY QN QG QvD.
Import Qaq QdLB Qu0 QbT FrameIterationWork Qa3 Qf3.
Open Scope N_scope.
Import Qlf Qau QJ QIS QJk QcF.
Import Base Classical.
Import Qav QBp QGf Qh6.
Import SiteTracker Qaq QN Qcu QaG QU Qab.
Import QdLB QdLC.
Import QaF FrameIterationWork QbT.
Local Opaque evaluate guestAst Yi.
Local Abbreviation dispatcher:=(Yh guestFn_op_dispatch).
Local Opaque evaluate Yi guestAst.
  Lemma Ykli {F}(a b:prog 64)(s:state 64 F):fst(evaluate(Seq a b,s))=None ->fst(evaluate(a,s))=None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u];[exact E|reflexivity].
Qed.
Theorem Yklj {F} f k(h x t:state 64 F)c args b ls rt:evaluate(YR,h)=(None,t) ->round_check f k=true ->code h=Yi ->reached YR h c x ->YN c f args ->QJ.entry_call x f args b ls rt ->exists pc,let s:=Ybj(YaX h)pc in reached YR h Yz s/\fst(evaluate(Yz,s))=None/\eval h stop_test=Some(ValWord(n2w 0)) /\ eval s Yaq=Some(ValWord(n2w k)) /\reached Yz s b(set_locals ls(dec_clock x)) /\ Yj(set_locals ls(dec_clock x))=Yj s.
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
change(reached Yz(Ybj(YaX h)pc)c x)in I5.
set(s:=Ybj(YaX h)pc)in*.
assert(Cs:code s=Yi)by exact C.
pose proof(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2(reached_trans _ _ _ _ _ _ P3(reached_trans _ _ _ _ _ _ P4(reached_trans _ _ _ _ _ _ P5 P6)))))as Site.
assert(Whole:fst(evaluate(Yz,s))=None).
{ change(fst(evaluate(Yz,s)))with(fst(evaluate(Yz,Ybj(YaX h)pc)));refine(eq_trans(eq_sym F5)_);refine(eq_trans(eq_sym F4)_);refine(eq_trans(eq_sym F3)_);refine(eq_trans(eq_sym F2)_);refine(eq_trans(eq_sym F1)_).
refine(Ykli _ _ _ _);refine(eq_trans(eq_sym F0)_).
exact(f_equal fst Run). }
split;[exact Site|split;[exact Whole|split;[exact G1|]]].
assert(Nm:invokes f Yz=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0&l0&r0&E0&Hit&P7).
pose proof(Qcf.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s Yaq)as[val|]eqn:Fetch;[|discriminate Args];injection Args as<-.
destruct(byte_word _ _ _ Fetch)as(w& ->).
assert(Op:Ya(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk&Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ P7(YbD _ _ _ _ _ _ _ _ _ Hit Here En))|reflexivity]].
Qed.
Lemma Yklk {F}(s:state 64 F)ev n:YF s ev ->Ye5 s n ->spendable s ev<n.
Proof.
intros Active(child&rec&chain&E&C&Spill& ->);unfold YF in Active;rewrite Active in E;injection E as<-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail& ->);unfold spendable;change(Ybn s ev 64+Ybn s ev 192<Ybn s ev 64+Ybn s ev 192+1+Ygv s ev rec+Yg1 s tail);lia.
Qed.
End QdMz.
Module QdN0.
Import Qh8 Qgz Qcu QAx Qao QaX Qbq Qbz Qab.
Import QjJ SiteTracker.
Import Basic.
Import Qe4 Qfy.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QjW QB3 Qxw QT Qkt Qex Qa4 QaP QdL QHs QBb Qgk Qem.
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
Import QmJ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QgV Qfa QcO QN Qep QaH.
Import QJ FrameIterationWork.
Import QaR QzC Qgf QcK QcL Qdk QeT Qa3 QtU.
Import Qep QcL QeT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Ykll:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start(Yh guestFn_run_frames)head ->Qbq.driver_prefix head x ->Yan Yar x=true ->2<=clock x ->Yln x).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YeF))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros head x Hd Pre On Late.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(_&Checked&_).
pose proof(Ykfr input ctxt s0 k D Meter Checked)as Prem.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
exact(proj1(Above head Hd x Pre On ltac:(lia))).
Qed.
End QdN0.
Module QyE.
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
Import Qjc QbYT QbI1 Qan QR0 QRg Qa9.
Import Q13 QtD Qg7 QaT Q1I QSK QaC Qwi QP5 QdJ Qa0.
Import QWi Qxx QXm QI2 QU QDd QRL Qte QYA QLK Q0f Qqh QEa Qbz Qeh QgT QY6 Qmq Q1P Q1Q Qfp Qay.
Import Qpf Qae QLj QVX QSu Qcl QyJ Qa6 Qc0 QjI QgL QdA Qah Qgo QUF QY5 QTM QlN Q0L QnN QaK Q0P Qas QT QJo QaF Qao QaE Qpx QQ QbM Qac QY4 Qai QJ QbX Qab Qaj Q1j Q1i QY QN QG Qak Qlf QjE Qau Q0O QDt QSS Qro QPb QbYW QbYX QbYV Qdf Qds.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition YBS {F}(x:state 64 F)tx:=Yb7 x tx/\Ygm x tx.
Lemma Yklm {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam x bs pl rows n bo arr tx log builder msg fence first ->YBS x tx -> (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->memaddrs t=memaddrs x ->be t=be x -> (forall q,w2n q+8<=scratchStart ->memory t q=memory x q) ->YBS t tx.
Proof.
intros R(Order&St&Cr)Keys Dom Byte Keep.
pose proof R as(hp&_&_&_&H&_&Hi&BT&_).
assert(P:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
change(w2n hp<=scratchStart)in Hi.
destruct(YVN x t bs pl rows n bo arr tx log builder msg fence first hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a ltac:(lia)))as(Cells&Transfer).
split.
- apply(Yih x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)].
all:cbn[tx_rows List.In];auto 10.
Qed.
Lemma Y0U {F}(x t:state 64 F)tx:YBS x tx ->Yx t=Yx x ->memaddrs t=memaddrs x ->be t=be x ->YBS t tx.
Proof. intros(O&L)A B C;exact(proj2(YgQb x x t tx(n2w 0)(conj eq_refl(conj O L))A B C)). Qed.
Lemma Ykln {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Ybu x bs pl rows n bo arr tx log builder msg fence first ->YBS x tx.
Proof. intros(_&_&O&L);split;[exact O|split;apply L;cbn[tx_rows List.In];auto 10]. Qed.
Theorem Yklo input ctxt s0 k(ex ef:S)v lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx(YD bs) ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YBS ex tx ->YBS ef tx.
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
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YLL true ex en tx target eq_refl A)(YEZ ex en bs target eq_refl B)). }
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
destruct(Y5D input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjJ ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygb u1 tx(YD bs))by exact(YjJ z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygb en2 tx(YD bs))by exact(YjJ u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPH input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
assert(Finish:Yj ef=Yj z2)by(rewrite Ft1,Ft2,Final;reflexivity).
destruct(YgQk input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen)as(_&Paid).
destruct(YgQb ex ex en tx msg(conj eq_refl(conj Fields Links))eq_refl eq_refl eq_refl)as(_&Oe&Le).
destruct(YgQb en z en2 tx msg(Paid Oe Le)eq_refl eq_refl eq_refl)as(W&O2&L2').
destruct(YgQc en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)Gap After Me2 Sk Body2 O2 L2')as(V&Rest).
refine(proj2(YgQb ex z2 ef tx msg(conj(eq_trans V W)Rest) (f_equal(@Yx HostMemory.HostMemory)Finish)(f_equal(@memaddrs 64 _)Finish)(f_equal(@be 64 _)Finish))).
Qed.
Section TrackCache.
Context(cacheTag:Ygj).
Lemma YIJ {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof. intros(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_);exact RM. Qed.
Lemma Yklp {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yd7 x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YBS x tx ->Ybu x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros(_&item&address&inner&_&_&_&_&Rows&_)Ix(O&L).
exact(proj1(Y6C x bs pl rows n bo arr tx log buf address msg fence first _ inner Rows Ix O L)).
Qed.
Lemma Yklq input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Yjt ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya6 start ws ->YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->YJU ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(Yjt,ex)=(Some(panSem.Return v),ef) ->Yda cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->YBS ex tx ->YBS ef tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed Lk.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Layout:=fun x:state 64 HostMemory.HostMemory=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(proj2(proj2(Y4m ex ef v(fun y=>rjbL ex ev rec y/\Layout y/\(account_snapshot ex y bs tx/\YBS y tx))Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)))).
{ intros x y E Dom B(Bx&Fx&Snap&Tx);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|split;[exact(Ycg ex x y bs tx Snap(YY3 x y bs tx(f_equal fst E)Dom B))|exact(Y0U x y tx Tx E Dom B)]].
refine(YiQe cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(refund_memory x y _)Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx&Snap&Tx);split;[exact(Yi3f x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop& [H Ptr Al Bounds _ _ Dom B Keep] &Keys&_).
assert(Fy:Layout y).
{ refine(YIX cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
split;[exact Fy|split].
2:{ exact(proj2(proj2(YgQe bs pl rows n bo arr tx log builder msg fence first x y hp(YIJ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx)(YIJ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fy)H Dom B(fun q _=>Keep q)) (proj1 Tx) (proj2 Tx))). }
{ pose proof Fx as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&A&_) &_) &_).
refine(Ycg ex x y bs tx Snap(Y7X x y bs pl rows n bo arr tx log builder msg fence first _ A(fun _ _ W=>W)Dom B _)).
intros h a Ph _ End _ _;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Keep a End). }
}
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached Yjt ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi3b input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(Yqe ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yd1 ex en _ _ eq_refl Idx)Order eq_refl(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ destruct(proj2(YiSi cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X D Sys(reached_trans _ _ _ _ _ _ Visit In)U P ltac:(lia)KeyGap After Work(ex_intro _ target(conj Sponge(conj Order(conj(conj(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (conj(YjJ ex en _ _ eq_refl Cache)(Yd1 ex en _ _ eq_refl Idx))) (conj eq_refl(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl))))))Body(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz&Wz).
refine(conj Lz(conj(Ycg ex en z bs tx(Yd5 ex ex en bs tx eq_refl(Yjh ex bs tx))Wz)_)).
exact(Yklo input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge KeyGap After(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(YjJ ex en _ _ eq_refl Cache)(Yd1 ex en _ _ eq_refl Idx)Order eq_refl(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body(Y0U ex en tx Lk eq_refl eq_refl eq_refl)). }
exact(conj W(conj Buf(Yg9m input ctxt s0 k lower en z ec _ D U P Re Yi3c Yi3d Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End TrackCache.
End QyE.
Module QQt.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas QT QU QDd Qav Qao Qgo QQ Qaq QJ QN QcLl Qac QY Qab Qaj Qak Qp6 QCI QbFd Qbd4 Qad Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import Qaa QzK QkX QcLD QaF QIU QbW Qar Qb0 Qhv QbM Qpx QJo QsF Qbd7 QuQ QyV Qfo QUF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklr {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhu op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3q]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No.
}
destruct Shape as(Mark& ->).
destruct(Ygao op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YPs x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya8 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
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
exact(Yi5N input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Yo0 en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (Yi1 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QQt.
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
Import Qbd3 Qas QT Qao QQ Qaq QJ QN Qbd5 Qab Qaj QcL9 Qp6 QCI Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QbS6 QzK QaF QIU QbW Qar Qb0 Qhv Qpx QJo QbS5 QsF QuQ Qfo QcM8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykls {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->forall site x args p ls rt,reached(YeI op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
exact(Yi77 a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba(proj1 Ix)Links W1 W2 J Cb).
Qed.
End QdN1.
Module QdN2.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas QT Qao QQ Qaq QJ QN Qac QY Qab Qaj Qak Qp6 QCI Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QKH QzK QkX QaF QIU QbW Qar Qb0 Qhv QbM Qpx QJo QsF QuQ QyV Qfo QcM9 QP4 QKN QcMA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklt {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeI op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:Yi79 site=true).
{ unfold Yi79;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity.
}
destruct(Yi7K _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
refine(Yi7L _ _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))_ Here0 Entry).
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
refine(Yi6w input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _(or_introl eq_refl)Here Enter).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdN2.
Module QdN3.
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
Import QcLM Ql7 Qbc QT QAE Qv2 QU Qod QaF Qao QbFB QEJ Qvw Qbo Qah QbO2 QRL Qkg Qte Qqh QsF QQ QbM Qbd Qac Qai Qaq QJ QbD QY Q3H QaK QN Qb9o Qkl QG Qak QcLN. Import QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yklu {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YEU a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))).
}
pose proof(Yi4G input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(Yg9m input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yi4E Yi4F Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QdN3.
Module QdN4.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 Qas QT Qao QQ Qaq QJ QN Qbd5 QY Qaf Qab Qaj Qp6 QCI Qad Qsr Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QaK Qaa QAR QbS6 QzK QkX QcLD Qqh QbD QaF QIU QbW Qar Qb0 Qhv Qb9 QbM Qpx QJo QbS5 QbS4 QbS3 QsF ReachKey Q0h QuQ QyV Qfo Qbo QcM9 QKN QjI Qeh QcLN QY4 QVy QRL QcMC. Import QdN3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yklv {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->YcR(before_mark Yb5(Yh f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yklu input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi7P input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7Q _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYl 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
End QdN4.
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
Import Parameters.
Import QT QN QQ Qao QRL.
Import SourceSemantics.
Import QsF QG Qai Qan Qeh Qa9 QU Qgo Qah Qac QY QJ Qjc Qab QgT QjI Qak QbI1 QEa QYA Qqh Qbs QDd Qod QaU Q0f QbD QaF Qbo Qaq QZ QKH. Import QXu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yklw {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3h(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\Yl z ev 112=Yl x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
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
+destruct(Yi3a input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)as((Bz&Pz) &Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(Yg9m input ctxt s0 k lower en z ec _ D U P Re Yi3c Yi3d Body Logic.I Lz(proj2(proj2 Ien))))).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yis(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3g input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q&Slot).
exact(conj Q Slot).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3e en z ex C Body).
Qed.
Lemma Yklx {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3h(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yklw input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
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
Import Qbd3 Qas QT Qao QQ Qaq QJ QN Qbd5 QY Qjy Qab Qaj Qp6 QCI Qai QG.
Import SourceSemantics Parameters.
Import extra.
Import QaK QKH QcLB QLK Qaa QaJ QAR QbS6 QzK QkX QcLD Qqh QbD QaF QIU QbW Qar Qb0 Qhv Qb9 QbM Qpx QJo QbS5 QbS4 QbS3 QsF ReachKey Q0h Qbd7 QuQ QyV Qfo Qbo QUF Qbd6 QP4. Import QdN5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykly {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcR(before_mark Yb5(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJg f W Ne Nw)as Kind.
refine(Yklx input ctxt s0 k lower a u e e ev rec Yb5 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
refine(Yi6w input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdN6.
Module QdN7.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcLM Qbc QVy QuQ QbWk Qbtw Qcx Qas QyV QT Qag Qp6 QkX Qav QIL Qck Qan QaF Qaa Qao Qfo Qgo QTX Qsr QQ Qa9 Qac QcMN QcMK QY4 Qbe5 QxL QcME QcMD QXn QYf Qai Qaq QJ Qab QY QN QG Qak Qad.
Import SourceSemantics Parameters.
Import extra.
Import QcMO. Import QXu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
End Transit.
Theorem Yklz {ow} input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Ygh e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->reached(YeI op)e(Yi7N op)z ->Yd7 z bs pl rows n bo arr tx log builder msg fence first ->scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yi7N op)z(Yi7T op)m ->Yi80 z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp&Sp&Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))).
}
destruct(Yi7V op Op)as(_&Spine&_&Check&_).
destruct(YfM _ _ _ _ _(Qbtw.sequence_spine_path Yr2 YhAX expansion_closed _ Spine z m _(proj1 Mz)Rm eq_refl))as(t&Run&Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Initial:Yi80 z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]].
}
assert(T:Yi80 z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(Yi85 z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V&I).
destruct(YgX Yr2 _ _ _ _ _ _ _ _ At R Here)as(site&Rx&Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Yi7U in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(Yb3 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy&_&By&_).
exact(Yi83 z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yi86 z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yi86 z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YYl op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(YEU a u e x y Yb5 _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty&Hit).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(F:Yj x=Yj z).
{ destruct Op as[->| ->].
- destruct(YgX Yr2 _ _ _ _ _ _ _ _(reached_root(Yi7N 241)z)R Here)as(w&Q&H).
apply(Yi7Q _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YN]in H;try contradiction;destruct H as[->_];reflexivity.
- pose proof(YaU _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp.
}
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(Yi7z input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy&C&Reg).
refine(Yi81 z ev bs pl rows n bo arr tx log builder msg fence first en y(Yi84 z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Y77 en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy].
}
apply(Yi83 z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QTX.reached_byte_order _ _ _ _ Rm).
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
Import Qlz QVy QuQ Qbd6 QbWk Qbd3 QKN QyV Qb0 QT Qp6 QkX QJo Qav QbW QaF Qao QzK Qfo QbE Qgo Qpx QLK Qqh QQ QbM QcMC QcMK QY4 QcMF Qbe5 QP4 QcM8 QxL QcMM QcMG QcMD QYf QcMO Qai Qaf Qaq QJ Qab Qaj QY QN QG QdS QIU Qhv Qar.
Import SourceSemantics Parameters.
Import extra.
Import QcMP. Import QdMl QdN4 QdN6 QdN1 QdN7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykm0 {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->Yae a ev ->reached(YeI op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeI op)e(paid_tail op)z/\lower<=clock z/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Ymq z x ev msg/\Yfm z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi88 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site YgRq D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk ltac:(rewrite(Yi7O op Op);reflexivity)ltac:(lia))as(z&Rz&Tail&Scratch&Iz&prior&Rp&Tp&Ip&Cp&Reg).
destruct(YgaT Yr2 sender_site YgRq sender_closed _ _(proj1(Yi7V op Op))z x site(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as(m&Rm&Rest).
pose proof(Yklz input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im&C1&R1).
pose proof(reached_trans _ _ _ _ _ _ Rz Rm)as Am.
assert(Bank:rjbL e ev rec m).
{
refine(Yi7b op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yx _)En:Yx e=Yx a)as E.
split;[exact(conj(YeA a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yee a e ev E Pb)|exact(proj1(proj1 J))].
}
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YklV input ctxt s0 k lower a u e e ev rec Yb5 _ q av D U Saved Site Rd DRun Low Fe Gap Call(fun y b ls rt R Enter=>Ykls input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)).
}
apply orb_true_iff in W as[W|Al].
- exact(Ykly input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+exact(Yklv input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+intros y b ls rt r t R;pose proof(YaU _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
split.
- exact(Yi7c op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yi7w op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YC3 m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2&R2).
exact(conj(Yq4 prior z x ev msg Cp(Yq4 z m x ev msg C1 C2)) (Yqz prior z x bs tx msg fence first Reg(Yqz z m x bs tx msg fence first R1 R2))).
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
Import Qlz Qbd7 QuQ Qbd6 QbWk Qbd3 Qbd5 QKN QyV Qb0 QT Qp6 QkX QJo QbW QaF Qao QzK Qfo QbE QaJ Qgo Qpx QLK QcLB QsF QQ QbM Qac QcMP QcMK QY4 QcLo QcMI Qai QbFd Qaq QJ Qab Qaj QY QN QG QCI QIU Qhv Qar.
Import SourceSemantics Parameters.
Import extra.
Import QcMR. Import QdN8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykm1 {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->Yae a ev ->reached(YeI op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeI op)e(Ygah op)z/\lower<=clock z/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Ymq z x ev msg/\Yfm z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
destruct(Ykm0 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
assert(Call:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7O op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Yi7O op Op);reflexivity).
destruct(YgaT price_site price_leaf Y4l price_leaf_closed _ _(proj1(Ygai op Op))e mid _(proj1 M)Path Mark)as(s&Price&Tail).
destruct(Ygao op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live&Is&_) &Orig).
exists s;split;[exact Price|split;[pose proof(Yay _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YIH s mid x ev bs tx msg fence first _ Pass).
refine(Yi8E input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _ D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(YgX Yb5 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhu op)]Rd Price(conj eq_refl eq_refl))as(q&R&H).
exact(reached_trans _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YPs s q _ _ _ l ty H Enter))).
Qed.
End QdN9.
Module Q1L.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuQ Qbd4 QKN QbS6 Qb0 QT Qp6 QJo Qav QbW QaF Qao QzK Qfo QbE Qgo Qpx QQ QbS5 QcMI QcMJ QxL QcMR Qai Qaq QJ Qab Qaj QN QG QCI QIU Qhv Qar.
Import SourceSemantics Parameters.
Import QY5. Import QdN9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaF m ax)(functions guestAst)=true.
End PriceReach.
Lemma Ykm2 {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->Yae a ev ->reached(YeI op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ Y0G a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
destruct(Ykm1 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
apply(YIH a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YIH e mid x ev bs tx msg fence first(Yi8I op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
Qed.
End Q1L.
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
Import Parameters.
Import extra.
Import alist.
Import QT Qod QaF Qao Qbo Qah Qte QsF QQ QbM Qac QSp Qai Qaq QJ QY QN Qkl QG Qak.
Import SourceSemantics.
Import QcVa. Import QdN3 QXu QdMb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Ykm3 {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->Y9p(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yklu input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiVC input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Yqe o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yis(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma Ykm4 {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8L(set_locals ls(dec_clock x))) ->Y9p(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YklJ input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YKd input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yis(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QdNA.
Module QdNB.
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
Import QT QDd Qod QcLU QaF Qao Qbo Qah Q0f QKH Qqh QQ Qac Qai QcLV Qaq QJ QY QN QG Qak.
Import SourceSemantics.
Import QcRZ. Import QdN5 QXu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Ykm5 {ow} input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3h(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yklx input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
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
+exact(Yi4a input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yis(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4d input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3e en z ex C Body).
Qed.
End QdNB.
Module Q2b.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVy QuQ QdA QKN QyV Qb0 QT Qp6 QkX QJo QbW QaF Qaa Qao Qb9 QzK Qbo QaG Qfo QbE Qsr Qpx QsF QQ QbM Qjy QY4 QUF QP4 QcM8 QcMA QY5 QTM Qai Qaf Qaq QJ Qab Qaj QcVa QcRZ QcRa QY QaK QN QG QIU Qhv Qar Qad.
Import SourceSemantics Parameters.
Import extra.
Import QWC. Import QdMl QQt QdN1 QdN2 Q1L QdNA QdNB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykm6 {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->Y9p(before_mark Yb5(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Ykm3 input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi7P input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7Q _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYl 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma Ykm7 {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->Y9p(before_mark Yb5(Yh f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJg f W Ne Nw)as Kind.
refine(Ykm5 input ctxt s0 k lower a u e o ev rec Yb5 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
refine(Yi6w input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma Ykm8 {ow} (o:S)input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev -> (YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->Y9p(YeI op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(Yklr input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YeI op)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Ykls input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter).
}
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(YklV input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here Seeds x p ls rt r z At Ix Enter Run Fl).
- exact(YiLQ _ e o ev rec site args Me Fr Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Run Fl).
}
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Ykm4 input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Ykm2 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5u op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YMa op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a z addr Reg Key)))) |right No=>Yi5s _(Yklt input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)).
}
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(Ykm7 o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(Ykm6 o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Q2b.
Module Q2c.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdA Qas QT Qpx QLK QbM Qbz QUF QP4 QYf QJ Qab QZn QYq Q0t QWC QyJ QN QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Q1d. Import QQt Q2b.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
End TrackCache.
End Q2c.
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
Import Q19 QdA Qas QT Qpx QaM QbM Qbz QJ Qab QX5 Q1d QcVv QyJ QN QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import QcVw. Import Q2c.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
End TrackCache.
End QdNC.
Module Q2d.
  Import Qc0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVy QuQ Qb3 Qas QyV Qb0 QT Qp6 QkX Qod QJo QbW QaF Qaa Qao QzK Qfo QaE QaU Qsr Qpx QQ QbM Qac QY4 Qai Qaf Qaq QJ QbX Qab Qaj Q1j Q1i QY QN QG Qak QIU Qhv Qar Qad Qlf QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import Q0O. Import QXu.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ykm9 {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeI 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycb x fin bs tx msg fence first/\ Yda cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
destruct(YEU a u e x fin Yb5 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi7P input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7Q _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYl 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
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
assert(Keep:Ycb inner fin bs tx msg fence first).
{ intros own R;exact(proj1(YiUy X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _ D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run own R)).
}
destruct(YiUW input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yq1 tx cacheTag)_ ws item items D Site Rp U Saved Lz Floor Before After Work Ien Arg Range(conj Rows Place)Run)as((Next&Post) &Snap).
split;[exact(Yfc x inner fin _ _ _ _ _(Ya4 x inner _ _ _ _ _ eq_refl)Keep)|].
split;[|exact(Ycg x inner fin bs tx(Yd5 x x inner bs tx eq_refl(Yjh x bs tx))Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Q2d.
Module Q2e.
  Import QRG Qc0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QgL QuQ QFG QdA Qb3 QKN Qas QyV Qb0 QT Qod QbW QaF Qao QaG Qfo QbE Qah QaE Qgo QaU Qpx QQ QtS Qn9 Qac QUF QY5 QTM Qai Qaq QJ QbX Qab QlN QRZ Q0L QnN QY QaK QN QG Qak Qhv Qar QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import Q0P. Import QXu QQt Q1L.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkmA {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeI op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycb x z bs tx msg fence first/\ Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(Yklr input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Ykm2 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YEU a u e x z Yb5 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5t op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr Ev At Yes Here En Ix(YMa op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
assert(Res:Ycb x z bs tx msg fence first).
{ intros own R;exact(proj1(YiUz X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)En Run Fl(proj1 Lay)Ix(or_introl(Yxg bs tx msg fence first x key Key(proj2(proj2 Ix))))Arg own R)).
}
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yi1 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(YHj bs pl rows n bo arr tx log buf address msg fence first(Yq1 tx cacheTag)kb ws item items Before After x en eq_refl(conj Rows Place))as(Old&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key/\ Yfn en bs key \/Yfr en tx 8 20 key/\Yfr en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:Yem en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(YpS en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left].
}
left;exact(Ygr en bs tx key(proj2(proj2 Ien))Mode).
- right;exact(YlY en bs tx msg fence first key(Yci x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ eq_refl)New)(proj2(proj2 Ien))).
}
destruct(YiRV input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yq1 tx cacheTag)items key rv ws item kb D M0 Site Rp U P(conj Cache Old)Before After(proj1 Lay)Work Mode Arg Run Lz)as(Post&Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(Ycg x en z bs tx(Yd5 x x en bs tx eq_refl(Yjh x bs tx)) (Y1E input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Run Lz(proj1 Lay) (proj1 Ien)key Mode Arg)).
}
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yis(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Q2e.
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
Import Q19 QdA Qas QT Qpx QaM Qbz QUF QJ Qab QcVw Q0O Q0P QyJ QN QjE Qau.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import QFZ. Import QQt QdNC Q2d Q2e.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
End TrackCache.
End QdND.
Module QdNE.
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
Import QcLM Qbc QT QU Qod QaF Qao QbFB Qbo Qah QcLN Qkg Qte QsF QQ QbM Qbd Qac Qai QcLV Qaq QJ QbD QCf QY Q3H QaK QN Qb9o Qkl QG Qak QcNt QcNu. Import QdN3 QXu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YkmB {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YiCC(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yklu input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YEU a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCF input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Yqe o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yis(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QdNE.
Module QdNF.
  Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVy QuQ QyV Qb0 QT Qp6 QkX QJo QbW QaF Qaa Qao Qb9 QzK Qbo Qfo Qsr Qpx QQ QbM Qjy QY4 QP4 Qai Qaf Qaq QJ QbD Qab Qaj QcNq QY QN QG QIU Qhv Qar Qad QKH Qqh QZ QcNt.
Import SourceSemantics Parameters.
Import extra.
Import QcNv. Import QdNE QdN5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkmC {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->YiCC(before_mark Yb5(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YkmB input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi7P input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7Q _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYl 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma YkmD {ow} (o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcR(before_mark Yb5(Yh f0))e(Yi3i o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJg f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0&Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0/\Yl z0 ev 112=Yl x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)).
}
refine(Yklw input ctxt s0 k lower a u e o ev rec Yb5 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
refine(Yi6w input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QdNF.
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
Import QuQ QdA QKN QyV Qb0 QZ QT QbW QaF Qao Qb9 QaG Qfo QbE Qbn Qpx QKH Qqh QQ Qjy QUF QcNv QcM8 QcMA QY5 QcNw QTM Qai Qaq QJ QbD Qab Qaj QcNt QcOs QY QaK QN QG QdS Qhv Qar.
Import SourceSemantics Parameters.
Import extra.
Import QcOD QcOt. Import QQt QdN6 QdNF QdN1 QdN2 Q1L QdMm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkmE {ow} (o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev -> (YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args -> ((base=ev/\off=112) \/(o=e/\YiEc e op ev rec base off site f args)) ->YcR(YeI op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(Yklr input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply YiEd;[exact Fr|exact Mode|].
exact(YklW input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Ykls input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)).
}
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply YiEd;[exact Fr|exact Mode|].
exact(YklX input ctxt s0 k lower a u e o ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Ykm2 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5u op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YMa op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a z addr Reg Key)))) |right No=>Yi5s _(Yklt input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)).
}
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> &WordKeep)].
+exact(YkmD o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+intros x p ls rt r z At(Ix&Slot)Enter Run Fl.
exact(conj(Ykly input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl) (eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply YiEd;[exact Fr|exact Mode|].
exact(YkmC o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
Lemma YkmF {ow} base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->evaluate(YeI op,e)=(r,pre) ->YaZ r ->YSY ev base off -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args -> (base=ev/\off=112) \/YiEc e op ev rec base off site f args) ->rjbL e ev rec pre/\Yl pre base off=Yl a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(YeA a e ev rec Data Ex)as Se.
pose proof(Yee a e ev Data Pb)as Be.
assert(Ae:YZ e)by(unfold YZ,YaI in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yl e base off=Yl a base off)by(unfold Yl;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite<-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YiEb base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(reached_trans _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(YkmE e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.
Lemma YkmG {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->evaluate(YeI op,e)=(r,pre) ->YaZ r ->rjbL e ev rec pre/\Yl pre ev 112=Yl a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(YkmF ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QdNG.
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
Import QuQ QdA QyV Qb0 QT Qaw QbW QaF Qao QaG Qfo QbE Qah Qgo Qsr Qpx QQ Qac QUF QcMI QcOp QY5 QcMJ QTM QcOq QcOr Qai QJ Qab QcOt QY QaK QN QG Qhv Qar.
Import SourceSemantics Parameters.
Import extra.
Import QcOu. Import QXu QQt Q1L QdNG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkmH {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->evaluate(YeI op,e)=(None,pre) ->Y0G a pre ev bs tx msg fence first/\ Yd7 pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YiEY op e pre Op Me Prefix)as(site&x&args&ls&rt&rv&z&At&Yes&Here&En&Run&Data&Dom&Byte&_).
pose proof(Yklr input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Ykm2 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YEU a u e x z Yb5 _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz&Rp).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5t op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt Op Me Fr Ev At Yes Here En Ix(YMa op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a x addr Reg Key)))as(addr&Key&Arg).
set(c:=set_locals ls(dec_clock x))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YiEU start c lower M(Yac _ _ _ D)U P Hit(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(YkmG input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack&_) &_) &_).
destruct(YiEW c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp&Sp&Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Ymo bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YiEZ input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass&Tz).
split.
- exact(YIH a x pre ev bs tx msg fence first(conj Keep Reg) (YIH x c pre ev bs tx msg fence first Enter(YIH c z pre ev bs tx msg fence first Pass(Yi7k z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(Yi1 z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YiEV op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End QdNH.
Module QdNI.
  Import Qdf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuQ QdA Qb0 QT QbW QaF Qao Qfo QbE Qah Qpx QQ Qac QTM QcOu Qai QJ Qab Qbfw QY QaK QN QG Qhv Qar.
Import SourceSemantics Parameters.
Import extra.
Import QFy. Import QdNH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkmI {ow} input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall pre,evaluate(YeI op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(YaY a(n2w op)) ->forall pre,evaluate(YeI op,h)=(None,pre) ->lower<=clock pre ->Ybu pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\Yghl h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YkmH input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b&p&r&n' &bo' &ar&tx' &lg&tag&m&f&j&R' &_&Order&Linked).
assert(Tables:Ybu pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct R' as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts' &_).
rewrite Ts in Ts';injection Ts' as<-.
exact(conj R(conj Reads(conj Order Linked))).
}
destruct(YMa 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QdNI.
Module QNi.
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
Import QgL QaG QY5 QTM QlN Q0L QnN Q0P Q1L.
Import Qp6 QJo Qsr QsF QY4 Qaf Q1j Q1i Q0O QXu QVy QuQ QdA QkX Qav QzK QUF QP4 QYf QZn QYq Q0t QWC QIU Q1d Q2b QaD QPb QCb Qcl QaL Qg7 Qbm Qaj Qbu Qbk QaT Qc2 QiF Q1I QSK QFa Qss QS9 QKN QN5 QyV QbW Qb9 Qbo Qjy Qs4 Qa6 Qlf QjE Qau QI2 Qb3 Qb0 QT QU QDd Qod QaF Qfo QbE Qpx QLK Q0f Qqh QbM Qbz Qac Qai QbX QgT Qab QY6 Qmq Q1Q Qfp QY QaK Qay Qhv Qar Qas Qc0 Qlz QVX Qq0 QZ QiH Qaa Qao Qzn QaE QaU QQ QhK Qaq QJ QyJ Qpf QN QG Qak Qad QDt QSS Q0e Qdf QYM Q13 QX5 QUr QQt Q2e Q2d Q2c QyE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkmJ {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YBS s tx ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YBS t tx.
Proof.
intros M Ev(D&Slot)Field0 Rs(Floor&Links)Addr Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tables:Yam en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycs s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yl en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YgRa en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Floor(remaining_frame s en tx eq_refl Links)Field M eq_refl eq_refl eq_refl SetCall)as(Msg32&High&FloorF&LinksF).
refine(Y0U fin t tx(conj FloorF LinksF)_ _ _);[exact(f_equal(@Yx _)FrT)|exact(f_equal(@memaddrs 64 F)FrT)|exact(f_equal(@be 64 F)FrT)].
Qed.
Section TrackCache.
Context(cacheTag:Ygj).
Lemma YkmK {ow} input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeI op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YBS x tx ->YBS z tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed Lk.
pose proof(Yklr input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Ykm2 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YEU a u e x z Yb5 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5t op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr Ev At Yes Here En Ix(YMa op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymo bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yis(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run). }
pose proof(Yklp cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed Ix Lk)as Tx0.
pose proof(Yef x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tx0)as Ten.
destruct Key as[SeparateKey|New].
- exact(Ykln z _ _ _ _ _ _ _ _ _ _ _ _(Yi43 input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first rv D(reached_trans _ _ _ _ _ _ Site Rp)U P Ten Arg SeparateKey(proj1 Lay)Run Lz)).
- exact(Ykln z _ _ _ _ _ _ _ _ _ _ _ _(proj1(Y1f input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first rv D(reached_trans _ _ _ _ _ _ Site Rp)U P Ten Arg(Yci x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ eq_refl)New) (proj1 Lay)Run Lz))).
Qed.
Lemma YkmL {ow} input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeI 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YBS x tx ->YBS fin tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Lk.
destruct(YEU a u e x fin Yb5 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
}
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))).
}
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(Yi7P input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7Q _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYl 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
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
pose proof(Yklp cacheTag inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sen Ien(Y0U x inner tx Lk eq_refl eq_refl eq_refl))as Ten.
exact(Ykln fin _ _ _ _ _ _ _ _ _ _ _ _(YgSQ input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _(or_intror Range)Arg Ten)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma prefix_call {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->let Layout:=fun x=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yae s ev ->YZ s ->let Q:=YWF cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->YcC bs tx msg fence first s ev ->forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QKN.sender_site site=true) ->forall x p ls rt rv z,reached(before_mark Yb5(Yh f0))h site x ->Q x ->YBS x tx ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->Q z/\account_snapshot x z bs tx/\YBS z tx.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(Yklr input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Lk Enter Eval Good.
destruct(YgX Yb5 _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
assert(Visit:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter.
}
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
pose proof(YiVU cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix)as(Qz&Sn).
refine(conj Qz(conj Sn _)).
assert(Fnm:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
set(u0:=set_locals ls(dec_clock x))in*.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u0 z _(proj1 Mx)Eval). }
destruct(YsH start u0(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Root Visit))as(amount&Arg&Small).
destruct Ix as((((_&St&_&_) &Lx&_) &Bf&Ga) &_).
destruct(Yqo u0 z ev rec amount rv Mx Fr Gap Ga Bf St Arg Small Eval)as(_&_&_&Keys&_&Lowm).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Be&_).
refine(Yklm x z _ _ _ _ _ _ _ _ _ _ _ _(YIJ cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lx)Lk _ Dom Be _).
- intros g I;apply Keys;cbn in I|-*;tauto.
- intros q End;exact(Lowm q End).
}
assert(Wm:YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaU _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
}
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yk2 h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Ypu s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiW7 s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
pose proof(YiVS cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix)as(Qz&Sn).
refine(conj Qz(conj Sn _)).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fnm:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Look)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Y4W(set_locals ls(dec_clock x))z ex(proj1 Mx)Eval). }
destruct Key as(addr&Arg&_).
destruct R as(aa&ak&RMx&_&E&_).
destruct Ix as((((_&St&_&_) &_) &_) &_).
refine(YkmJ(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 168)addr rv bs pl rows n bo arr tx log builder msg fence first Mx(proj1(proj1 St))_ _(Ycs x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMx) (Y0U x(set_locals ls(dec_clock x))tx Lk eq_refl eq_refl eq_refl)Arg Eval).
- split;[apply(Ycn x ev 168 Mx Fr);[lia|reflexivity]|exact(Ybt x ev 168)].
- rewrite E;exact(Ybt x msg 152).
}
pose proof Ix as Qx.
pose proof(reached_trans _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(Ykm8 x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycb x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx/\YBS z tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yl;rewrite Keep;[exact(Record i I)|rewrite Yo by(pose proof(w2n_lt ev);lia);lia].
}
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)].
}
split.
- refine(Yqz h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yl in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell.
}
assert(Seedp:(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YJU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ intro Kind.
refine(YVq input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia. }
assert(Names:f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost").
{ destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YJg f W Ne Nw). }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct Names as[->|[[-> ->]|Kind]].
- destruct(YkmA cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Old)as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
exact(YkmK input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Old Lk).
- destruct(Ykm9 cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old)as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
exact(YkmL input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old Lk).
- destruct(YiVa cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Seedp Kind))as(A1&A2&A3).
refine(conj A1(conj A2(conj A3 _))).
pose proof(Seedp Kind)as Sd.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Y0U x en tx Lk eq_refl eq_refl eq_refl)as Len.
pose proof Enter as(vs&_&Found&_).
destruct Kind as[->| ->].
+assert(Fnm:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yis(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Eval). }
destruct Sd as(target&Sponge&So& (Rm&Ca&Id) &Addr&Tg).
exact(Yklo input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Site Reach)U P Lz Sponge KeyGap After Rm Ca Id So Addr Tg Eval Len).
+assert(Fnm:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yi3e en z ex(proj1 Mx)Eval). }
exact(Yklq cacheTag input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Reach U P Lz KeyGap After Work Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Sd Eval(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Old)Len).
Qed.
End TrackCache.
End QNi.
Module QAY.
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
Import QE5 Qb0 QFZ QFy Qnl Qba Qhv QcVx QdND.
Import QnC QCi QS9 QN5 Qa6.
Import Qss Q19 QKN QyV Qb9 Qbj Qfo Qjy QcVu QyJ Qs4 Qk4 QAD QZO Quz Qkp QaM Qgv QcRN QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf.
Import QcVi QW6 QcMg QbM QcRL QcTh QcOX Qau QcVj QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QcLT QjE Qbo QcTg QcOL QcOY Q9G Q9q Qy3 QdMY QdMZ QXM QgL Qyp QFa QI2 QZ QU QcMT QaU Qfs Qbn Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p Qqd QnK QbW Qa4 Qao QaG QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm Qwx QhP Qha QY QjB QT QvL Qsp QfJ.
Import QwV Qv6.
Import QdA Qas QdU Qcl QaF FrameIterationWork QbE QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QN QG QdS Qar.
Import Qaf Qaq QzU Qc0 Qqh QcOF QzS Q2E Qay Qqf Qav SiteTracker QcF QdMd QdMg QdMp Qlm QgO Qh6.
Import QbK QdMa QdMx QdNH QdNI Qdf QUr Qlf Q3q QED QFE QDc Qkm QjN QeL Qbc Qs6 QvP Qt3 QyE QNi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition paid_names:=[strlit "generic_call"].
Definition paid_skipped:=[strlit "generic_call"].
Fixpoint paid_clean(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|Datatypes.S n=>match todo with[]=>seen|f::rest=>if in_list seen f||in_list paid_skipped f then paid_clean n seen rest else paid_clean n(f::seen)(ep_callees(match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end)++rest)end end.
Definition paid_reach:=Eval vm_compute in paid_clean 4000[](ep_callees(Yh guestFn_op_call)++ep_callees(Yh guestFn_op_callcode)).
Example paid_closed:forallb(YaF Yls(in_list paid_reach))(functions guestAst)=true/\ excludes_site Yls(fun f=>in_list paid_names f||in_list paid_reach f)(Yh guestFn_op_call)=true/\ excludes_site Yls(fun f=>in_list paid_names f||in_list paid_reach f)(Yh guestFn_op_callcode)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation generic_only:=(Ylk[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Definition arm(p:prog 64):=match p with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition rest(p:prog 64):=match p with Seq _ b=>b|_=>panLang.Skip end.
Definition cond(p:prog 64):=match p with Seq(If g _ _)_=>g|_=>Var Local(strlit "x")end.
Example paid_cut:prefix_target Yb5[](Yh guestFn_op_call)=Some YTQ/\prefix_target Yb5[](Yh guestFn_op_callcode)=Some YTR/\ free(before_mark Yb5(Yh guestFn_op_call))=true/\free(before_mark Yb5(Yh guestFn_op_callcode))=true/\ YTQ=Seq(If(cond YTQ)(arm YTQ)YvO)(rest YTQ) /\YTR=Seq(If(cond YTR)(arm YTR)cc_pay)(rest YTR) /\ free(arm YTQ)=true/\free(arm YTR)=true/\free(rest YTQ)=true/\free(rest YTR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sat_reader:arithmetic_reader 5(strlit "sat_word")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma free_out(p:prog 64)(s:S)q x:free p=true ->lreach p s q x ->generic_only q=true ->False.
Proof. intros O L Q;pose proof(YZL generic_only generic_only q(YZM generic_only generic_only p s q x O L));congruence. Qed.
Lemma sat_walk k sh a b(e:S)q x:code e=Yi ->lreach(DecCall k sh(strlit "sat_word")a b)e q x ->generic_only q=true ->exists u,lreach b u q x/\Yx u=Yx e/\code u=Yi/\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Ce L Q;destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&_&Next)].
- vm_compute in Q;discriminate Q.
- destruct(YAm _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz&Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
eexists;split;[exact Next|].
split;[unfold Yx;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Lemma pay_walk pay(v:S)c x args b ls rt:(pay=cc_pay \/pay=YvO) ->code v=Yi ->lreach pay v c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->b=Yh guestFn_generic_call/\Yx x=Yx v/\YFC v(set_locals ls(dec_clock x)).
Proof.
intros Pay C L Here Entry.
pose proof(Yu7[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Sh:Yfya pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1&L1&M1&C1&Slots1).
rewrite E2 in L1;destruct(sat_walk _ _ _ _ _ _ _ C1 L1 Q)as(e2&L2&M2&C2&Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3&L3&M3&C3&Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4&L4&M4&C4&Slots4).
rewrite E5 in L4;pose proof(fun H=>lone_call _ _ _ _ _ _ H L4)as Lone;destruct(Lone Logic.I)as(-> & ->);clear Lone.
cbn[YN]in Here;destruct Here as(_& <-).
pose proof Entry as(vs&Eval&Look&_);rewrite C4 in Look.
split;[exact(YapC _ _ _ _ Look)|].
split;[rewrite M4,M3,M2,M1;reflexivity|].
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YVv \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(YfyX _ _ _ _ _ _ A3 A4 Eval Look)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yl;rewrite<-(f_equal fst M4:memory e4=memory v).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm.
Qed.
Lemma paid_site op(h:S)c x args b ls rt:(op=241 \/op=242) ->mapped h ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->b=Yh guestFn_generic_call/\exists tgt v pre,caller_path Yb5 tgt v(Yh(Yax op))h/\ evaluate(before_mark Yb5(Yh(Yax op)),h)=(None,pre) /\Yx pre=Yx v/\Yx x=Yx v/\ YFC v(set_locals ls(dec_clock x)).
Proof.
intros Op M L Here Entry.
pose proof(Yu7[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
destruct paid_cut as(T1&T2&F1&F2&S1&S2&A1&A2&R1&R2).
assert(Sh:exists tgt pay,prefix_target Yb5[](Yh(Yax op))=Some tgt/\free(before_mark Yb5(Yh(Yax op)))=true/\ tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true/\free(rest tgt)=true/\(pay=cc_pay \/pay=YvO)).
{ destruct Op as[->| ->];[exists YTQ,YvO|exists YTR,cc_pay];repeat split;auto. }
destruct Sh as(tgt&pay&T&F&E&A&R&Pay).
destruct(cut_state generic_only Yb5(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)as(v&pre&Lv&Path&Rv&Run&Same).
pose proof(YJ _ _(proj1 M)_ _ Rv)as Cv.
assert(Lp:lreach pay v c x).
{ rewrite E in Lv;destruct(YeE _ _ _ _ _ Lv)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YE3 _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
- exfalso;exact(free_out _ _ _ _ R In Q). }
destruct(pay_walk pay v c x args b ls rt Pay Cv Lp Here Entry)as(B&Mx&Ad).
split;[exact B|exists tgt,v,pre;repeat split;assumption].
Qed.
Section TrackCache.
Context(cacheTag:Ygj).
Lemma paid_links_prefix(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop)f0 pre r:let Layout:=fun x=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaB h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae h ev ->YZ h ->Layout h -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QKN.sender_site site=true) ->forall x p ls rt rv z,reached(before_mark Yb5(Yh f0))h site x ->YWF cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YBS x tx ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->YWF cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\Qc0.account_snapshot x z bs tx/\YBS z tx) ->YBS h tx ->evaluate(before_mark Yb5(Yh f0),h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\Layout pre/\Qc0.account_snapshot h pre bs tx/\Yl pre ev 88=Yl h ev 88/\YBS pre tx.
Proof.
intros Layout Kind M Fr Gap St Before After Buf Arena Seed Wr Lk0 Run Flow.
destruct(YiVO h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>(Layout x/\YpH h x ev) /\(Qc0.account_snapshot h x bs tx/\YBS x tx)).
assert(Move:forall x y,Ypj x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap&Lk);split.
- split;[exact(YuB cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(Gl&Dom&Byte&Low).
split.
2:{ refine(Yklm x y _ _ _ _ _ _ _ _ _ _ _ _(YIJ cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L)Lk _ Dom Byte Low).
intros g _;now rewrite Gl. }
exact(Ycg h x y bs tx Snap(Y4g cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ylr h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yae pre ev/\YZ pre) /\ record_words h pre rec).
{ refine(YgXt h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap&Lk) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Lk Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next&LkZ).
exact(conj(conj(conj Wz(conj ExtZ(conj(Ycg h x z bs tx Snap Next)LkZ)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(conj(Yjh h bs tx)Lk0)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap&Lk) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap(conj Word Lk)))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
Theorem paid_destroys {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yae s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->YcC bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YBS s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybl g ->(forall r t,evaluate(Ybl,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->cheap_destroys Ybl g) ->cheap_destroys(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YIJ cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site Yls(fun f=>in_list paid_names f||in_list paid_reach f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 paid_closed))|exact(proj2(proj2 paid_closed))]).
destruct(YjR Yls(in_list paid_names)(in_list paid_reach)(proj1 paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|[]].
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybl en)by exact(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb5(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaI;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeA s h1 ev rec MG1 Ex)Before After(Yee s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y0U s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YkmH input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yklp cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAa _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YkmI input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YUu h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Yct bs tx msg fence first pre addr ->Yct bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yci pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yje pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeA pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yef pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaI;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YuB cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QAY.
Module QQB.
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
Import Qqd QdA Qb3 Qh2 QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 QgO Qlm QwV Qsd QoM QlH Qf1 QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhP Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpG QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import Qf2 QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QT Qcf QiS Qje QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QcL QeH QvD QwK QvM Qvm.
Import QwF IRBackCapBuilderShift QgO Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QaQ QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Quk Qt3 Qfo Qrt Qdf QyE QAY Qyb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->cheap_destroys(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkV s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCJ s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvP start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyy s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_destroys(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnZ s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykln s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(generic_paid_cheap(item,(0,address))ws kb(YnZ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaL _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yq1;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma paid_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_cheap f k.
Proof.
intros Op B;unfold opcode_cheap,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds Ynt)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem call_covered:opcode_cheap(strlit "op_call")241.
Proof. apply(paid_covered 241);[now left|vm_compute;reflexivity]. Qed.
Theorem callcode_covered:opcode_cheap(strlit "op_callcode")242.
Proof. apply(paid_covered 242);[now right|vm_compute;reflexivity]. Qed.
End QQB.
Module QdNJ.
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
Import QT QU QaM MessageFields QsO QJ Qab QN Qn2.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
  Lemma YkmM {F}(s:state 64 F)vs ls rt n:Ya s(strlit "in_size")n ->extra.OPT_MMAP(eval s)YapV=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock s))(strlit "data_n")n.
Proof.
intros Arg Args Look.
cbn[YapV List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
End QdNJ.
Module QdNK.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpM Qdu Qav Qbc QaU QdC Qlf QjE Qau QBp QwY Qje Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QN QG QFH QGf QJM Qag Qcf QcF Qxj QDr Qaf Qaq QjN Qkm.
Import SiteTracker Qpf Qs4 QzY QCT QbM.
Import QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT Qav QdC Qaf Qaq QJ QN.
Import QBw Qa2j QaA3 QacV.
Local Opaque evaluate Yi guestAst.
Import QdMy QjX Qjz QaU QacV Qbc.
Local Opaque evaluate Yi guestAst.
  Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yah o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example YkhB:forallb(YaF run_site below)(functions guestAst)=true/\ reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YkhB as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdD _(@Yb3 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOP)as ->by(rewrite(Qcf.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yl in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi -> (forall p,reached Yh3 entry prologue p ->Yj p=Yj entry ->pairs_ok prologue p) ->pairs_ok Yh3 entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yh3 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcf.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdNK.
Module QdNL.
Import byte.
Import QFW Qaj QlN QD5 Qqd Qq5 QpM Qdu QdC Qlf QjE Qau QBp Qcl Qc5 QgM Qju QwY Qje Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QcQ QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QU QIV QD4 QIQ QKZ Qaa Qao Qbj QaG Qah QQ Qac QxL Qai QJ Qab QzS QY QN Qdf QG Qae Qba QFH QGf QJM Qag Qcf QcF Qxj Qb3 QDr Qhh QzQ Qaq QjN Qkm.
Import SiteTracker Qpf Qs4 QzY QCT Qar QbM.
Import QKI QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdC Qaj Qaq QJ QN.
Import QBw Qa2j QacV.
Local Opaque evaluate Yi guestAst.
Import QdMy Qjz QacV Qaj.
Local Opaque evaluate Yi guestAst.
Import QdNK QYK Qbg6 Qbg7 Q3c Q1c QdA.
Local Opaque evaluate Yi guestAst.
  Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yh3 entry ->late_run lower Yh3 entry ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->YzG entry child cr msg ->reached Yh3 entry prologue en ->Yj en=Yj entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yh3,entry)))).
{ destruct(evaluate(Yh3,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y2n input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yj en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:Yhw en child(cr+n2w 103)%w).
{ apply(Yuy entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->Yhw x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Yuy en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYW input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfRW input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High Emit Ac Call Enter o t Run Flow).
Qed.
  Definition open_more(z p:S)m child:=exists entry cr,reached Yfi z Yh3 entry/\reached Yh3 entry prologue p/\Yj p=Yj entry/\ scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yeq(w2n cr)(globals entry) /\Yhw entry child(cr+n2w 103)%w/\ Yl p child 64=Yl z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfi z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok Yfi z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]Yfi z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbD _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yh3)by(rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
  assert(Gas:Yl x child 64=Yl z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yq6 op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YHC op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybt op m 120)Open)as Length.
destruct(YaxD op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybt op m 120)Length(Ybt op m 40)(Ybt op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yo;change(dimword 64)with 18446744073709551616;lia. }
unfold Yl at 1;rewrite Keep.
- change(Yl opened child 64=Yl z m 40);rewrite G64,<-(Ybt op m 40);unfold Yl;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Yuy x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yl at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygj).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yfi z ->late_run lower Yfi z ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yda cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Yct bs tx msg fence first z sender ->Yct bs tx msg fence first z recipient ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Yfi z.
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
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yef z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfc z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yda cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YIX cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZA key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yo by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:YzG entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yef p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yl;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Yct bs tx msg fence first z key ->Yct bs tx msg fence first entry key).
{ intros key K0;apply(YgL p entry);[intros Ow;apply YhO;exact(eq_sym Ep)|exact(YgL z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yl;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdNL.
Module QdNM.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpM Qdu Qlf QjE Qau QBp QwY Qje Qbs Qss QHh QHj QEk Qas QiS QbK QaE QbX QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM QcF Qxj QDr.
Import Qaf Qaq SiteTracker Qpf Qs4 QzY QCT.
Import Qar QvP QKO QgO Qh6 QJI.
Import QtG QaM MessageFields Qa6.
Import Qam.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QIV QD4 QIQ QKZ Qbj Qah QbM Qac QxL Qai QJ Qab QzS QY Qdf QG Qba.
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
Import Qao QQ Qaa QKI Qpl QmO Qk4 QaO Qk9 Qn2 Qkm QjN Quc Qsu QsO QCA QzQ QJL QBw.
Import Quc Qsu QsO QCA QzQ QJL QTT QdNJ QbtK QbtJ Qa59 QBw Qyb QdMy QdNK QdNL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=QtG.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybl s c x ->YN c(strlit "start_child")a ->exists v,reached Ybl s message_site v/\lreach message_site v c x/\YCd call_keys s v/\globals v=globals s/\ (forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybl s)as Root;rewrite begin_generic_shape in L;change(reached Ybl s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YF6(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yap6)))s)in Root.
destruct(YmG _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeE _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNJ y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YmG _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QkN.YTj _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YWZ(snd YyG))u c x)in L3.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YfU _ _ _ _ _ _ Bad Here N1)|].
destruct(YapY _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybl s(snd YyG)u)in Dr;rewrite S1 in L4,Dr.
destruct(YmG _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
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
assert(Other:framed key YF6=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybf key YF6 Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yl x m 40=panSem.Word g0/\Yl x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yaa _ _ _ _ L)as Visit.
unfold QtG.child_msg_site,Ybl in L;rewrite YapW in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKJ(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YSt en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeE _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YfU(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(Yh93 v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YkmM v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(Yh92 en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YapT en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfi(YiP e) ->pairs_ok Yfi(YiP e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yu7 _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yapb e K))in Run;injection Run as<-.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size -> (forall z m,reached Ybl g Yfi z ->generic_open g z m ev rec ->Yl z m 40=panSem.Word gas ->Yl z m 96=panSem.Word size ->pairs_ok Yfi z) ->pairs_ok Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybl g(proj1 M)ltac:(vm_compute;reflexivity)_).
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
pose proof(reached_trans _ _ _ _ _ _ Rv(YbD _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YiP e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YiP e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YiP e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJ6;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDc g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLm;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygj).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl g ->late_run lower Ybl g ->Ya6 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yda cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Ybl g.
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
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgL g z _ _ _ _ _ sender Pass Sender)(YgL g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdNM.
Module QdNN.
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
Import QN QT Qe9.
Import Ast.
Import QdL Qa1 Qa1T.
Import backend_common.
Import Qet Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import QZ QaG Qao Qc2 Qbm QaI QiF QaeN.
Local Opaque YT4.
Import QaD QaN Qam QaeS QaeO.
  Lemma YkmN cur d fee:YVK((cur+d)/32)=YVK(cur/32)+fee ->cur mod 32=0 ->d mod 32=0 ->3*d<=32*fee.
Proof.
intros Price A B.
pose proof(N.div_mod cur 32 ltac:(discriminate))as C;rewrite A in C.
pose proof(N.div_mod d 32 ltac:(discriminate))as D;rewrite B in D.
set(w:=cur/32)in*;set(v:=d/32)in*.
replace((cur+d)/32)with(w+v)in Price by(rewrite C,D;replace(32*w+0+(32*v+0))with((w+v)*32)by lia;now rewrite N.div_mul by discriminate).
unfold YVK in Price.
pose proof(N.div_le_mono(w*w)((w+v)*(w+v))512 ltac:(discriminate)ltac:(nia)).
lia.
Qed.
Theorem YkmO {F}(s t:state 64 F)ev cur fee delta gas:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n fee<=gas ->gas<=200000000 ->3*w2n delta<=32*w2n fee.
Proof.
intros M Fr Ev Len Roof Al Run Paid Budget.
assert(Fin:fee<>YjW)by(intro E;subst fee;change(w2n YjW)with 18446744073709551615 in Paid;lia).
destruct(YdHm _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=YjW)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=YjW))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yl m ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(YgZ 32)=Some saved)in Read;rewrite(Ye4 m ev 32 cur Em(Ycn m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaE store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbQ entry v _ _ _ _(YdJ entry _ ev 32 Em)W First)))as Cell.
destruct(Ybm _ _ _ _ First)as(Lv&Gv).
assert(EvV:YF v ev)by(unfold YF;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(YdHm _ _ _ _ _ _ _(YI _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaE store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybm _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=YjW)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=YjW))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply YuE in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>YjW)by(intro Eq;assert(T:bool_decide(g=YjW)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>YjW)by(intro Eq;assert(T:bool_decide(f=YjW)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px&Fx).
destruct(SecondPrice ev(cur+x)%w Fr EvV Cell Align NZ)as(Py&Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
rewrite Add in Py;rewrite Dsum,Fsum.
apply(YkmN(w2n cur)(w2n x+w2n y)(w2n f+w2n g));[rewrite N.add_assoc,Py,Px;lia|exact Al|].
rewrite<-Dsum;exact Axy.
Qed.
End QdNN.
Module QdNO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qbe8 Qq6 QZ QT Qak1 Qac3 Qao QaG Qh0 QaM QQ QaMh Qft Qax QaeN Qae8 QJ Qab Qaj QrP QN QeA.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YT4.
Import QrP Qae8 QbEO Qbdz Qbe2 QbeG QaO QdNN QaM.
  Theorem YkmP {F} cc(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=30000002 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate((Ygdu cc key tail),s)=(Some(panSem.Return rv),t) ->exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(Yjv i j k l) /\w2n(Yhx i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Ygdu cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yht);(strlit "n1",Yht);(strlit "s2",Yht);(strlit "n2",Yht)],(Y91,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFO v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFO v(eq_sym H))as(a1&b1&c1&d1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFO v(eq_sym H))as(i1&j1&k1&l1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFO v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdFo entry z value C Body)as(f&delta& -> &Limit).
pose proof(YddE entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd6o st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yl u ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(YgdV cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap2 Qu Region)as(Fin&Paid).
assert(Afford:w2n f<=30000002)by lia.
pose proof(YkmO entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia)ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(YfTm entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia)eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover&_).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
Theorem YkmQ {F} (s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=30000002 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(YgdB key tail,s)=(Some(panSem.Return rv),t) ->exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(Yjv i j k l) /\w2n(Yhx i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YgdB key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yht);(strlit "n1",Yht);(strlit "s2",Yht);(strlit "n2",Yht)],(Y91,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFO v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFO v(eq_sym H))as(a1&b1&c1&d1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFO v(eq_sym H))as(i1&j1&k1&l1& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFO v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdFo entry z value C Body)as(f&delta& -> &Limit).
pose proof(YddE entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd6o st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yl u ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygd7 u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap2 Qu Region)as(Fin&Paid).
assert(Afford:w2n f<=30000002)by lia.
pose proof(YkmO entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia)ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(YfTm entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia)eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover&_).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
  Fixpoint swap(mark:prog 64->bool)(r p:prog 64):prog 64:=if mark p then r else match p with|Dec k sh e b=>Dec k sh e(swap mark r b) |Seq a b=>Seq a(swap mark r b) |DecCall k sh f a q=>DecCall k sh f a(swap mark r q) |_=>p end.
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Local Ltac decided:=match goal with|- context[bool_decide ?P]=>let H:=fresh in assert(H:bool_decide P=true)by(apply bool_decide_spec;first[reflexivity|assumption|congruence]);rewrite H;clear H end.
Lemma YkmR {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists z,evaluate(swap mark stop p,s)=(Some(panSem.Return(ValWord(n2w 0))),z).
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _(z&R)|a b s mid E A _(z&R)|k sh f args q s pc ls rt v mid E En Run Sv Sr _(z&R)].
- destruct target;cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;subst sh;decided;change(set_locals(locals s|+ (k,v))s)with(set_var k v s);rewrite R;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact R.
- cbn[swap];rewrite E;destruct En as(vs&Args&Look&Tick);eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,Run;repeat decided;cbn[andb];first[rewrite R;reflexivity|change(set_locals(locals s|+ (k,v))mid)with(set_var k v(set_locals(locals s)mid));rewrite R;reflexivity|match goal with|- ?G=>fail 1 G end].
Qed.
Lemma YkmS {F} mark keys target(u:state 64 F)p s:caller_path mark target u p s ->forall t,prefix_target mark keys p=Some t ->t=target/\YCd keys s u.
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
End QdNO.
Module QdNP.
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
{ destruct k as[[vs[[eid h]|]]|];cbn[YBX];generalize(rate*(crepSem.clock s-crepSem.clock u));lia. }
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
all:destruct k as[[rts[[tag h]|]]|];cbn[YBX]in*.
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
- unfold Yal0. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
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
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YJn];try solve[injection E as<- <-;lia].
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
End QdNP.
Module QdNQ.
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
Import Qbsw Qbss Qbt4 Qbt6 Qbsp Qbt7 QZ QT Qgz Qem Qao Qfo Qws Q2a QaY QaM QQ Qbd Qac Qbe5 QJ Qly Qa55 QY QN QG Qa3 Qf3 QHV QR3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbt8.
  Theorem YkmT(start a h site:S)op ev rec gas:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev -> (forall x,caller_path Yun(request_site(YPY body))x body h ->YmP a ev rec x/\spendable x ev+2<=spendable a ev) ->caller_path YgC(Y6N body)site body h ->eval site YIw=Some(ValWord gas) ->spendable site ev+w2n gas+2<=spendable a ev.
Proof.
intros body Kind M At Fr Gap Before Path Field.
assert(Cut:prefix_target(fun p=>YgC p||Yun p) []body=Some(request_site(YPY body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(Yh8f _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.
pose proof(YIY a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(Yh8i u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Field)as(rest&More&R&Vr&Debit).
assert(Shape:YOb body=Seq(discard "extend_memory"[Y4p])(YgdJ op))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y3f _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(Yh8c start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(Yh8d op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybn,Yl;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End QdNQ.
Module QdNR.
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
Import QE5 QFZ QFy QcVx QdND.
Import QS9 QN5 Qa6.
Import Qss Q19 QyV Qfo QcVu QyJ Qs4 Qey QZO Qgv QcRN QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf.
Import QcVi QW6 QcMg QbM QcRL QcTh QcOX Qau QcVj QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QcLT QjE QcTg QcOL QcOY Q9G Q9q Qy3 QdMY QdMZ QXM Qyp QFa QI2 QZ QU QcMT Qfs Qpx QcOd QcR3 QcVk Q4h QcVn Qmq Q6p Qqd Qa4 Qao QaG Qbq QaR QaH Qac Qq5 QlN Qsl Qsk Qr2 Qsm Qwx QhP Qha QjB QT QvL Qsp.
Import QwV Qv6.
Import QdA Qas FrameIterationWork QQ Qbz Qiv QJ Qab Qwk Qsc QfY Qfp QpV QN QG.
Import Qaf Qaq QzU QcOF QzS Q2E Qqf Qav SiteTracker QcF QdMd QdMg QdMp Qlm Qh6.
Import QbK QdMa QdMx QdNH QdNI QUr Qlf QED QFE QDc QjN QeL Qt3 QyE QNi QBw Qaa Qbu QgS QlW Qak QacV Qbc Qaj QzB Qcn QsY Qff Qbsv QBj Qbo Qem Qcl Qft Qq6 QrP QCI QEZ Qbsp Qkm Qbss Qcx Qbsw QbeH Qbe2 Qa53 QaM Qa3 Qf3 Qkp QvP QAY QdNO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YkmU {F}(s:state 64 F)args vs p ls rt:List.nth_error args 9=Some(Var Local(strlit "isz")) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->exists size,Ya s(strlit "isz")size/\FLOOKUP ls(strlit "in_size")=Some(ValWord size).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdE2 in Types.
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
destruct(Qey.mmap_nth _ _ _ _ _ Eval First)as(rv& [= <-] &Arg).
exists size;split;[exact Arg|reflexivity].
Qed.
Local Abbreviation generic_only:=(Ylk[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Lemma YkmV k sh src b(e:S)q x i j m n:FLOOKUP(locals e)src=Some(Yjv i j m n) ->code e=Yi ->lreach(DecCall k sh(strlit "sat_word")[Var Local src]b)e q x ->generic_only q=true ->exists u,lreach b u q x/\FLOOKUP(locals u)k=Some(ValWord(Yhx i j m n)) /\Yx u=Yx e/\code u=Yi/\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Val Ce L Q;destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&_&Next)].
- vm_compute in Q;discriminate Q.
- destruct(YAm _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz&Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
assert(Out:val=ValWord(Yhx i j m n)).
{ pose proof En as(vs&Args&Look&_);rewrite Ce in Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Val in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yht)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
refine(YdHT _ z i j m n val _ Run);reflexivity. }
eexists;split;[exact Next|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[now rewrite Out|contradiction]|]].
split;[unfold Yx;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Definition call_op op:=op=241 \/op=242 \/op=244 \/op=250.
Definition is_mark(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "is")|_=>false end.
Definition YkmW op:=((op=?241)||(op=?242))%bool.
Definition YkmX op:=if YkmW op then Yb5 else is_mark.
Definition quote_at op:=if YkmW op then paid_quote op else YgdB(Yhu op)(after_access(Yh(Yax op))).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Definition size_tail op:=swap(YkmX op)stop(after_access(Yh(Yax op))).
Definition YkmY f:=arithmetic_reader 5 f||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Definition YkmZ:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "op_mcopy";strlit "op_call";strlit "op_callcode";strlit "op_delegatecall";strlit "op_staticcall"].
Definition Ykma f:=negb(in_list YkmZ f).
Definition Ykmb op:bool:=Yjp Yni(effect_function Yh8K 5)(before_mark YgdC(Yh(Yax op))) &&reached_prefix_check YgdC Ykma(arithmetic_read_only(arithmetic_reader 5))YkmY(Yh(Yax op)).
Example quote_paths op:call_op op ->let body:=Yh(Yax op)in prefix_target(fun p=>YkmX op p||YgdC p)[]body=Some(quote_at op) /\YkmX op(quote_at op)=false/\ (match prefix_target(YkmX op)[strlit "in_size"](quote_at op)with Some _=>true|None=>false end)=true/\Ykmb op=true.
Proof. intros[->|[->|[->| ->]]];vm_compute;repeat split;reflexivity. Qed.
Definition Ykmc(p:prog 64):list(exp 64):=match p with panLang.Call _ _ a=>a|DecCall _ _ _ a _=>a|_=>[]end.
Definition Ykmd(p:prog 64):Prop:=p=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(Ykmc p) \/ (p=DecCall(strlit "started")(dc_sh p)(strlit "generic_call")(Ykmc p)(dc_q p) /\hasc(strlit "generic_call")(dc_q p)=false).
Definition size_shape(pay:prog 64):Prop:=pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\ dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")[Var Local(strlit "in_size")](dc_q(dc_q pay)) /\ dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\ dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\ Ykmd(dc_q(dc_q(dc_q(dc_q pay)))) /\ List.nth_error(Ykmc(dc_q(dc_q(dc_q(dc_q pay)))))0=Some YIw/\List.nth_error(Ykmc(dc_q(dc_q(dc_q(dc_q pay)))))9=Some(Var Local(strlit "isz")).
Lemma Ykme p(e:S)c x args:Ykmd p ->lreach p e c x ->YN c(strlit "generic_call")args ->x=e/\args=Ykmc p.
Proof.
intros[E|(E&N)]L Here.
- rewrite E in L;pose proof(fun H=>lone_call _ _ _ _ _ _ H L)as Lone;destruct(Lone Logic.I)as(-> & ->).
cbn[YN]in Here;split;[reflexivity|destruct Here as(_&Eq);first[exact Eq|exact(eq_sym Eq)]].
- rewrite E in L;destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
+cbn[YN]in Here;split;[reflexivity|destruct Here as(_&Eq);first[exact Eq|exact(eq_sym Eq)]].
+exfalso;exact(YfU _ _ _ _ _ _ Tail Here N).
Qed.
Lemma Ykmf pay(v:S)c x args b ls rt i j m n:size_shape pay ->code v=Yi ->FLOOKUP(locals v)(strlit "in_size")=Some(Yjv i j m n) ->lreach pay v c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->exists gas,eval v YIw=Some(ValWord gas) /\eval x YIw=Some(ValWord gas) /\ Ya(set_locals ls(dec_clock x))(strlit "gas")gas/\Ya(set_locals ls(dec_clock x))(strlit "in_size")(Yhx i j m n).
Proof.
intros(E1&E2&E3&E4&E5&A0&A9)C Size L Here Entry.
pose proof(Yu7[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1&L1&M1&C1&Slots1).
assert(Size1:FLOOKUP(locals e1)(strlit "in_size")=Some(Yjv i j m n))by(rewrite Slots1 by discriminate;exact Size).
rewrite E2 in L1;destruct(YkmV _ _ _ _ _ _ _ _ _ _ _ Size1 C1 L1 Q)as(e2&L2&Isz&M2&C2&Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3&L3&M3&C3&Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4&L4&M4&C4&Slots4).
destruct(Ykme _ _ _ _ _ E5 L4 Here)as(-> & ->).
pose proof Entry as(vs&Eval&Look&_);rewrite C4 in Look.
destruct(Yh7x _ _ _ _ _ _ A0 Eval Look)as(gas&Fwd&Gas).
destruct(YkmU _ _ _ _ _ _ A9 Eval Look)as(size&Isz4&Len).
unfold Ya in Isz4;rewrite Slots4,Slots3,Isz in Isz4 by discriminate;injection Isz4 as<-.
exists gas;split;[|split;[exact Fwd|split;[exact Gas|exact Len]]].
unfold YIw in Fwd|- *;cbn[eval]in Fwd|- *;rewrite Slots4,Slots3,Slots2,Slots1 in Fwd by discriminate;exact Fwd.
Qed.
Definition Ykmg op:=match prefix_target is_mark[](Yh(Yax op))with Some p=>p|None=>panLang.Skip end.
Example size_cut_check:size_shape YvO/\size_shape cc_pay/\size_shape(Ykmg 244) /\size_shape(Ykmg 250).
Proof. vm_compute;repeat split;first[left;reflexivity|right;split;reflexivity|reflexivity]. Qed.
Example quiet_cut_check op:op=244 \/op=250 ->prefix_target is_mark[](Yh(Yax op))=Some(Ykmg op) /\ free(before_mark is_mark(Yh(Yax op)))=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Lemma Ykmh op(h:S)c x args:call_op op ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->exists pay v tgt,caller_path(YkmX op)tgt v(Yh(Yax op))h/\lreach pay v c x/\size_shape pay.
Proof.
intros Op L Here.
pose proof(Yu7[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Kind:(op=241 \/op=242) \/(op=244 \/op=250))by(unfold call_op in Op;tauto).
destruct Kind as[Paid|Quiet].
- destruct paid_cut as(T1&T2&F1&F2&S1&S2&A1&A2&R1&R2).
assert(Sh:exists tgt pay,prefix_target Yb5[](Yh(Yax op))=Some tgt/\free(before_mark Yb5(Yh(Yax op)))=true/\ tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true/\free(rest tgt)=true/\size_shape pay).
{ destruct Paid as[->| ->];[exists YTQ,YvO|exists YTR,cc_pay];repeat(split;[assumption|]);apply size_cut_check. }
destruct Sh as(tgt&pay&T&F&E&A&R&Pay).
destruct(cut_state generic_only Yb5(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)as(v&pre&Lv&Path&Rv&Run&Same).
exists pay,v,tgt;split;[replace(YkmX op)with Yb5 by(destruct Paid as[->| ->];reflexivity);exact Path|split;[|exact Pay]].
rewrite E in Lv;destruct(YeE _ _ _ _ _ Lv)as[(-> &_)|[In|(z&_&In)]].
+contradiction Here.
+destruct(YE3 _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
+exfalso;exact(free_out _ _ _ _ R In Q).
- destruct(quiet_cut_check op Quiet)as(T&F).
destruct(cut_state generic_only is_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)_ _ h c x T F Q L)as(v&pre&Lv&Path&_).
exists(Ykmg op),v,(Ykmg op);split;[replace(YkmX op)with is_mark by(destruct Quiet as[->| ->];reflexivity);exact Path|split;[exact Lv|]].
destruct Quiet as[->| ->];apply size_cut_check.
Qed.
Example quote_closed:forallb(YaF YgdC Ykma)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykmi op(h x:S)q ev rec:call_op op ->mapped h ->YH ev ->Ya7 h ev rec ->reached(Yh(Yax op))h q x ->YgdC q=true ->spendable x ev=spendable h ev.
Proof.
intros Op M Fr St At Mark.
destruct(quote_paths op Op)as(_&_&_&Chk);apply andb_true_iff in Chk as(_&Prefix).
refine(proj2(reached_prefix_sound YgdC Ykma(arithmetic_read_only(arithmetic_reader 5))YkmY(Yh(Yax op))h(fun s=>Ya7 s ev rec/\spendable s ev=spendable h ev)_ _ _ quote_closed _ Prefix h q x(proj1 M)(reached_root _ _)(conj St eq_refl)At Mark)).
- intros s t Same(S1&S2);split;[exact(YiI s t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybn,Yl;now rewrite(f_equal fst Same:memory t=memory s).
- intros p Pure u r t Now(S1&S2)Run _.
pose proof(YdD _(@Yb3 _ 5)p Pure u t r(YJ _ _(proj1 M)_ _ Now)Run)as Same.
split;[exact(YiI u t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybn,Yl;now rewrite(f_equal fst Same:memory t=memory u).
- intros p f args Ok Called.
unfold YkmY in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|Pop]|Mask].
+intros u b ls rt r t Now(S1&S2)Enter Run Flow.
destruct(YAm _ _ _ _ _ _ _ _ Pure(YJ _ _(proj1 M)_ _ Now)Enter Run)as(Mz&Gz).
assert(Same:Yx t=Yx u)by(unfold Yx;now rewrite Mz,Gz).
split;[exact(YiI u t ev rec Same S1)|].
rewrite<-S2;unfold spendable,Ybn,Yl;now rewrite Mz.
+refine(YfJu _ h ev rec _ M Fr p f args _ Called).
apply bool_decide_spec in Pop;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Mask;subst f;intros u b ls rt r t Now(S1&S2)Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Now)as Mu.
pose proof Enter as(vs&_&Found&_);assert(Lg:=Found);rewrite(proj1 Mu)in Lg.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs b ls rt Lg(set_locals ls(dec_clock u))t ex(proj1 Mu)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Found)as ->.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
pose proof S1 as(Ev&Cur&Em&Pl).
destruct(Yxl(set_locals ls(dec_clock u))t ev v(proj1 Mu)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(Gl&Mem).
change(globals t=globals u)in Gl.
assert(Low:forall i,i+8<=240 ->Yl t ev i=Yl u ev i).
{ intros i I;unfold Yl;apply Mem;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite<-S2;unfold spendable,Ybn;rewrite !Low by lia;reflexivity].
split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Em|]]].
destruct Pl as(base&sp&cap&fp&top&B8&B16&B232&Rest);exists base,sp,cap,fp,top;rewrite !Low,Gl by lia;exact(conj B8(conj B16(conj B232 Rest))).
Qed.
  Theorem Ykmj op(o h v:S)tgt ev rec:call_op op ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YmP o ev rec h ->spendable h ev<=30000002 ->caller_path(YkmX op)tgt v(Yh(Yax op))h ->exists i j m n,FLOOKUP(locals v)(strlit "in_size")=Some(Yjv i j m n) /\w2n(Yhx i j m n)<=2^32.
Proof.
intros Op M Fr Gap View Gas Path.
destruct(quote_paths op Op)as(Cut&Off&Keep&Chk).
apply andb_true_iff in Chk as(ChkV&_).
destruct(YWk _ _ _ _ _ _ _ Path Cut Off)as(x&Early&After).
destruct(YfM _ _ _ _ _ Early)as(pre&Run&Same).
pose proof(Yh8N _ _ _ o ev rec _ ChkV M Fr Gap View Run Logic.I)as Vp.
assert(Mark:YgdC(quote_at op)=true)by(destruct Op as[->|[->|[->| ->]]];reflexivity).
pose proof(Ykmi op h x _ ev rec Op M Fr(proj1(proj1(proj1(proj1 View))))(cut_path_reaches _ _ _ _ _ Early)Mark)as Dx0.
pose proof(YIY o pre x ev rec(eq_sym Same)Vp)as Vx.
assert(Dx:spendable x ev<=30000002)by lia.
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Early))as Mx.
destruct Vx as(((Stack&_) &Buf&Ar) & (cur&Len&Al)).
pose proof(proj1(proj1 Stack))as Ev.
pose proof(Ybt x ev 64)as Gx.
assert(Bound:w2n(Y8(memory x)ev 64)<=30000002)by(unfold spendable,Ybn in Dx;rewrite Gx in Dx;cbn[theWord]in Dx;lia).
assert(Roof:w2n cur<=scratchEnd).
{ destruct Buf as(fp&Fp&Base&Cap&Below);destruct Ar as(hp&fp1&sp& (_&Fp1&_) & (_&_&_&Fs&Top&_)).
rewrite Fp in Fp1;injection Fp1 as<-.
rewrite Ybt in Len;injection Len as Len;rewrite Len in Cap;lia. }
destruct(YkmR _ _ _ _ _ After)as(z&Ret).
assert(Size:exists i j m n,FLOOKUP(locals x)(strlit "in_size")=Some(Yjv i j m n) /\w2n(Yhx i j m n)<=2^32).
{ destruct Op as[->|[->|[->| ->]]].
- exact(YkmP false x z ev _ cur(Yhu 241)(size_tail 241)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YkmP true x z ev _ cur(Yhu 242)(size_tail 242)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YkmQ x z ev _ cur(Yhu 244)(size_tail 244)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(YkmQ x z ev _ cur(Yhu 250)(size_tail 250)_ Mx Fr Ev Gx Bound Len Roof Al Ret). }
destruct Size as(i&j&m&n&Size&Fit).
destruct(prefix_target(YkmX op)[strlit "in_size"](quote_at op))as[t|]eqn:K;[|discriminate Keep].
destruct(YkmS _ _ _ _ _ _ After t K)as(_&Slots).
exists i,j,m,n;split;[rewrite(Slots(strlit "in_size")(or_introl eq_refl));exact Size|exact Fit].
Qed.
End QdNR.
Module QdNS.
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
Import QuQ QE5 QFZ QFy QcVx QdND.
Import QS9 QN5 Qa6.
Import Qss Q19 QyV Qfo QcVu QyJ Qs4 QZO Qgv QcRN QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf.
Import QcVi QW6 QcMg QbM QcRL QcTh QcOX Qau QcVj QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QcLT QjE QcTg QcOL QcOY Q9G Q9q Qy3 QdMY QdMZ QXM Qyp QFa QI2 QZ QU QcMT Qfs Qpx QcOd QcR3 QcVk Q4h QcVn Qmq Q6p Qqd QbW Qa4 Qao Qbq QaR QaH Qac Qq5 QlN Qsl Qsk Qr2 Qsm QhP Qha QjB QT QvL Qsp.
Import QwV Qv6.
Import QdA Qas FrameIterationWork QQ Qbz Qiv QJ Qab Qwk Qsc QfY Qfp QpV QN QG.
Import Qaf Qaq QzU QcOF QzS Q2E SiteTracker QcF QdMd QdMg QdMp Qlm Qh6.
Import QdMa QdMx QdNH QdNI QUr Qlf QED QFE QjN QeL Qt3 QyE QNi QBw QacV Qaj Qbsv Qem QrP QCI Qkm Qbsw QaM QbE Qar Qa3 Qf3 Qkp QvP QAY QdNO.
Open Scope N_scope.
Import ListNotations.
Import Qbsw QuQ Qrg QcVa Qly QHV QcYi QcYg QcYk QcYp Qbt8 QSZ QdNQ QdNR.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas/\Ya g(strlit "in_size")size/\w2n size<=2^32/\w2n gas<=200000000.
Lemma start_view(s h:S)ev rec:Yj h=Yj s ->YaB s ev rec ->Yae s ev ->YZ s ->YdK s ev ->YmP s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YIY s s h ev rec(f_equal(@Yx _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yj h=Yj s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybn,Yl;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->Yj h=Yj s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s ->YdK s ev ->spendable s ev<=30000002 ->YidS h(Yax op)ev rec -> (forall o node a0,YN node(strlit "get_account")a0 ->Y9p(YeI op)h o ev rec node(strlit "get_account")a0) ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(Ykmh op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(Ykmj op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(Ykmf pay v c x args b ls rt i j m n Shape(YJ _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&Fv&_&Gas&Len).
assert(Path':caller_path Yb5 tgt v(Yh(Yax op))h).
{ replace Yb5 with(YkmX op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(Yidb s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_&a0&b0&c0&d0&gas' &_&Fv' &Paid).
rewrite Fv in Fv';injection Fv' as<-.
exists(Yhx i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yax op))h ->mapped s ->Yj h=Yj s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s ->YdK s ev ->spendable s ev<=30000002 ->YidJ h(Yax op)ev rec ->lreach(Yh(Yax op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(Ykmh op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(Ykmj op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(Ykmf pay v c x args b ls rt i j m n Shape(YJ _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&_&Fx&Gas&Len).
assert(Start:caller_path YgC(Y6N(Yh(Yax op)))x(Yh(Yax op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d& ->).
destruct(Yklh d)as(Cut&N1&Free&_).
destruct(cut_state(Ylk[strlit "generic_call"])YgC ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yax(quiet_op d)))_ h c x Cut Free(Yu7[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w&pre&In&Cp&_).
destruct(Ygc _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
- destruct d;exact Cp.
- exfalso;exact(YfU _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path Yun(request_site(YPY(Yh(Yax op))))y(Yh(Yax op))h ->YmP s ev rec y/\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(YidN s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V&P);split;[exact V|lia]. }
pose proof(YkmT start s h x op ev rec gas Op M At Fr Gap Before Start Fx)as Paid.
exists(Yhx i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QdNS.
Module QdNT.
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
Import QE5 Qb0 QFZ QFy Qnl Qba Qhv QcVx QdND.
Import QS9 QN5 Qa6.
Import Qss Q19 QyV Qbj Qfo QcVu QyJ Qs4 Qk4 QZO Quz Qkp QaM Qgv QcRN QUx Q9p Q8q Q5Y QcRG QcR8 QcTe QcTf.
Import QcVi QW6 QcMg QbM QcRL QcTh QcOX Qau QcVj QdMX QdMW QdMS QdMT QdMQ QdML QdMV QdMU QcLT QjE Qbo QcTg QcOL QcOY Q9G Q9q Qy3 QdMY QdMZ QXM QgL Qyp QFa QI2 QU QcMT Qfs Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p Qqd QnK QbW Qa4 Qao QaG QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm QhP Qha QY QjB QT QvL Qsp QfJ.
Import QwV Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QN QG QdS Qar.
Import QzU Qqh QcOF QzS Q2E Qay SiteTracker QcF QdMd QdMg QdMp Qlm QgO Qh6.
Import QbK QdMa QdMx QdNH QdNI Qdf QUr Qlf QED Qkm QjN QeL Qs6 Qt3 QyE QNi.
Open Scope N_scope.
Import ListNotations.
Import QWC QcYs QcYk Qem Qf3 QAY QdMy QdNS.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Yda cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yae s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->YcC bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YBS s tx ->YdK s ev ->spendable s ev<=30000002 -> (forall g sp sender recipient size gas,reached QG.entry_call start Ybl g ->(forall r t,evaluate(Ybl,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Yct bs tx msg fence first g sender ->Yct bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Ybl g) ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YIJ cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yide input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ) (fun o node a0 Here0=>YiVH o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0 D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybl en)by exact(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb5(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaI;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeA s h1 ev rec MG1 Ex)Before After(Yee s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y0U s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YkmH input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yklp cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAa _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YkmI input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YUu h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Yct bs tx msg fence first pre addr ->Yct bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yci pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yje pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeA pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yef pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaI;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YuB cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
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
Import Qqd QdA Qb3 Qh2 QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qsd QoM QlH Qf1 QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhP Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpG QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QT QiS Qje QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QaQ QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Qt3 Qfo Qrt Qdf QyE QAY Qyb.
Open Scope N_scope.
Import Qem Qf3 QQB QdMy QdNM QdNT.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->pairs_ok(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkV s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCJ s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvP start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyy s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnZ s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykln s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnZ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaL _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yq1;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdNU.
Module QdNV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qav Qam QcR Qbp Qd2 Qjz QdC Qaq QJ QbF QN.
Import extra.
Import Q9R Qacp QEe Qjr.
  Open Scope N_scope.
Local Definition emit_site(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qd2.callees Yk8).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.
Local Example no_emit_away_from_transfer_branch:forallb(YaF emit_site dispatch_name)(functions guestAst)=true/\ excludes_site emit_site dispatch_name Yk8=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvA Yk8)).
Proof. reflexivity. Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match YvA with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:YvA=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma zero_transfer_guard {F}(en:state 64 F)msg:memaddrs en(msg+n2w 136)%w ->Yl en msg 136=Word(n2w 0) ->eval(YD9 en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YD9 en msg).
pose proof(Ybg s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YMX s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0)) |_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.
Theorem Ykmk {F}(en caller:state 64 F)site args ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->Yl en msg 136=Word(n2w 0) ->reached prologue en site caller ->YN site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:emit_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaU emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YYN en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ybb _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YD9 en msg)in*.
destruct(Ya5 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;rewrite Off in Tested;injection Tested as<- end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaU emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaU emit_site dispatch_name Closed Yk8 at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
Lemma zero_test_entry {F}(s:state 64 F)body ls rt:code s=Yi ->QJ.entry_call(set_var(strlit "v")YKy s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->body=Yh guestFn_u256_is_zero/\FLOOKUP ls(strlit "a")=Some YKy.
Proof.
intros C(vs&Args&Lookup&_).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YKy s))[Var Local(strlit "v")]=Some[YKy]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _;split;reflexivity|discriminate Lookup].
Qed.
Lemma Ykml {F}(s caller:state 64 F)site:code s=Yi ->eval s Yd8T=Some YKy ->reached guarded_transfer s site caller ->emit_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_emit_away_from_transfer_branch as(Closed&_).
destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])Yd8T(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s Yd8T=Some _|-_=>rewrite V in Eq;injection Eq as<- end.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(p&u&Edge&Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer YvA prologue guestFn_frame_prologue Yh body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &_)end.
pose proof(YaU emit_site dispatch_name Closed(Yh guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YKy s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> &Arg)end.
match goal with E:evaluate(Yh guestFn_u256_is_zero,?st)=_|-_=>rewrite(Yd8U st Arg)in E;injection E as<- <- end.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(p' &u' &Branch&Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(strlit "z"=strlit "z"))in E;[injection E as<-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;pose proof(YaU emit_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.
Theorem Ykmm {F}(en caller:state 64 F)site args ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->YiQ en msg ->reached prologue en site caller ->YN site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag&Field& [->|Value]).
{ exact(Ykmk en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:emit_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaU emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YYN en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ybb _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YD9 en msg)in*.
destruct(Ya5 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s Yd8T=Some YKy).
{ unfold Yd8T;cbn[eval];rewrite(Ybg s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+exact(Ykml s caller site Code V After Move).
+pose proof(YaU emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaU emit_site dispatch_name Closed Yk8 at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QdNV.
