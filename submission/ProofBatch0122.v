From Candidate Require Import ProofBatch0000 ProofBatch0058 ProofBatch0023 ProofBatch0092 ProofBatch0025 ProofBatch0007 ProofBatch0018 ProofBatch0024 ProofBatch0046 ProofBatch0090 ProofBatch0002 ProofBatch0003 ProofBatch0013 ProofBatch0012 ProofBatch0085 ProofBatch0035 ProofBatch0022 ProofBatch0121 ProofBatch0096 ProofBatch0098 ProofBatch0021 ProofBatch0054 ProofBatch0010 ProofBatch0063 ProofBatch0062 ProofBatch0034 ProofBatch0036 ProofBatch0086 ProofBatch0040 ProofBatch0001 ProofBatch0039 ProofBatch0055 ProofBatch0045 ProofBatch0070 ProofBatch0014 ProofBatch0067 ProofBatch0057 ProofBatch0081 ProofBatch0064 ProofBatch0082 ProofBatch0053 ProofBatch0091 ProofBatch0069 ProofBatch0065 ProofBatch0044 ProofBatch0089 ProofBatch0116 ProofBatch0119 ProofBatch0117 ProofBatch0118 ProofBatch0083 ProofBatch0084 ProofBatch0004 ProofBatch0011 ProofBatch0056 ProofBatch0099 ProofBatch0107 ProofBatch0075 ProofBatch0026 ProofBatch0042 ProofBatch0009 ProofBatch0006 ProofBatch0059 ProofBatch0043 ProofBatch0095 ProofBatch0047 ProofBatch0097 ProofBatch0076 ProofBatch0100 ProofBatch0077 ProofBatch0073 ProofBatch0032 ProofBatch0080 ProofBatch0028 ProofBatch0052 ProofBatch0049 ProofBatch0120 ProofBatch0051 ProofBatch0072 ProofBatch0101 ProofBatch0110 ProofBatch0106 ProofBatch0108 ProofBatch0066 ProofBatch0111 ProofBatch0038 ProofBatch0041 ProofBatch0078 ProofBatch0037 ProofBatch0093.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcMT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qav QQ QbSU Qaq QJ QN QCO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import Qac QU QIP ReachKey Q1c Qqq Qaj Qab Qap Qaf.
Import QbG1 Qbf QKr Qcf Qak QaMt QcM9 QuM QIF QbI Qadw Qadx QcI QbK QDc.
Example paid_warm_check op:(op=241 \/op=242) ->rrk_check wcall wcx(Yfa6 op)Yi5m(YhS op)(YNS op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;reflexivity. Qed.
Theorem Yi7N {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) -> (f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->YcR(YNS op)s(fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=YcOM \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(YcOM,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YdEN u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(YdEX en t body r B(proj1 Mu)Run)Dom End);[|exact Live].
intros addr Away;assert(Safe:YfJ body en addr).
{ destruct B as[->| ->].
- apply(YdEW en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 Mu)Ev(YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(Yh0 body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
Qed.
Lemma Yi7O {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in YsM(YNS op)s P ->forall site args,YJ site(strlit "calculate_delegation_cost")args ->YdFD(YNS op)s P(YhS op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in*.
assert(Pen:P en)by(exact(Ype x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs&_&L&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YdFR en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.
Theorem Yi7P {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in forall site f args,Yi5l f=true ->YJ site f args ->YdEL(YNS op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold Yi5l in Check;apply orb_true_iff in Check as[Effect|Pure].
+apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;eapply(Yi7N op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs&A&Look&_);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Ype x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
Theorem Yi7Q {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in(forall site args,YJ site(strlit "calculate_delegation_cost")args ->YdFD(YNS op)s P(YhS op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->P s ->Ya s(YhS op)(ev+n2w 240)%w ->forall mark allow,forallb(YaD mark allow)(functions guestAst)=true ->rrk_check mark allow(Yfa6 op)Yi5m(YhS op)(YNS op)=true ->forall site t,reached(YNS op)s site t ->mark site=true ->P t/\Ya t(YhS op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first); [exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yi7P op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,Yfa6 op q=true ->forall x y,reached(YNS op)s q x ->P x ->Ya x(YhS op)(ev+n2w 240)%w ->evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold Yfa6 in L;apply orb_true_iff in L as[L|L].
- pose proof(YdJ _(Yb3 5)q L x y None(YN _ _(proj1 M)_ _ Rq)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
- assert(Orig:q=YdFd(YhS op))by(destruct q;try discriminate;apply andb_true_iff in L as[_ Eq];now apply bool_decide_spec in Eq).
subst q.
exact(YdFe x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,Yi5m f=true ->YJ site' f args ->YdFD(YNS op)s P(YhS op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold Yi5m in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(YgAG mark allow(Yfa6 op)Yi5m(YhS op)(YNS op)s P(ev+n2w 240)%w Tr Leaves Calls Closed(YNS op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt&Kt).
exact(conj Pt Kt).
Qed.
End QcMT.
Module QcMU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Q0X QDc Qbg Qap QzY Qbs QQ QGG Q34 Q8t Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QY Qab Qaj QcLW Qak Qqq QCO QbG1 QbdS.
Import Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY.
Import QKi.
Import QcLZ QbSV QzY.
Import QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU QbST QbSS Qsl ReachKey Q1c.
Import QbdV QuM Qft QbdU QcMT.
Lemma Yi7R op(mid x:S)val ev: (op=241 \/op=242) ->mapped mid ->YdFX mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(Yi3q g x val ev M(YZb mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaS.
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>pose proof(YI _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Ygb3 _ _ _ _(proj1(proj2(YgbB op Op)))Mu R eq_refl)as(Bad&_).
destruct Op as[->| ->];discriminate Bad.
Qed.
Lemma Yi7S op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in YsM main start P ->reached main start(price_and_warm name(paid_tail op))s ->P s ->reached(price_and_warm name(paid_tail op))s delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*.
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 244(or_introl eq_refl))) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Ype x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>pose proof(YdFY en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi7R op mid x rv ev Op(YI _ _ _ _ Call Ms)(YZb z mid ev rv eq_refl Placed)_ Tail)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yi7T(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YsM(YeM op)e P ->forall site x args p ls rt,reached(YeM op)e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgS9 op Op)as(Cut&Only&Scan&_).
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YsM(YNS op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi7O op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi7Q op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(YhS op)site)eqn:Mk.
- apply YgAJ in Mk;subst site;destruct Here as(_& <-).
exists(ev+n2w 240)%w;exact(YdFF x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgSB op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgbH op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(Yi7S op _ e mid x(YhS op)ev rec ev bs pl rows n bo arr tx log builder msg fence first Op M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word).
exists key;exact(YdFF x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr).
pose proof Px as(_&_& (Ex&_) &_).
exact(YgAI _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr(Ype x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(YgAH s ev rec Sx)).
Qed.
Lemma Yi7U input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->forall site x args p ls rt,reached(YeM op)e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
exact(Yi7T a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba(proj1 Ix)Links W1 W2 J Cb).
Qed.
End QcMU.
Module QcMV.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qcf Qav QbST QKv QuM Qaq Qak.
Import ListNotations.
Open Scope N_scope.
Definition Yi7V(q:prog 64):=negb(sender_site q) &&match q with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_account") |_=>false end.
Definition Yi7W:=Eval vm_compute in grow_bad Yi7V[]20.
Definition Yi7X f:=negb(Ydz Yi7W f) ||bool_decide(f=strlit "ext_code_of") ||bool_decide(f=strlit "calculate_delegation_cost").
Definition Yi7Y:=excludes_site Yi7V Yi7X.
Definition Yi7Z(item:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst item=strlit "ext_code_of") ||YaD Yi7V Yi7X item.
Example getter_closed:forallb Yi7Z(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example getter_roots op:(op=241 \/op=242) ->Yi7Y(YeM op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma Yi7a fs f ps body sh:forallb Yi7Z fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->Yi7X f=true ->f=strlit "ext_code_of" \/Yi7Y body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold Yi7Z,YaD in Closed;cbn[fst snd]in Closed;rewrite A in Closed.
apply orb_true_iff in Closed as[Yes|No];[left;now apply bool_decide_spec in Yes|right;exact No].
Qed.
Lemma Yi7b f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->Yi7X f=true ->f=strlit "ext_code_of" \/Yi7Y body=true.
Proof. exact(Yi7a(functions guestAst)f ps body sh getter_closed). Qed.
Local Opaque guestAst Yi Yi7W.
Lemma Yi7c {F} (s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->Yi7X f=true ->f=strlit "ext_code_of" \/Yi7Y b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yi7b f ps body sh D A).
Qed.
Section Origin.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition Yi7d(q:prog 64)(u:state 64 F):=exists site x args ls rt,reached root start site x/\YJ site(strlit "ext_code_of")args/\ entry_call x(strlit "ext_code_of")args q ls rt/\u=set_locals ls(dec_clock x).
Lemma Yi7e p(s:state 64 F)q u:code s=Yi ->reached root start p s ->child_run p s q u ->Yi7Y p=true ->Yi7Y q=true \/Yi7d q u.
Proof.
intros C At Step;destruct Step;unfold Yi7Y;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- assert(A:Yi7X f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto).
destruct(Yi7c _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q as[A _].
destruct(Yi7c _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Lemma Yi7f(x:state 64 F)args q ls rt u b:code x=Yi ->entry_call x(strlit "ext_code_of")args q ls rt ->child_run q(set_locals ls(dec_clock x))b u ->Yi7Y b=true.
Proof.
intros C(vs&_&L&_)E.
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fc L)as Eq;rewrite Eq in E.
assert(Sh:exists t,Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]t/\Yi7Y t=true)by(eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(t&Sh&Safe).
rewrite Sh in E;inversion E;subst;try exact Safe.
match goal with En:entry_call _ _ _ _ _ _|-_=>destruct(Yi7c _ _ _ _ _ _(C:code(set_locals ls(dec_clock x))=Yi)En ltac:(vm_compute;reflexivity))as[Bad|Ok];[discriminate Bad|exact Ok]end.
Qed.
Theorem Yi7g q u:code start=Yi ->Yi7Y root=true ->reached root start q u ->Yi7V q=true ->Yi7d q u.
Proof.
intros C Safe R Mark.
assert(J:Yi7Y q=true \/Yi7d q u).
{ clear Mark;induction R;[now left|].
destruct IHR as[A|(site&x&args&ls&rt&At&Here&Enter& ->)].
- exact(Yi7e _ _ _ _(YN _ _ C _ _ R)R H A).
- left;exact(Yi7f _ _ _ _ _ _ _(YN _ _ C _ _ At)Enter H). }
destruct J as[J|J];[|exact J].
unfold Yi7Y in J;destruct q;cbn[excludes_site]in J;rewrite Mark in J;discriminate J.
Qed.
End Origin.
End QcMV.
Module QcMW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Qap QzY QDV QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QY Qab Qaj QcLW Qak Qqq QCO QbdS.
Import Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY.
Import QKi.
Import QcLZ QbSV QzY Qli.
Import QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import QuM QzG Qft QUq QcMV QOk QKv Qjr Q4V Qec.
Lemma Yi7h(x:S)args p ls rt:mapped x ->Yi44 x ->YJ(Yh guestFn_ext_code_of)(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&_&_&R&I&Addr&Target) (_& <-) (vs&Av&L&_).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr")]=Some vs)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
match goal with|-Yak ?en _ _ _ _ _ _ _ _ _ _ _ _/\ _=>exact(conj(YTt x en _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl) (conj(proj1(Ygo en bs tx key(Yek x en _ _ eq_refl I) (YC6 x en _ _ _ Target eq_refl eq_refl eq_refl)))eq_refl))end.
Qed.
Lemma Yi7i input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->YJ site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeM op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:Yi7V site=true).
{ unfold Yi7V;rewrite No;destruct site;cbn[YJ]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi7g _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
refine(Yi7h _ _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))_ Here0 Entry).
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi7I input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _(or_introl eq_refl)Here Enter).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcMW.
Module QcMX.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN QT Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaH Qbp QaP Qa3 FrameIterationWork BBCopy Qap.
Import ListNotations.
Import BBCall.
End QcMX.
Module QYH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QzY Qf8 Q8J Qbs QbN QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac QY Qab QcLW Qak Qqq QCO QbdS.
Import QrE Qai Qan Qba QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi QaI.
Import QcLZ QbSV QzY Qli.
Import QcLa QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import QuM QzG Qft QUq QbdU.
Import QcMA QKv QVs.
Definition Yi7j op:=match paid_tail op with DecCall _ _ _ _ t=>t|_=>panLang.Skip end.
Lemma Yi7k op:(op=241 \/op=242) ->paid_tail op=YddN(Yi7j op).
Proof. intros[->| ->];reflexivity. Qed.
Example alive_code_path:route_to Yi4B alive_call YYm(YeM 241)=Some(paid_tail 241) /\ YYm(strlit "ext_code_of")=true.
Proof. split;vm_compute;reflexivity. Qed.
Example sender_code_path op:(op=241 \/op=242) ->route_to Yi4B sender_site YgSL(YeM op)=Some(paid_tail op) /\ YgSL(strlit "ext_code_of")=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Lemma Yi7l input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeM op)e site x ->lower<=clock x ->forallb(YaD mark allow)(functions guestAst)=true ->route_to Yi4B mark allow(YeM op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->mark site=true ->mark(paid_tail op)=false ->exists z,reached(YeM op)e(Yi7j op)z/\reached(Yi7j op)z site x/\ Yd5 z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No.
destruct(Ygaw Yi4B mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi7k op Op)in Edge;unfold YddN in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;pose proof(YaR _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YJ(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7k op Op);split;reflexivity).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(Yas _ _ _ _ Rest)as Bound.
pose proof(Yas _ _ _ _(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi5w input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _ D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as(Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>change(clock x<=clock y)in Bound;pose proof(Yi3w input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YLW s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;apply(Yfg y);[reflexivity|exact Iy]end.
Qed.
Fixpoint alive_path(q:prog 64):bool:=if alive_call q then match q with|DecCall _ _ f _ t=>YYm f&&excludes_site alive_call YYm t|_=>false end else match q with|Dec _ _ _ t=>alive_path t|Seq p t=>alive_path p&&excludes_site alive_call YYm t|If _ p t=>alive_path p&&alive_path t|panLang.Skip=>true|_=>false end.
Example paid_alive_path:alive_path(Yi7j 241)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi7m {F} p:alive_path p=true ->forall(s x:state 64 F)site,code s=Yi ->reached p s site x ->alive_call site=true ->Yj x=Yj s.
Proof.
induction p;intros Scan st0 st1 site C At Mk;cbn[alive_path alive_call]in Scan;try discriminate Scan;try solve[match type of Scan with context[if ?b then _ else _]=>destruct b in Scan;discriminate Scan end];destruct(Ya3 _ _ _ _ At)as[(_& <-)|(q&u&Edge&Tail)];try reflexivity;pose proof(YfE _ _ _ _ C Edge)as Cu;inversion Edge;subst.
- exact(IHp Scan _ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;pose proof(YaR _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
- apply andb_true_iff in Scan;match type of Tail with reached(if ?b then _ else _)_ _ _=>destruct b end; [exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk)|exact(IHp2(proj2 Scan)_ _ _ Cu Tail Mk)].
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ alive_closed _ _ _ _ _ _ C E(proj1 Scan))as Safe;pose proof(YaR _ _ alive_closed _ _ _ _ Cu Safe Tail);congruence end.
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan;pose proof(YaR _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
Qed.
End QYH.
Module QcMY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QzY QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT QY Qaf Qab Qaj QcLW Qqq QCO QbdS.
Import Qad QrE Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi Qaa.
Import QcLZ QbSV QzY Qli.
Import QcLa Qql QbK QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import QuM QzG Qft Qbl QUq QOk.
Import QcLk QYH QVs.
Lemma Yi7n input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM 241)e P ->YJ site(strlit "is_account_alive")args ->YcR(before_mark Yb8(Yh f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yi4g input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7l input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YYm D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7m _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfg z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYU 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
End QcMY.
Module QcMZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap Qf8 QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qaf Qab QcLW QCO QbdS.
Import QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi.
Import QcLZ QbSV.
Import QcLa QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import Qbl QUq.
Import QcMA QKv.
Import QtB Qbf QKr QWL QYH QbeT QbuI QWA Qxa QaY.
Definition Yi7o op:=before_mark Ysz(Yi7j op).
Definition sender_tail op:=match route_to Ysz sender_site YgSL(Yi7j op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition Yi7p op:=Seq(discard "extend_memory"[Y6g])(sender_tail op).
Definition sender_leaf q:=Yns q||arithmetic_read_only(arithmetic_reader 12)q.
Definition Yi7q f:=arithmetic_reader 12 f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "is_account_alive").
Lemma Yi7r op:op=241 \/op=242 ->route_to Ysz sender_site YgSL(Yi7j op)=Some(Yi7p op) /\ checked_sequence_spine Ysz YhAy(Yi7j op)=true/\ checked_binding_spine sender_site YgSL(sender_tail op)=true/\ fallthrough_check sender_leaf Yi7q(Yi7o op)=true/\ fallthrough_check sender_leaf(fun _=>false)(before_mark sender_site(sender_tail op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Section Contexts.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>Yi5x x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yi7s main(s t:state 64 F)allow:YH ev ->mapped s ->P s ->fallthrough_check sender_leaf allow main=true -> (forall site f args,allow f=true ->YJ site f args ->YdEL main s P site f args) ->evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Calls Run.
refine(YdEM main s P(Yi5y ev bs pl rows n bo arr tx log builder msg fence first)sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;exact(Yi60 ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store J E).
- pose proof(YdJ _(Yb3 12)q Read x y None(YN _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);destruct J as(V&Ix).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(YiX x y _ _ _ _ _ _ _ _ _ _ _ _ Ix Data D B).
Qed.
End Contexts.
End QcMZ.
Module QcMa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qab QcLW QCO QbdS.
Import QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi.
Import QcLZ QbSV.
Import QcLa QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import QuM QUq.
Import QcMA.
Import QKr QWL QYH QbuI QWA.
Import QcMZ Qcu Qag.
Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")YnL(YeM op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End QcMa.
Module QcMb.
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
Import Parameters.
Import SourceSemantics.
Import Qbf Qg0 QuM QKv QbuI QcA QO8 QBV QT QrZ Qli Qco Qaa Qap Qcf Qbl QV1 QCM Qbo QtB Qql QAB QQ QjM Qf2 Qbc Qfx Qac QbeT Qaq QJ QbK Qaj Qbv Qmx QN Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbOP.
Import ListNotations.
Definition Yi7t op:=before_mark Ysz(YeM op).
Definition Yi7u f:=YgSN f&&negb(bool_decide(f=strlit "extend_memory")).
Lemma Yi7v op:op=241 \/op=242 ->Yjk Yns(effect_function Yi7u 5)(Yi7t op)=true/\ checked_sequence_spine Ysz YhAy(YeM op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem Yi7w {F} op(e y o:state 64 F)ev rec r: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(YeM op)e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(Yi7t op,e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Op M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
pose proof(proj1(Yi7v op Op))as Check.
refine(YCA _ e Q T _(Yqm _ _ Q T Yi7u _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
destruct(Yg4 Ysz _ _ _ _ _ _ _ _(reached_root(YeM op)e)At Here)as(q0&R0&Call0).
unfold Yi7u,YgSN in B;repeat rewrite andb_true_iff in B;destruct B as((B&Ng) &Ne).
apply Bool.negb_true_iff in Ne;assert(Nex:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold YEm,cc_bnd,YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+exact(Writers q0 f args ltac:(rewrite Wr;reflexivity)Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+rewrite Ga in Ng;discriminate Ng.
+exact(Writers q0 f args ltac:(apply orb_true_iff;right;exact Ia)Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(Yfxv _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfxg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma Yi7x {F} op(e x o:state 64 F)ev rec site: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(YeM op)e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->reached(YeM op)e site x ->Ysz site=true ->rjbL o ev rec x.
Proof.
intros Op M Fe Gap Wr Ie At Mk.
destruct(YfS _ _ _ _ _(sequence_spine_path Ysz YhAy expansion_closed _(proj2(Yi7v op Op))e x site(proj1 M)At Mk))as(y&Run&Same).
exact(rjbL_data o y x ev rec(eq_sym Same)(Yi7w op e y o ev rec None Op M Fe Gap Wr Ie Run Logic.I)).
Qed.
End QcMb.
Module QcMc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap Qf8 Qbs QbN QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qbj Qac Qab QcLW Qak QCO QbdS.
Import QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi.
Import QcLZ QbSV Qli.
Import QcLa Qql QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import QuM QzG Qft QUq.
Import QcMA QKv.
Import QKr QWL QYH QbuI QcA QWA Qxa QaY.
Import QcMZ QUd.
Import Qi9 Qhq QAb QcMa.
Example sender_skip_expansion:excludes_site sender_site YgSL(discard "extend_memory"[Y6g])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi7y op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:code start=Yi ->reached QG.entry_call start(Yh(Yax op))e -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->reached(YeM op)e(Yi7p op)m ->rjbL o ev rec m ->Yi5x m ev bs pl rows n bo arr tx log builder msg fence first ->reached(Yi7p op)m site x ->sender_site site=true ->Yd5 x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi7p in Tail,At.
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(YfE _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaR _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Ydh m u None(strlit "extend_memory")[Y6g]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(Yg4 Yb8 _ _ _ _ _ _(strlit "extend_memory")[Y6g]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YLW m q _ _ _ ls rt Hq Enter))as Hit.
destruct(Ys4 start en C Hit)as(amount&Arg&Small).
destruct(YqL en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&_&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Py:Yi5x y ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(YFQ ev bs pl rows n bo arr tx log builder msg fence first m y P);try solve[exact D|exact B|exact Low].
- intros k In;apply Keys;cbn in In|-*;tauto.
- apply Keys;cbn;tauto. }
pose proof(Yi5y ev bs pl rows n bo arr tx log builder msg fence first y u Frame Py)as Pu.
destruct(Yi7r op Op)as(_&_&Spine&_&Check).
destruct(YfS _ _ _ _ _(QWA.binding_spine_path sender_site YgSL sender_closed _ Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YI _ _ _ _ E Mm)as Mu.
destruct(Yi7s ev bs pl rows n bo arr tx log builder msg fence first _ u t _ Fe Mu Pu Check ltac:(intros ? ? ? Bad;discriminate Bad)Run)as(_&It).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YiX t x _ _ _ _ _ _ _ _ _ _ _ _ It(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QUd.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMc.
Module QXF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qab QcLW QCO QbdS.
Import QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi.
Import QcLZ QbSV.
Import QcLa QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import QuM QUq.
Import QcMA QVs.
Import QKr QWL QYH QbuI QWA.
Import QcMZ.
Import QcMa QOk QcMc QcMY QcMU.
Example cc_no_alive:excludes_site alive_call YYm(YeM 242)=true.
Proof. vm_compute;reflexivity. Qed.
End QXF.
Module QcMd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Qap Qf8 QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbdT Qac Qab QcLW QCO QbdS.
Import Qad QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY.
Import QKi.
Import QcLZ QbSV.
Import QcLa QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import QuM QUq.
Import QcMA QKv.
Import QKr QWL QYH QbuI QWA.
Import QcMZ.
Import QcMa QOk QcMc QcMY QcMU QXF QbcS QbcR Q3c QZ QbOl QaG QyM QRI QbA9 Qjr Q4V.
Definition Yi7z(op:N)(h x:S)ev(bs:word 64)tx:=exists pm addr,Yl h ev 112=panSem.Word pm/\ (if op=?241 then Yl x pm 32=panSem.Word addr else Yfyv ev(pm+n2w 32)%w/\Yl h pm 32=panSem.Word addr) /\ (w2n addr+20<=w2n bs \/ (w2n Yy<=w2n addr/\w2n addr+20<=dimword 64) \/Ydaz true x tx addr).
Lemma sender_runtime op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeM op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd5 x bs pl rows n bo arr tx log builder msg fence first ->Yi7z op h x ev bs tx ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Cell&Key).
pose proof(binding_spine_path sender_site YgSL sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgYL h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeM op)=Some args).
{ rewrite(YgYQ _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YVL]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YVL in Av;cbn[eval]in Av;rewrite(Ybj _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
change(Yl x pm 32=panSem.Word addr)in Cell;unfold Yl in Cell;rewrite Cell in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
change(Yfyv ev(pm+n2w 32)%w/\Yl h pm 32=panSem.Word addr)in Cell;destruct Cell as(Safe&Old).
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
assert(Phase:account_key_phase true x tx addr).
{ destruct Key as[Low|[High|Heap]].
- exact(proj1(Ygo x bs tx addr(proj2(proj2 Ix))(Yddw x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Heap. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YTt x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(account_key_phase_frame true x en tx addr eq_refl Phase)|].
unfold en.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QcMd.
Module QcMe.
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
Import QaD QaB Qlu QbX9 QZ QT Q9Y Qqq QU QCk Q0X Q6n Qco Qaa Qap QQ Qhl QGG QYW Qw7 Q34 Qbr QadL Qab Qaj QBp Qbv Qae9 Qbj Qbh Q1u QaR QN Qau Qat QaT Qc9 Qjf Qy6 Qae Qak Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y2r(s t:S)ev bs tx msg fence first:=YmS s t ev msg/\Yfz s t bs tx msg fence first.
Lemma YJ5(s t u:S)ev bs tx msg fence first:Y2r s t ev bs tx msg fence first ->Y2r t u ev bs tx msg fence first ->Y2r s u ev bs tx msg fence first.
Proof.
intros(C&R)(D&T);exact(conj(YrG s t u ev msg C D)(Yrd s t u bs tx msg fence first R T)).
Qed.
Lemma pass_frame(s t:S)ev bs tx msg fence first:Yj t=Yj s ->Y2r s t ev bs tx msg fence first.
Proof.
intros E;split.
- split;[unfold Yl|intros a H];now rewrite(f_equal(@memory _ _)E:memory t=memory s).
- intros owns R;exists owns;split;[exact(YhE s t _ _ _ _ _ _ E R)|auto].
Qed.
Theorem Yi80(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=load_table(memory s)ev 168 in Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YyJ s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y2r s t ev bs tx msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yo a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word(Yo a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybx).
rewrite<-Addr in Tab,Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold load_table in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdF0 s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdBf s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(YdF2 s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp key value ret Tables(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(stop&tgt&Hp&Span&_&_&_&New&Regions).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YD;lia].
apply(proj1(YfV(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcE s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
split.
- split;[exact(Msg 32 ltac:(lia))|intros addr Big;apply High;change(w2n Yy)with scratchStart;pose proof(proj1 EvFr);lia].
- intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yf4I s t bs pl rows n bo arr tx log builder msg fence first O warm_fields(Build_record_table 152 20 24 4)a hp key value ret RO BsR TxR MsgR(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(_&_&_&_&_&_&_&Post&_).
exists O;split;[exact Post|intros q len I;now left].
Qed.
Theorem Yi81(s t:S)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->Ygs s child rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->YyJ s(load_table(memory s)child 168)addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Y2r s t child bs tx msg fence first.
Proof.
intros Fr Root M Live Addr Rel Run.
set(tab:=load_table(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycr s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybx s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygs en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ype s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yl en msg 152=Word tab)by(change(Yl s msg 152=Word tab);change(load_table(memory s)child 168=load_table(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybx).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
refine(YJ5 s en t child bs tx msg fence first(pass_frame s en child bs tx msg fence first eq_refl)_).
refine(YJ5 en fin t child bs tx msg fence first _(pass_frame _ _ _ _ _ _ _ _ FrT)).
exact(Yi80 en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M(Ype s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Rel eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yi82(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s(strlit "code_address")key ->YyJ s(load_table(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Y2r s t ev bs tx msg fence first.
Proof.
intros M Fr Root P Live Word Key E;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
refine(YJ5 s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YJ5 en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
exact(Yi81 en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Addr Key Run).
Qed.
Theorem Yi83(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->YdFX s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YW0,s)=(None,t) ->Y2r s t ev bs tx msg fence first.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;apply pass_frame;reflexivity.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFZ s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
apply(YJ5 s mid t ev bs tx msg fence first).
{ destruct(Ydh s mid None _ _ C)as(pc&ls&rt&rv&z&Enter&Body&Frame&_).
destruct Live as(_&_& (Ev&_) &_&a&b&RM&_).
exact(YCl s mid ev bs pl rows n bo arr tx log builder msg fence first RM(Y0p s z mid ev(Yi66 ev Fr s z _ _ pc ls rt rv(or_introl eq_refl)M Ev Enter Body) (YNf z mid ev(f_equal(@Yx _)Frame)(f_equal memaddrs Frame)(f_equal be Frame)))). }
refine(Yi82 mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm _ At E).
unfold Ya;now rewrite L.
Qed.
End QcMe.
Module QcMf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QuM QbdU QbdS QcA QWA QIP QZ QT Qqq QU Qaa Qap Qcf QzY QbI QUd QQ QaMt Q1c QGG QbG0 Qac QcMe Qw7 QbG1 Qaf QJ Qab Qaj Qbj QN Qadx QCO Qak QcI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi84(s t:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->Ylj s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s name(ev+n2w 240)%w ->evaluate(YdFd name,s)=(None,t) ->Y2r s t ev bs tx msg fence first.
Proof.
intros M Fr Root(Live&Ix&Handles)Word E.
pose proof(YdFe s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:Ygs en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
refine(YJ5 s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YJ5 en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
refine(Yi81 en z ev rec root bs pl rows n bo arr tx log builder msg fence first _ rv Fr Root M Pen Addr _ Run).
destruct Live as((hp&fp&top& (Hp&_) &_) &_).
exists hp;split;[exact Hp|right].
destruct Fr as(Floor&Roof&_).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi85(u t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:mapped u ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) -> (f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->Ylj u ev rec root bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Y2r u t ev bs tx msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live&Ix&Handles)Enter Run;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=YcOM \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(YcOM,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:YfJ body en addr).
{ destruct B as[->| ->].
- apply(YdEW en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 Mu)Ev(YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(Yh0 body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YdEX en t body r B(proj1 Mu)Run)as G.
apply(YCl u t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)).
refine(conj Dom(conj End(conj _ _))).
- intros k In;now rewrite G.
- intros addr Range;apply W;intros i In;apply(Yi64 ev Fr addr i Range);cbn in In;intuition lia.
Qed.
Lemma Yi86(x y:S)ev bs tx msg fence first:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Y2r x y ev bs tx msg fence first.
Proof.
intros E D B;split.
- split;[unfold Yl|intros a H];now rewrite(f_equal fst E:memory y=memory x).
- intros owns R;exists owns;split;[|auto].
apply(Yi63 x y bs tx msg fence first owns R D B).
+intros;now rewrite(f_equal snd E:globals y=globals x).
+intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Theorem Yi87 op(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Ylj x ev rec root bs pl rows n bo arr tx log builder msg fence first in J s ->Ya s(YhS op)(ev+n2w 240)%w ->evaluate(YgbC op,s)=(None,t) ->Y2r s t ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo J Js Word Run.
set(P:=fun x=>J x/\Y2r s x ev bs tx msg fence first).
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x y E(Jx&H);split;[exact(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Jx)|exact(YJ5 s x y ev bs tx msg fence first H(pass_frame x y ev bs tx msg fence first E))]. }
cut(P t);[intros H;exact(proj2 H)|].
destruct(YgbD op Op)as(_&Checked&Keeps).
refine(YdFE(YgbC op)s P(YhS op)(ev+n2w 240)%w Same(Yfa6 op)Yfa7 _ _ _ Checked Keeps s t(reached_root _ _) (conj Js(pass_frame s s ev bs tx msg fence first eq_refl))Word Run).
- intros q Q x y At(Px&W)Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(YdJ _(Yb3 5)q Read x y None(YN _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YJ5 s x y ev bs tx msg fence first W(Yi86 x y ev bs tx msg fence first Data D B))].
+assert(Orig:q=YdFd(YhS op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;split;[exact(Yfa4 x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E)|exact(YJ5 s x y ev bs tx msg fence first W(Yi84 x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E))].
- intros site f args Q Here x body ls rt rv y At(Px&W)Key Enter E.
unfold Yfa7 in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(YnQ x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YJ5 s x y ev bs tx msg fence first W(Yi86 x y ev bs tx msg fence first Data D B))].
+apply bool_decide_spec in Charge;split;[|exact(YJ5 s x y ev bs tx msg fence first W(Yi85 x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_introl Charge)Px Enter E))];eapply Yddn;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;split;[|exact(YJ5 s x y ev bs tx msg fence first W(Yi85 x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_intror Cost)Px Enter E))];eapply Yddn;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem Yi88 op(s x:S)goal ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ylj s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(YhS op)(ev+n2w 240)%w ->reached(YNS op)s goal x ->price_site goal=true ->Y2r s x ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(YgbD op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfS _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(Yi87 op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YJ5 s t x ev bs tx msg fence first Jt);apply(Yi86 t x ev bs tx msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QUd.reached_byte_order _ _ _ _ At)].
Qed.
End QcMf.
Module QcMg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdV QuM QbdU QbdR QbdT QzG QT Qqq QU Qli Q0X QDc Qbg QIF Qav Qan Qaa Qap QzY Qft QaI Qf8 Qbs QKi QcLY Qsl QDV QQ Qba Qac QYH QcMA Qai Q34 Q8t QbG1 Q8Y Qaq QJ Qab Qaj QN QG QCO Qak Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Definition scratch_below(s:S)(rec:word 64):=exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n sp<=w2n rec.
Lemma Yi89(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first:Ygs s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->scratch_below s rec.
Proof.
intros(_& (fp&sp&_&G&_&H) &_);exists sp;auto.
Qed.
Lemma Yi8A op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ygs mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd5 mid bs pl rows n bo arr tx log builder msg fence first ->YdFX mid ev val ->YddA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi5s bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaR _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygb3 _ _ _ _(proj1(proj2(YgbB op Op)))Mu R Mark)as(-> & ->).
destruct(YddM g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Ype mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YiX mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (YddB mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YZb mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgbB op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
split.
{ apply(Yi89 u ev rec bs pl rows n bo arr tx log builder msg fence first).
exact(YdFb g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Ype mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YZb mid g _ _ eq_refl Placed)Dl(Project 1)Gate). }
refine(Yi5t u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi8B input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YhS op)(ev+n2w 240)%w ->YsM(YeM op)z P ->reached(YeM op)z(YgbA op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YhS op)]YjG ls rt ->reached QG.entry_call start YjG(set_locals ls(dec_clock s))) ->reached(YgbA op)s site x ->lower<=clock x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->scratch_below x rec/\Yi5s bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya3 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgbA,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(YiX s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
split;[exact(Yi89 s ev rec bs pl rows n bo arr tx log builder msg fence first Live)|].
exact(Yi5t en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Ype x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yas _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFY en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFR en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi48 input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi8A op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (YiX y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YZb y mid ev rv eq_refl Placed)(YddB y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi8C input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeM op)e site x ->lower<=clock x ->YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi5s bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgbH op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi8B input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(Yg4 Yb8 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YhS op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YLW s a _ _ _ l ty Call Enter)).
Qed.
End QcMg.
Module QcMh.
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
Import Qjr QeO QaD Qio Qbf QaB QiD QbYl Qlu Q7y QI5 Qbb7 QEu QbYs QbX9 Qas QT Q9Y QU Qbg QbIN QbIP Qeu Qan Qbk Qah QQJ Qf8 QrE Qul QDV QQ QbF QcZ Qba Qax QtJ Qnz QYW Qac Qai QbX QJ Qab Qaj Qac6 Qic Q7M QY Qajk QaJ QaR QN QG Qaz QaT Qak Qa0 QzD Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import extra.
Theorem Yi8D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Yfz s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YR3 s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:Ygz en tx buf)by(apply(Yx2 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(Yff7 entry z bs tx msg fence first O(YhE en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Ygz entry tx buf)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdaG entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygz u tx buf)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf4J u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhE z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YR3 mid t _ _ _ _ _ _ Imid All D B).
Qed.
Theorem Yi8E input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfv en bs key ->Ya en(strlit "addr")key ->Yfz en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YrV en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi8F input ctxt s0 k ex ef v lower(ev sp:word 64)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->scratchStart<=w2n ev ->YmS ex ef ev msg/\Yfz ex ef bs tx msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run Sp Bound Floor.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfg ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yfg z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yfg u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Hit.
destruct(Ygo en bs tx target Idx(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl))as(Kp&Kb).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
pose proof(eq_trans Ft1(eq_trans Ft2(Ykz _ _ _ _ Tail2)):Yj ef=Yj z2)as Final.
split.
- split.
+destruct(YgQg input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Sponge target Kp Kb eq_refl Rm)as(_&Cell&_).
destruct(YgVM en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Cell2&_).
exact(eq_trans(proj1(YgX z2 ef tx msg Final)) (eq_trans Cell2 Cell)).
+intros a H;rewrite(f_equal(@memory _ _)Final:memory ef=memory z2).
rewrite(YdcM en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 a ltac:(change(w2n Yy)with scratchStart;lia)).
exact(Y7G input ctxt s0 k en z v1 a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Rm target Kp eq_refl Sp ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- apply(YvD ex z2 ef bs tx msg fence first Final).
apply(Yrd ex en2 z2 bs tx msg fence first).
+apply(YvD ex z en2 bs tx msg fence first eq_refl).
apply(Yrd ex en z bs tx msg fence first).
*apply(YvD ex ex en bs tx msg fence first eq_refl);intros owns R;exists owns;auto.
*exact(Yi8E input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Rm Sponge target Kp Kb eq_refl).
+exact(Yi8D en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2).
Qed.
End QcMh.
Module QcMi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa Qbf QuM QKv QcA QWA QzG QT Qli Qav Qi9 QKr Qap QaO Qft Qxa QAb Qbs QUd QbN Qql Qsl QQ Qhq Qac Qw7 QcMc QcMZ QWL Qaf QJ Qab Qaj Qbj QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Section Tail.
Context(o:S)(ev:word 64).
Local Abbreviation P:=(fun x:S=>FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Yi62 o x ev).
Lemma Yi8G(s t:S):Yj t=Yj s ->P s ->P t.
Proof.
intros E(V&W);split;[rewrite(f_equal(@globals _ _)E:globals t=globals s);exact V|].
exact(Y0p o s t ev W(YNf s t ev(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
Qed.
Lemma Yi8H main(s t:S):YH ev ->mapped s ->P s ->fallthrough_check sender_leaf(fun _=>false)main=true ->evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Run.
refine(YdEM main s P Yi8G sender_leaf(fun _=>false)_ ltac:(intros ? ? ? Bad;discriminate Bad)main Check s t(reached_root _ _)I Run).
intros q Pass x y R(V&J)E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;split;[rewrite(proj2(Ybr _ _ _ _ E));exact V|].
exact(Y0p o x y ev J(Yi65 ev Fe x y _ _ Store V E)).
- pose proof(YdJ _(Yb3 12)q Read x y None(YN _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Y0p o x y ev J(YNf x y ev Data D B)).
Qed.
End Tail.
Theorem Yi8I op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:code start=Yi ->reached QG.entry_call start(Yh(Yax op))e -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->reached(YeM op)e(Yi7p op)m ->rjbL o ev rec m ->Yi5x m ev bs pl rows n bo arr tx log builder msg fence first ->reached(Yi7p op)m site x ->sender_site site=true ->Yi62 m x ev.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi7p in Tail,At.
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(YfE _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaR _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Ydh m u None(strlit "extend_memory")[Y6g]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(Yg4 Yb8 _ _ _ _ _ _(strlit "extend_memory")[Y6g]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YLW m q _ _ _ ls rt Hq Enter))as Hit.
destruct(Ys4 start en C Hit)as(amount&Arg&Small).
destruct(YqL en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Y:Yi62 m y ev).
{ refine(conj D(conj B(conj _ _))).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdE0;lia|apply YdE0;lia]. }
assert(V:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact(proj1 P)).
pose proof(Yi8G m ev y u Frame(conj V Y))as Pu.
destruct(Yi7r op Op)as(_&_&Spine&_&Check).
destruct(YfS _ _ _ _ _(QWA.binding_spine_path sender_site YgSL sender_closed _ Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YI _ _ _ _ E Mm)as Mu.
destruct(Yi8H m ev _ u t Fe Mu Pu Check Run)as(_&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Y0p m t x ev W);apply(YNf t x ev(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QUd.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMi.
Module QcMj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qjr QaD Qbf Qlu QbYm QbX9 Qas QT Q9Y QU QbIO Qan QbFZ Qah Qf8 QS3 QQ QbF Qba QtJ Qnz QbA4 Q2b Qac Qw7 Qai QJ QY QSv QaJ QaR QQ6 QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yi8J input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yf4c en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
Lemma Yi8K input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfv en bs key ->Ya en(strlit "addr")key ->Yfz en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YrV en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(Yf4Z(Yh guestFn_get_account_optional)en en z key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M At) (reached_root _ _)RM RO BsR TxR MsgR Kp Kb Ka(Yi8J input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O D At U P Run Low Sponge P88)Run)as(_&ROz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi8L input ctxt initial k en t ret lower(ev sp:word 64)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yaj bs tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->Ya en(strlit "addr")key ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n ev ->w2n sp<=w2n ev ->Yd5 t bs pl rows n bo arr tx log builder msg fence first/\ YmS en t ev msg/\Yfz en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM Sp Floor Bound.
destruct(Ygo en bs tx key(proj2(proj2 RM))(or_introl(conj Hi Fit)))as(Kp&Kb).
pose proof(YgQh input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Addr(proj1 RM))as(_&Cell&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R&Cache&I).
pose proof(YffE input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(YiX y);assumption|].
pose proof(QY.reached_trans _ _ _ _ _ _ Visit At)as Hit.
destruct(Ygo x bs tx key I(or_introl(conj Hi Fit)))as(Kx&Bx).
split.
- split;[exact Cell|].
intros a A;change(memory last a=memory en a).
rewrite(f_equal fst Data:memory last=memory u).
exact(YfYo input ctxt initial k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit R Kx eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)).
- apply(Yrd en y _ bs tx msg fence first).
+apply(Yrd en x y bs tx msg fence first).
*exact(proj2(YCl en x ev bs pl rows n bo arr tx log builder msg fence first(proj1 RM) (YNf en x ev eq_refl eq_refl eq_refl))).
*exact(Yi8K input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first D Hit U P B ltac:(lia)R Sponge key Kx Bx eq_refl).
+intros owns R0;exists owns;split;[|auto].
lazymatch goal with|-Y7 ?fin _ _ _ _ _ _=>apply(Yi63 y fin bs tx msg fence first owns R0 Dom Byte)end.
*intros k0 _;change(FLOOKUP(globals last)k0=FLOOKUP(globals y)k0);rewrite(f_equal snd Data:globals last=globals u);reflexivity.
*intros a _;exact(f_equal(fun d=>fst d a)Data).
Qed.
End QcMj.
Module QcMk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcLj Qbf Qlu QVs QuM QbX9 QbuI QcA Qas QzG QT Qag Qqq Qli Qav QKr Qcu Qan QaF Qaa Qap Qft Qf8 QUd QrE Qsl QQ Qba Qac QcMj QcMg QYH QbeT Qw7 QcMa QcMZ QWL QXF Qai Qaf Qaq QJ Qab Qaj QY QN QG Qak Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")YnL(YeM op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Definition Yi8M(x:S):=Yi5x x ev bs pl rows n bo arr tx log builder msg fence first/\ YmS o x ev msg/\Yfz o x bs tx msg fence first.
Lemma Yi8N(x y:S):Yi8M x ->Yi5x y ev bs pl rows n bo arr tx log builder msg fence first ->YmS x y ev msg ->Yfz x y bs tx msg fence first ->Yi8M y.
Proof.
intros(_&C&R)I C' R';exact(conj I(conj(YrG o x y ev msg C C')(Yrd o x y bs tx msg fence first R R'))).
Qed.
Lemma Yi8O(x y:S):Yi8M x ->Yi5x y ev bs pl rows n bo arr tx log builder msg fence first ->Yi62 x y ev ->Yi8M y.
Proof.
intros J Y W;destruct(YCl x y ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(proj1 J)))W)as(C&R).
exact(Yi8N x y J Y C R).
Qed.
Lemma Yi8P(x y:S):Yi8M x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Yi8M y.
Proof.
intros J E D B;apply(Yi8O x y J);[|exact(YNf x y ev E D B)].
destruct(proj1 J)as(V&I);split;[rewrite(f_equal snd E:globals y=globals x);exact V|].
exact(YiX x y _ _ _ _ _ _ _ _ _ _ _ _ I E D B).
Qed.
Lemma Yi8Q(x y:S):Yj y=Yj x ->Yi8M x ->Yi8M y.
Proof.
intros E J;exact(Yi8P x y J(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)).
Qed.
Lemma Yi8R main(s t:S)allow:YH ev ->mapped s ->Yi8M s ->fallthrough_check sender_leaf allow main=true -> (forall site f args,allow f=true ->YJ site f args ->YdEL main s Yi8M site f args) ->evaluate(main,s)=(None,t) ->Yi8M t.
Proof.
intros Fe M I Check Calls Run.
refine(YdEM main s Yi8M Yi8Q sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;apply(Yi8O x y J).
+exact(Yi60 ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store(proj1 J)E).
+exact(Yi65 ev Fe x y _ _ Store(proj1(proj1 J))E).
- pose proof(YdJ _(Yb3 12)q Read x y None(YN _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yi8P x y J Data D B).
Qed.
Lemma Yi8S x y f args p ls rt rv: (f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->YH ev ->mapped x ->Yi8M x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Yi8M y.
Proof.
intros K Fe M I Enter Run;apply(Yi8O x y I).
- exact(Yi61 ev bs pl rows n bo arr tx log builder msg fence first Fe x y f args p ls rt rv K M(proj1 I)Enter Run).
- exact(Yi66 ev Fe x y f args p ls rt rv K M(proj1(proj1 I))Enter Run).
Qed.
End Transit.
Theorem Yi8T input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ygs e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->reached(YeM op)e(Yi7j op)z ->Yd5 z bs pl rows n bo arr tx log builder msg fence first ->scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yi7j op)z(Yi7p op)m ->Yi8M z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp&Sp&Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))). }
destruct(Yi7r op Op)as(_&Spine&_&Check&_).
destruct(YfS _ _ _ _ _(QbuI.sequence_spine_path Ysz YhAy expansion_closed _ Spine z m _(proj1 Mz)Rm eq_refl))as(t&Run&Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Initial:Yi8M z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]]. }
assert(T:Yi8M z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(Yi8R z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V&I).
destruct(Yg4 Ysz _ _ _ _ _ _ _ _ At R Here)as(site&Rx&Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Yi7q in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(Yb3 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy&_&By&_).
exact(Yi8P z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yi8S z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yi8S z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YYU op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(Ysk a u e x y Yb8 _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty&Hit).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(F:Yj x=Yj z).
{ destruct Op as[->| ->].
- destruct(Yg4 Ysz _ _ _ _ _ _ _ _(reached_root(Yi7j 241)z)R Here)as(w&Q&H).
apply(Yi7m _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YJ]in H;try contradiction;destruct H as[->_];reflexivity.
- pose proof(YaR _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[->_];discriminate No. }
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp. }
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Yi8L input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr(Yfg x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy&C&Reg).
refine(Yi8N z ev bs pl rows n bo arr tx log builder msg fence first en y(Yi8Q z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Yi4b en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy]. }
apply(Yi8P z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QUd.reached_byte_order _ _ _ _ Rm).
Qed.
End QcMk.
Module QcMl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu Q7y QVs QuM QbdU QbX9 QbdR QKv QzG Qb2 QT Qqq Qli QIF Qav Qb1 QLr Qan QaF Qap QzY Qft QbD QaI Qf8 Q8J Qbs QQX QrE Qpf QKi Qql Qsl QQ QbF Qba QYW Qac QcMY QcMg QYH QcMb QbeT QcMh QOk QcMU Qw7 QcMi QcMc QcMZ QXF QcMk Qai Qaf Qaq QJ Qab Qaj QY QN QG QdU Qak QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi8U input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeM op)e site x ->lower<=clock x ->forallb(YaD mark allow)(functions guestAst)=true ->route_to Yi4B mark allow(YeM op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->mark site=true ->mark(paid_tail op)=false ->w2n rec<=w2n ev ->exists z,reached(YeM op)e(Yi7j op)z/\reached(Yi7j op)z site x/\ scratch_below z rec/\Yd5 z bs pl rows n bo arr tx log builder msg fence first/\ exists prior,reached(YeM op)e(paid_tail op)prior/\lower<=clock prior/\ Yd5 prior bs pl rows n bo arr tx log builder msg fence first/\ YmS prior z ev msg/\Yfz prior z bs tx msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No Gap.
destruct(Ygaw Yi4B mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi7k op Op)in Edge;unfold YddN in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;pose proof(YaR _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YJ(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7k op Op);split;reflexivity).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(Yas _ _ _ _ Rest)as Bound.
pose proof(Yas _ _ _ _(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi8C input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _ D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as((sp&Sp&BoundSp) &Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>change(clock x<=clock y)in Bound;pose proof(Yi3w input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YLW s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;split;[exists sp;split;[exact(Ydcb(set_locals ls(dec_clock s))y sp rv Ms Sp B)|exact BoundSp]|];split;[apply(Yfg y);[reflexivity|exact Iy]|];exists s;split;[exact Price|split;[lia|split;[exact(Yfg(set_locals ls(dec_clock s))s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)|]]];pose proof Fr as(FloorEv&_);destruct(Yi8F input ctxt s0 k _ y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YLW s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B Sp ltac:(lia)FloorEv)as(Cells&Reg);split;[exact Cells|];lazymatch goal with|-Yfz _ ?fin _ _ _ _ _=>apply(YvD s y fin bs tx msg fence first eq_refl)end;intros owns Rt;exact(Reg owns(YhE s(set_locals ls(dec_clock s))_ _ _ _ _ _ eq_refl Rt))end.
Qed.
Lemma Yi8V input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->Yad a ev ->reached(YeM op)e site x ->sender_site site=true ->YJ site(strlit "get_account")args ->Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeM op)e(paid_tail op)z/\lower<=clock z/\ Yd5 z bs pl rows n bo arr tx log builder msg fence first/\ YmS z x ev msg/\Yfz z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi8U input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site YgSL D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk ltac:(rewrite(Yi7k op Op);reflexivity)ltac:(lia))as(z&Rz&Tail&Scratch&Iz&prior&Rp&Tp&Ip&Cp&Reg).
destruct(Ygaw Ysz sender_site YgSL sender_closed _ _(proj1(Yi7r op Op))z x site(YN _ _(proj1 M)_ _ Rz)Tail Mk)as(m&Rm&Rest).
pose proof(Yi8T input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im&C1&R1).
pose proof(reached_trans _ _ _ _ _ _ Rz Rm)as Am.
assert(Bank:rjbL e ev rec m).
{
refine(Yi7x op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yx _)En:Yx e=Yx a)as E.
split;[exact(conj(YeG a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yem a e ev E Pb)|exact(proj1(proj1 J))]. }
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgAE input ctxt s0 k lower a u e e ev rec Yb8 _ q av D U Saved Site Rd DRun Low Fe Gap Call(fun y b ls rt R Enter=>Yi7U input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)). }
apply orb_true_iff in W as[W|Al].
- exact(Yi7J input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+exact(Yi7n input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+intros y b ls rt r t R;pose proof(YaR _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YJ]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
split.
- exact(Yi7y op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yi8I op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YCl m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2&R2).
exact(conj(YrG prior z x ev msg Cp(YrG z m x ev msg C1 C2)) (Yrd prior z x bs tx msg fence first Reg(Yrd z m x bs tx msg fence first R1 R2))).
Qed.
End QcMl.
Module QcMm.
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
Import QaeF Qbf QaB QZ Qqq QU QDc Qbg Qaa Qap QaeD QQ Qax Qx7 Qac QcMe Qw7 QJ Qab Qaj Qae Qer Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Theorem Yi8W(s t:St)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp stop u last,Yn s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yn u stop/\ Y2r s u ev bs tx msg fence first/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\ evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp&fp&top& (Ptr&_) &Ord) &_).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaG(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Fresh:P u).
{ apply(YdFI s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,Yac;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }
exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|]]]].
split.
- assert(Old:forall q,w2n q+8<=w2n hp ->memory u q=memory s q).
{ intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem). }
split.
+split.
*destruct Live as(_&_&_&_&a&b& (h&_&_&_&H&_&_&_&_&_&Msg&Fit&_) &_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
unfold Yl;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|right].
change(w2n stop<=scratchStart)in Limit;pose proof(proj1 Ev);lia.
+intros owns R;exists owns;split;[|auto].
apply(YuI s u bs tx msg fence first owns hp stop R).
constructor;[exact Ptr|exact S|unfold stop,Yac;apply aligned_align|lia|apply Keys;discriminate|apply Keys;discriminate|exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]].
Qed.
Theorem Yi8X(s t:St)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(YjG,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\Y2r s z ev bs tx msg fence first) ->Y2r s t ev bs tx msg fence first.
Proof.
intros M Ev Root P Live Run Code.
set(Q:=fun x=>P x/\Y2r s x ev bs tx msg fence first).
assert(Same:forall x y:St,Yj y=Yj x ->Q x ->Q y).
{ intros x y E(Px&W);split;[|exact(YJ5 s x y ev bs tx msg fence first W(pass_frame x y ev bs tx msg fence first E))];apply(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]. }
assert(Read:forall p x y r,mapped x ->Q x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->Q y).
{ intros p x y r Mx(Px&W)Check E. pose proof(YdJ _(Yb3 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px)|].
destruct Px as(_&_&_&_&a&b&R&_).
exact(YJ5 s x y ev bs tx msg fence first W(YCl x y ev bs pl rows n bo arr tx log builder msg fence first R(YNf x y ev G D B))). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdFM,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoZ _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:Q z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
cut(Q t);[intros H;exact(proj2 H)|].
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdFN,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
destruct(Same z mid eq_refl Pz)as(Pmid&Wmid).
assert(Py:Q y).
{ split;[exact(Ype mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B Pmid)|].
destruct Pmid as(_&_&_&_&a&b0&R&_).
exact(YJ5 s mid y ev bs tx msg fence first Wmid(YCl mid y ev bs pl rows n bo arr tx log builder msg fence first R(YNf mid y ev Ec D B))). }
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:Q gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YQv YdFO,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQv,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YQv gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YQv gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YI _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(Yi8W after fin(strlit "da")YdFQ YdFP ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root(proj1 Pa)Decision)as(hp&stop&u&out&_&_&_&_&Wu&Pu&R&RunQ&Eq).
apply(Same out fin Eq);exact(Read YdFP u out _(path_mapped _ _ _ _ Ma R) (conj Pu(YJ5 s after u ev bs tx msg fence first(proj2 Pa)Wu)) (proj2(proj2 delegation_readers))RunQ).
Qed.
End QcMm.
Module QcMn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QbdV QuM QbdU QbX9 QbdR QbdT QKv QzG Qb2 QT Qqq QU Qli Q0X QDc Qbg QIF Qav Qb1 Qan QaF Qaa Qap QzY Qft QbD QaI Qf8 Qbs Qpf QKi QcLY Qsl QDV QQ QbF Qba Qac QcMl QcMg QYH QcMA QcMh QcMe QcMm Qai Q34 Q8t QbG1 Qaq QJ Qab Qaj QY QN QG QCO Qak QIk Qg7 Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi8Y op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->Ygs mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd5 mid bs pl rows n bo arr tx log builder msg fence first ->YdFX mid ev val ->YddA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YJ site(strlit "ext_code_of")args ->Y2r mid x ev bs tx msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaR _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygb3 _ _ _ _(proj1(proj2(YgbB op Op)))Mu R Mark)as(-> & ->).
apply(YJ5 mid g u ev bs tx msg fence first(pass_frame mid g ev bs tx msg fence first eq_refl)).
exact(Yi83 g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Ype mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YZb mid g _ _ eq_refl Placed)Dl(Project 1)Gate).
Qed.
Lemma Yi8Z input ctxt s0 k lower(en y:S)ev rec bs pl rows n bo arr tx log builder msg fence first orig rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YjG en ->lower<=clock y ->mapped en ->YH ev ->w2n rec<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P en ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")orig ->Yet en bs tx orig ->evaluate(YjG,en)=(Some(panSem.Return rv),y) -> (forall b ls rt val z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->P z) ->Y2r en y ev bs tx msg fence first.
Proof.
intros D start U Saved Root Low M Fr Gap Floor Order P Live Ix A Key Call Inner.
refine(Yi8X en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv M Fr Fr Live Call _).
intros b ls rt val z Enter Run;split;[exact(Inner b ls rt val z Enter Run)|].
pose proof Enter as(vs&_&Found&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fc Found)as ->.
set(v:=set_locals ls(dec_clock en))in*.
assert(Path:reached YjG en(Yh guestFn_ext_code_of)v).
{ eapply reached_child;[apply reached_root|unfold YjG;econstructor;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ Path Call Run)as Time.
destruct(Yi5t en bs pl rows n bo arr tx log builder msg fence first _ orig _ ls rt M Floor Order Ix A Key Enter)as(Rt&target&Addr&Loc).
destruct(Yi89 en ev rec bs pl rows n bo arr tx log builder msg fence first Live)as(sp&Sp&Bound).
exact(YJ5 en v z ev bs tx msg fence first(pass_frame en v ev bs tx msg fence first eq_refl) (Yi8F input ctxt s0 k v z val lower ev sp bs pl rows n bo arr tx log builder msg fence first target D(reached_trans _ _ _ _ _ _ Root Path)U Saved ltac:(lia)Floor Rt Order Addr Loc Run Sp ltac:(lia) (proj1 Fr))).
Qed.
Lemma Yi8a input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yaj bs tx ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YhS op)(ev+n2w 240)%w ->YsM(YeM op)z P ->reached(YeM op)z(YgbA op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YhS op)]YjG ls rt ->reached QG.entry_call start YjG(set_locals ls(dec_clock s))) ->reached(YgbA op)s site x ->lower<=clock x ->YJ site(strlit "ext_code_of")[Var Local(strlit "code_address")] ->w2n rec<=w2n ev ->Y2r s x ev bs tx msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Gap.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya3 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgbA,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(YiX s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_&Bad);discriminate Bad.
- match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Ype x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yas _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFY en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFR en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi48 input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;pose proof(Yi8Z input ctxt s0 k lower en y ev rec bs pl rows n bo arr tx log builder msg fence first orig rv D U Saved(Real _ _ Enter)ltac:(lia)Ms Fr Gap Floor Order(Same s en eq_refl Live)Ien Aen(or_introl Range)Call Inner)as Pass;refine(YJ5 s en x ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl) (YJ5 en y x ev bs tx msg fence first Pass(YJ5 y mid x ev bs tx msg fence first(pass_frame y mid ev bs tx msg fence first eq_refl)_)));refine(Yi8Y op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site[Var Local(strlit "code_address")]Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (YiX y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YZb y mid ev rv eq_refl Placed)(YddB y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi8b input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->Yad a ev ->reached(YeM op)e site x ->sender_site site=true ->YJ site(strlit "get_account")args ->Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ exists z,reached(YeM op)e(YgbA op)z/\lower<=clock z/\ Yd5 z bs pl rows n bo arr tx log builder msg fence first/\ YmS z x ev msg/\Yfz z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(Yi8V input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
assert(Call:YJ(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7k op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Yi7k op Op);reflexivity).
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))e mid _(proj1 M)Path Mark)as(s&Price&Tail).
destruct(YgbH op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live&Is&_) &Orig).
exists s;split;[exact Price|split;[pose proof(Yas _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YJ5 s mid x ev bs tx msg fence first _ Pass).
refine(Yi8a input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _ D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(Yg4 Yb8 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YhS op)]Rd Price(conj eq_refl eq_refl))as(q&R&H).
exact(reached_trans _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YLW s q _ _ _ l ty H Enter))).
Qed.
End QcMn.
Module QYI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qg0 QbdV QuM QbdS QKv QbSV Qb2 QT Qqq QU QIF Qav Qb1 QaF Qap QzY QaG Qft QbD Qf8 Qbs Qpf QQ QQR QeU QbSU QcMe QcMf Qw7 QcMn Qai QbG1 Qon Qaq QJ Qab Qaj QY QN QG Qfh QCO Qak QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi8c(s t:S)key f args ev cost:Ytk f=Some cost ->mapped s ->YH ev ->YF s ev ->Yzo s t key f args ->Yi62 s t ev.
Proof.
intros Price M Fr Ev Bind.
destruct Bind as(vs&p&ls&sh&val&z&Args&Look&Run& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Frame:globals z=globals s/\forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory z a=memory s a).
{ unfold Ytk in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YEV en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YGT en z ev sp val Ev Read Run)as(Gl&_&Mem).
split;[exact Gl|intros a A;apply Mem;exact(Yi64 ev Fr a 16 A ltac:(lia))].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxy en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
split;[exact Gl|intros a A;apply Mem;destruct A;[left;lia|right;lia]]. }
destruct Frame as(G&Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
refine(conj Dom(conj End(conj _ Keep))).
intros k In;change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);now rewrite G.
Qed.
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaD m ax)(functions guestAst)=true.
  Lemma Yi8d ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:S)q bound,nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->Ylj s ev rec root bs pl rows n0 bo arr tx log builder msg fence first -> (bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\ Ylj z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\ Y2r s z ev bs tx msg fence first/\ (scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
split;[apply pass_frame;reflexivity|cbn[scanned_to];exact Prev].
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(Ytk _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaR m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:Yzo s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YI _ _ _ _ B M)as Mu;pose proof(YgAO s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;pose proof(Y3L s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;pose proof(proj1 Ps)as(_&_&Stack&_);pose proof(YdEU key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdET key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z&Path&Last&Mz&Pz&PassZ&Kz);exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];split;[|cbn[scanned_to];rewrite Price;exact Kz];exact(YJ5 s(set_var k val(set_locals(locals s)z0))z ev bs tx msg fence first(YCl s _ ev bs pl rows n0 bo arr tx log builder msg fence first(proj1(proj1(proj2 Ps))) (Yi8c s _ k f args ev cost Price M Fe(proj1 Stack)Bind))PassZ)end end.
Qed.
End PriceReach.
Theorem Yi8e op(e x:S)goal ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped e ->YH ev ->let J:=fun u=>Ylj u ev rec ev bs pl rows n bo arr tx log builder msg fence first in J e ->reached(YeM op)e goal x ->price_site goal=true ->Y2r e x ev bs tx msg fence first.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YgS9 op Op)as(Cut&_&Sc&_).
destruct(YgbG op Op)as(Scan&Check).
destruct(Yi8d price_site outside_price(YhS op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&PassZ&Kz).
apply(YJ5 e z x ev bs tx msg fence first PassZ).
exact(Yi88 op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz(Kz Sc)Rs Mk).
Qed.
Lemma Yi8f input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->Yad a ev ->reached(YeM op)e site x ->sender_site site=true ->YJ site(strlit "get_account")args ->Yd5 x bs pl rows n bo arr tx log builder msg fence first/\ Y2r a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(Yi8b input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
apply(YJ5 a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YJ5 e mid x ev bs tx msg fence first(Yi8e op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
Qed.
End QYI.
Module QpS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QbSZ Qgd Qgr QaI Qai QJ QN QG QmN QT Qab QbSW Qnp QQX QaF Qah QQ Qac Qq7.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QTa QgA QaJ Qb2 Qg7 QaH Qbp QaP Qa3 FrameIterationWork QcE Qay Qao QbS QDh Qcm BBCopy Qam QkJ Qb1 Qap.
Import ListNotations.
Import QkK QbSb Qcj.
Import QbSX BBCall QzG QqY QUq QOk.
Import QqQ QcMU QcMW QKv QcMY QaG QQH QSU Qdl QgY QYI QcMe.
Import QhV.
  Definition Yi8g(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->YkS(dec_clock x).
Lemma Yi8h start lower:Yi8g start lower ->Yi7K start lower.
Proof.
intros Core head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op bs pl rows n bo arr tx log builder msg fence first(ev&rec&r&t&Fr&Lo&Gap&Stack&RM&Rows&Links).
exact(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first RM(Core head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op)).
Qed.
  Lemma Yi8i(s:state 64 HostMemory.HostMemory)ev rec msg bs pl rows n bo arr tx log builder other fence first:Ym3 bs pl rows n bo arr tx log builder other fence first s ->YaE s ev rec ->Ybi s ev msg ->YbO s msg 152/\YbO s msg 160.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&_& (hp&Rows) &_)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
exact(YyV s hp ev a b msg Rows L).
Qed.
Definition Yi8j(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yak a bs pl rows n bo arr tx log builder msg fence first/\ Ybi a ev msg/\YcA bs tx msg fence first x ev.
Import QqY.
Theorem Yi8k input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi8g start lower ->Ynp start lower ->Yi8j start lower ->Yi7D start lower(fun v=>v=242) (fun a z _=>YgAR a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror E242)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8i a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgAk start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YTd input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgAE input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi7U input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi4Q input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YJ5 x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLy 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi7J input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
Theorem Yi8l input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi8g start lower ->Ynp start lower ->Yi8j start lower ->YgAU start lower ->YgAQ start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,YgAR a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(Yg5y start x y u pc Bx Run Ey P2).
exact(Yi8k input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz).
Qed.
Theorem Yi8m input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi8g start lower ->Ynp start lower ->Yi8j start lower ->Yi7D start lower(fun v=>v=241) (fun a z _=>YgAV a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8i a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgAl start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YTd input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgAE input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi7U input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi4Q input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YJ5 x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLy 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi7n input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi7J input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
Theorem selected_call input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi8g start lower ->Ynp start lower ->Yi8j start lower ->YgAY start lower ->YgAU start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgAV a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg5y start x y u pc Bx Run Ey P2).
exact(Yi8m input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz).
Qed.
End QpS.
Module QcMo.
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
Import Parameters.
Import ffi.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import ListNotations.
Import QT Qav Qap Qcf Qbl Q6b QjM QJ QN QbST.
Open Scope N_scope.
Definition creation_setup f:=Ydz Yh4 f||bool_decide(f=strlit "get_account").
Definition Yi8n(q:prog 64):=match q with|panLang.Call _ f _|DecCall _ _ f _ _=>creation_setup f&&negb(bool_decide(f=strlit "extend_memory")) &&negb(bool_decide(f=strlit "get_account")) |_=>false end.
Definition Yi8o:=Eval vm_compute in grow_bad Yi8n[]20.
Definition Yi8p f:=negb(Ydz Yi8o f).
Definition creation_prefix(double:bool):=before_mark YjM(Yh(if double then guestFn_op_create2 else guestFn_op_create)).
Example Yi8q d:excludes_site Yi8n Yi8p(creation_prefix d)=true.
Proof. destruct d;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate Yi8o.
End QcMo.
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
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN Qaq QT Qab Qql QbK.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaH Qbp QaP Qa3 FrameIterationWork BBCopy Qap.
Import ListNotations.
Import BBCall.
Import Qdl QYI.
  Import QcMo Qkq QbFW QbFY Qj7 Qs4.
Definition YfB(d:bool):=Yh(if d then guestFn_op_create2 else guestFn_op_create).
Definition creation_writers(d:bool) {F}(e:state 64 F)ev rec:= (d=false ->forall site args,YJ site(strlit "get_account")args ->YcR(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\ (forall site f args,(if d then YfYi f else YfYY f)=true ->f<>strlit "alloc" ->YJ site f args ->YcR(creation_prefix d)e(rjbL e ev rec)site f args) /\ (forall en,reached(YfB d)e Yby en ->YfyF e ev rec en) /\ (forall u2 last2 exn,reached(YfB d)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End QpF.
Module Q8V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBv QLV QWA Qkq Qav Qcf Qbl QcT Qbc Qaq QJ Qab QN QpF QbST.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Definition Yi8r(q:prog 64):=match q with|Seq(If _(Raise _ _)panLang.Skip) (Dec k _ _ _) =>bool_decide(k=strlit "call_data") |_=>false end.
Definition Yi8s f:=bool_decide(f=strlit "generic_create").
Definition Yi8t(q:prog 64):=match q with|DecCall _ _ f _ _|panLang.Call _ f _=>Yi8s f|_=>false end.
Definition Yi8u:=Eval vm_compute in grow_bad Yi8t[]20.
Definition Yi8v f:=negb(Ydz Yi8u f).
Example generic_origin_tables:forallb(Yrq Yi8r Yi8s)(functions guestAst)=true/\ forallb(YaD(Yiw Yi8r(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb(YaD Yi8t Yi8v)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example generic_op_shape d:excludes_site(Yiw Yi8r(fun _=>false))(fun _=>true)(YfB d)=true/\ Yi8r(YfB d)=false/\ checked_binding_spine Yi8t Yi8v(YfB d)=true/\ before_mark Yi8t(YfB d)=QBv.creation_prefix d.
Proof. destruct d;vm_compute;repeat split;reflexivity. Qed.
Lemma YVN d(e en:S):code e=Yi ->reached(YfB d)e Yby en ->exists pre,evaluate(QBv.creation_prefix d,e)=(None,pre) /\Yj en=Yj pre.
Proof.
intros C R.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Ygm Yi8r(fun _=>false)Yi8s D Par(YfB d)e en Yby C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi8t q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi8t Yi8v Closed _ Spine e x q C At Mark)as Path.
destruct(YBE _ _ _ _ _ Path)as(pre&Run&Frame).
rewrite Cut in Run;exists pre;split;[exact Run|exact(eq_sym Frame)].
Qed.
End Q8V.
Module QcMp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBv QLV QWA Qkq QcT Qbc Qaq QJ Qab QN QpF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import Q8V QXZ Q6b QaM Qb1c QbdF QbdG QbdE QU Qae Qad Qac QQ.
Import ListNotations.
Lemma Yi8w target(u:S)p s:caller_path Yi8t target u p s ->YjM target=true ->caller_path YjM target u p s.
Proof.
intros P On.
assert(Off:forall q,Yi8t q=false ->YjM q=false)by(intros q;destruct q;cbn;auto).
induction P as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- apply at_mark;exact On.
- eapply after_dec;[exact(Off _ Mk)|exact Ev|exact Sh|exact IH].
- eapply Yxi;[exact(Off _ Mk)|exact Ev|exact IH].
- eapply after_bind;first[exact(Off _ Mk)|eassumption|reflexivity].
Qed.
Lemma Yi8x d(e en:S):mapped e ->reached(YfB d)e Yby en ->exists u prior ca,caller_path YjM(YEp d)u(creation_body d)e/\ evaluate(creation_cut true d,e)=(None,prior) /\Yn prior ca/\ (w2n ca<=w2n Yy ->w2n ca+24<=w2n(Yac ca(n2w 24))) /\ Ya en(strlit "contract_address")ca.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Ygm Yi8r(fun _=>false)Yi8s D Par(YfB d)e en Yby C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi8t q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi8t Yi8v Closed _ Spine e x q C At Mark)as Path.
assert(First:first_mark Yi8t(YfB d)=Some(YEp d))by(destruct d;vm_compute;reflexivity).
pose proof(YefY _ _ _ _ _ Path)as Fst;rewrite First in Fst;injection Fst as<-.
destruct Here as[Ef Ea];subst f args.
pose proof(Yi8w _ _ _ _ Path eq_refl)as P.
destruct(Ygac e x d M P)as(y&z&ca&To&Hp&_&_&Room&Limit&_&LocalKey&_).
destruct(YBE _ _ _ _ _ To)as(prior&E&Frame).
rewrite Ygad in E.
exists x,prior,ca;refine(conj P(conj E(conj _(conj Room _)))).
- unfold Yn;rewrite(f_equal globals Frame:globals prior=globals y);exact Hp.
- exact(YgaZ x d ls rt ca(proj1(path_mapped _ _ _ _ M At))LocalKey Enter).
Qed.
End QcMp.
Module QcMq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBv QXZ Qbdj Qbdl QbdE Qmv Qwr Qan QcB QaM Qlb QeR QQ Qbc QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Import alignment.
Import QJ QcMp Q8V QfZ QU QaJ Qkq QpF QbZ Qab.
Theorem Yi8y(h en:S)second bs pl rows n bo arr tx log builder msg fence first:mapped h ->Scratch h ->reached(YfB second)h Yby en ->w2n YG<=w2n bs -> (forall early prior,evaluate(creation_cut early second,h)=(None,prior) ->Yak prior bs pl rows n bo arr tx log builder msg fence first) ->exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca.
Proof.
intros M ScratchH At Floor Tables.
destruct(Yi8x second h en M At)as(u&prior&ca&Path&Cut&Hp&Room&Arg).
destruct(YVN second h en(proj1 M)At)as(pre&Exec&Entry).
pose proof(Tables false pre Exec)as Now.
pose proof(Tables true prior Cut)as(hp&old&fresh&warm&L).
pose proof(Ydo prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_&Al&Limit&BT&Th&Fm&Msg&Top&FH&_).
specialize(Room Limit).
destruct(Ygc4 h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' &_&B' &_).
pose proof Now as(endp&os&fs&ws&Pend&_&Cap&_&_&_&_&_&Bs&Ts&_).
pose proof(Ydo pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YKF prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)) (YuH prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(Ysg prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yac ca(n2w 24))old fresh warm L New(YmB ca _)ltac:(lia) (eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.
destruct(Ygc9 prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yac ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)as(Bot&Region).
exists ca;split;[exact Arg|].
exact(Yca pre en bs tx msg fence first ca(Ya0 pre en _ _ _ _ _ Entry) (conj Al(conj Bot Region))).
Qed.
End QcMq.
Module QcMr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QWa QbcU QbcX QbcT QWA Q6Z Qkq Qb3w Qaa Qap Qbl QaM Qbc Qw7 Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Local Abbreviation cut_body:=(before_mark gc_m1 Yby).
Example Yi8z:checked_binding_spine account_mark YgYT cut_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi90(en x:S)site args:code en=Yi ->reached cut_body en site x ->YJ site(strlit "get_account")args ->caller_path account_mark sender_site x Yby en/\args=sender_args.
Proof.
intros C At Here.
assert(Mark:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgYT YQl _ Yi8z en x site C At Mark)as Path.
change(caller_path account_mark site x(before_mark gc_m1 Yby)en)in Path.
rewrite YgYd in Path|-*.
cbn[before_mark gc_m1 YfYa sender_read size_guard]in Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfQb _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfQb _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3w.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfQb _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfQb _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
assert(Ends:forall q z,caller_path account_mark site x q z ->account_mark q=true ->site=q/\x=z).
{ intros q z H On;inversion H;subst;try congruence;split;reflexivity. }
destruct(Ends _ _ Last eq_refl)as(-> & ->).
split.
- eapply Yxi;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply Yxi;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
- exact(eq_sym(proj2 Here)).
Qed.
Lemma Yi91(s t:S)ev:YH ev ->YK6 s t ev ->Yi62 s t ev.
Proof.
intros(Lo&Hi&_) (G&D&B&W).
refine(conj D(conj B(conj _ _))).
- intros k In;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcMr.
Module QcMs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcY QWa QbcU QbcX QbcT QbeX QkC Q6Z Qkq Qav Qb3w Qcf QaM QQ Qbc Qac QJ Qab QN QbST.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import ListNotations.
Definition Yi92(p:prog 64):bool:=match p with Seq(panLang.Call _ f[Var Local k])_=>bool_decide(f=strlit "warm_address") &&bool_decide(k=strlit "contract_address") |_=>false end.
Definition Yi93:=Eval vm_compute in grow_bad Yi92[]20.
Definition Yi94 f:=negb(Ydz Yi93 f).
Example warming_closed:forallb(YaD Yi92 Yi94)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warming_spine:checked_sequence_spine Yi92 Yi94 Yby=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi95(s w:S)k sh f args b:caller_path Yi92 Ygg w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ caller_path Yi92 Ygg w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;eassumption]. Qed.
Lemma warming_origin(en w:S):mapped en ->reached Yby en Ygg w ->exists x p ls rt rv z,caller_path account_mark sender_site x Yby en/\ QJ.entry_call x(strlit "get_account")sender_args p ls rt/\ evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\Yj w=Yj z/\ FLOOKUP(locals w)(strlit "sender_address")=FLOOKUP(locals x)(strlit "sender_address").
Proof.
intros M At.
pose proof(sequence_spine_path Yi92 Yi94 warming_closed Yby warming_spine en w Ygg(proj1 M)At eq_refl)as Path.
rewrite YgYd in Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfQb _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfQb _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3w.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfQb _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfQb _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
assert(AtX:caller_path account_mark sender_site x Yby en).
{ rewrite YgYd;unfold x.
eapply Yxi;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply Yxi;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
}
rewrite sender_binding in Last.
destruct(Yi95 _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Next).
exists x,p,ls,rt,rv,z;refine(conj AtX(conj Enter(conj Run _))).
rewrite YgYh in Next.
destruct(Yi95 _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Tail).
assert(Cx:code x=Yi)by exact(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ AtX))).
assert(Cz:code z=Yi).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_&_&_&_&_&_&Code&_).
rewrite Code;exact Cx. }
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
pose proof(YgYi post t _ _ _ _ Cz E Call)as Frame.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3w.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3w.YUE _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgYl _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-;split;[exact Frame|].
unfold post;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcMs.
Module Q7K.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbt QWa Qbgd Qdl QbZ QkC QZ QT Qkq QcMJ QcMr QcMs Q4t Qan QaF Qaa QbQ Qap QaG Qf8 QrE QQ QbF Qba Qac Qw7 QSU QQH QWL Qai QJ Qab QY QN QG Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QP6 Qmv QbeX QcMH QfZ Q75 Qko.
Definition warm_sender(h:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first sp,YH ev/\YF h ev/\empty_word h/\ Yd5 h bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yaj bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yl h ev 168=Yl h msg 152.
Definition Y0n(h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,YH ev/\YF h ev/\empty_word h/\ Yd5 h bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yaj bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yl h ev 168=Yl h msg 152.
Definition Y2X(s:S)ev bs tx msg fence first ca:=exists pl rows n bo arr log builder,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 168=Yl s msg 152/\YjZ s msg 152/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca/\ Yd5 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yaj bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycp bs tx msg fence first s sender.
Theorem Yi96 input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->Y0n h ev bs tx msg fence first ->reached Yby h Ygg w ->Yi5Y w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->Y2X w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Ix))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfg x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycp bs tx msg fence first c addr).
{ refine(Ymd bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya0 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi6k input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfg z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yl w ev 168=Yl w msg 152).
{ split;[exact(Yi5Z w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjZ w msg 152).
{ apply(Y9a z w msg Frame);apply Linked;apply(Y9a x c msg eq_refl).
refine(Yi6S h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yua c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi92 Yi94 warming_closed Yby warming_spine h w Ygg(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(Yek7(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yca z w bs tx msg fence first ca(Ya0 z w _ _ _ _ _ Frame) (Yca c z bs tx msg fence first ca Move(Yca x c bs tx msg fence first ca(Ya0 x c _ _ _ _ _ eq_refl) (YTV h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YK9 c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|split].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymd bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya0 z w _ _ _ _ _ Frame X(Move X R)). }
change(Yl(Yj w)ev 168=Yl(Yj w)msg 152);rewrite Frame.
change(Yl z ev 168=Yl z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yl z ev 168=Yl x msg 152).
assert(MsgX:Yl x msg 152=Yl h msg 152).
{ unfold Yl;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yl x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YKL input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yl;apply Keep;intros i In E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Theorem Yi97 input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->Y0n h ev bs tx msg fence first ->reached Yby h Ygg w ->Yi5Y w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->Yi5b w ev).
Proof.
intros D start U P Site Rd Run Low M Sender Reach.
destruct(Yi96 input ctxt s0 k lower a u h w ev bs tx msg fence first D U P Site Rd Run Low M Sender Reach)as(Row&Reads).
split;[exact Row|].
intros ca K C Tr.
destruct(Reads ca K C Tr)as(pl&rows&n&bo&arr&log&builder&Facts).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca;exact Facts.
Qed.
End Q7K.
Module QcMt.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qbf Qg0 QbdD QBv QO8 QBV QT QrZ QcMM QbFW Qli Qan Qco Qaa Qap Qcf QcB Q6b QtB Qql QAB QQ QjM Qf2 Qbc Qfx Qac Qaq QJ QbK Qaj Qbv Qmx QN QG Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi98(start e:S)ev rec(second:bool):panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yb5 e YcZ YcY YG -> (second=false ->forall site args,YJ site(strlit "get_account")args ->YcR(creation_prefix second)e(rjbL e ev rec)site(strlit "get_account")args) ->Yez(creation_prefix second)e(rjbL e ev rec)(creation_prefix second).
Proof.
intros Cs Root M Fe Gap Layout Writers.
pose proof(Yi6u e ev rec second M Layout Fe Gap)as Pair.
set(o:=e).
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
enough(Scan:forall n q,Yjk(pair_store second n)(effect_function(YgaT second)5)q=true ->Yez(creation_prefix second)e Q q)by exact(Scan _ _(YgaU second)).
intros n;induction n using lt_wf_ind.
intros stmt Check.
refine(YCA(creation_prefix second)e Q T _(Yqm _ _ Q T(YgaT second)_ M 5)M(pair_store second n)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YgaT in B;rewrite !orb_true_iff in B;destruct B as[[Core|Cr]|[Ex|Ga]].
4:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
exact(Writers Off site args Here x p ls rt r0 z At Ix Enter Body Fl). }
3:{ apply bool_decide_spec in Ex;subst f.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl). }
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfYX in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
apply andb_true_iff in Core as[B Disabled];apply Bool.negb_true_iff in Disabled.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
6:congruence.
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- intros q Sp.
destruct(Yns q)eqn:L.
+intros x r0 z At Ix Body Fl;destruct q;try discriminate L.
exact(Yfxg x z o ev rec _ _ r0 L Fe Gap Ix Body Fl).
+destruct(YgaV _ _ _ Sp L)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End QcMt.
Module QcMu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbt QWa Qbgd Qdl QT Qkq QcLl QcMr QbQ Qap Qbl QaG Qf8 QQ Qac Qw7 QSU QQH QWL Q4V QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Definition Yi99(h:S):=exists ev bs pl rows n bo arr tx log builder msg fence first,YH ev/\YF h ev/\empty_word h/\ Yd5 h bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first h ev.
Lemma sender_runtime(h:S):mapped h ->Yi99 h ->YW1(before_mark gc_m1 Yby)h(strlit "get_account")Yi4O.
Proof.
intros M(ev&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Fr&Ev&Emp&Idx&Target)site args x p ls rt Here Route Enter.
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yi90 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Ix))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YTt x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QcMu.
Module QcMv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv QT QcMG Qkq QcMQ QU QfZ QbdE QcMq Qkc Q7K QZ Qab Q8V QcMt QcMK QcMu QcMP Qan QaF Qap QcB Q6b Qql QQ Qba QQH Qai QJ QbK Qaj QY QN QG QpF QcMH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi9A input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yez(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ forall en,reached(YfB d)e Yby en ->Yi99 en/\ (Yl e ev 168=Yl e msg 152 ->Y0n en ev bs tx msg fence first) /\ Yi6Q e en msg/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi98 start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi4Q input ctxt s0 k lower a u e e ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi6P start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YVN d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi75 e ev rec bs pl rows n bo arr tx log msg fence first builder start d early C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi76 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi6m ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y9a pre en msg Frame(Links H))|]. refine(Yi8y e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
change(Yl(Yj en)ev 168=Yl(Yj en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcMv.
Module QcMw.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbN Qav QN QT QWx Qbs.
Import words.
Import QbST Qcf QY.
Local Opaque evaluate Yi guestAst.
Import Qkq.
Section Cut.
Variables(stop target:prog 64->bool) (allowed:funname->bool).
  Fixpoint enclosing_cut(p:prog 64):option(prog 64):=if stop p then Some p else if target p then None else match p with|Seq a b=>if excludes_site target allowed a then enclosing_cut b else None|Dec _ _ _ b=>enclosing_cut b|DecCall _ _ f _ b=>if allowed f then enclosing_cut b else None|_=>None end.
Hypothesis closed:forallb(YaD target allowed)(functions guestAst)=true.
Lemma Yi9B {F} p:forall cut,enclosing_cut p=Some cut ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->target goal=true ->exists u,reached p s cut u/\reached cut u goal t.
Proof.
induction p;intros cut Q st last goal C Reach Mark;cbn[enclosing_cut]in Q;destruct(stop _)eqn:Off in Q.
all:try solve[injection Q as<-;exists st;exact(conj(reached_root _ _)Reach)].
all:destruct(target _)eqn:No in Q;try discriminate Q.
all:destruct(Ya3 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|];pose proof(YfE _ _ _ _ C Edge)as Cu.
- inversion Edge;subst.
destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(excludes_site _ _ _)eqn:L in Q;[|discriminate Q].
inversion Edge;subst.
+pose proof(YaR target allowed closed _ _ _ _ Cu L Tail);congruence.
+destruct(IHp2 _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(allowed _)eqn:A in Q;[|discriminate Q].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI target allowed closed _ _ _ _ _ _ C E A)as Bad end.
pose proof(YaR target allowed closed _ _ _ _ Cu Bad Tail);congruence.
+destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
Qed.
End Cut.
Import string.
Import ListNotations.
Definition Yi9C(p:prog 64):bool:=match p with|Seq(panLang.Call _ f _)(Seq(panLang.Store _ _)_)=>bool_decide(f=strlit "increment_nonce") |Dec k One _ _=>bool_decide(k=strlit "reservoir") |_=>false end.
Definition Yi9D:=Eval vm_compute in grow_bad Yi9C[]20.
Definition Yi9E f:=negb(Ydz Yi9D f).
Example nonce_safe_closed:forallb(YaD Yi9C Yi9E)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_common_cut:enclosing_cut gc_m2 Yi9C Yi9E Yby=Some gc_t2.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi9F {F}(en u:state 64 F)branch:code en=Yi ->reached Yby en branch u -> (branch=gc_col \/branch=YcK) ->exists v,reached Yby en gc_t2 v/\reached gc_t2 v branch u.
Proof.
intros C At Arms.
refine(Yi9B gc_m2 Yi9C Yi9E nonce_safe_closed _ _ nonce_common_cut en u branch C At _).
destruct Arms as[->| ->];reflexivity.
Qed.
Import QyV QbG Qaf.
Local Definition Yi9G(p:prog 64):=match p with|Seq a b=>excludes_site Yi9C Yi9E a&&excludes_site Yi9C Yi9E b|Dec _ _ _ b=>excludes_site Yi9C Yi9E b|panLang.Skip=>true|_=>false end.
Local Lemma Yi9H {F}(s t:state 64 F)p q:Yi9G p=true ->code s=Yi ->reached p s q t ->Yi9C q=true ->t=s.
Proof.
intros Check C At Mark.
destruct(Ya3 _ _ _ _ At)as[[_ E]|(a&u&Edge&Within)];[symmetry;exact E|].
pose proof(YfE _ _ _ _ C Edge)as Cu.
destruct p;try discriminate Check;cbn[Yi9G]in Check;inversion Edge;subst;try apply andb_true_iff in Check as[H1 H2];exfalso;match goal with H:excludes_site _ _ ?p=true,R:reached ?p _ _ _|- _=>pose proof(YaR Yi9C Yi9E nonce_safe_closed _ _ _ _ Cu H R);congruence end.
Qed.
Local Lemma Yi9I {F} g a b(s y:state 64 F)p:child_run(If g a b)s p y ->y=s/\(p=a \/p=b).
Proof.
intro Edge;inversion Edge;subst;split;[reflexivity|].
match goal with|- (if ?cond then _ else _)=_ \/_=>destruct cond;auto end.
Qed.
Lemma Yi9J(en u:state 64 HostMemory.HostMemory)branch:code en=Yi ->reached Yby en branch u -> (branch=gc_col \/branch=YcK) ->reached Yby en gc_t2 u.
Proof.
intros C At Arms.
destruct(Yi9F en u branch C At Arms)as(v&R&Tail).
assert(Mark:Yi9C branch=true)by(destruct Arms as[->| ->];reflexivity).
pose proof(YN _ _ C _ _ R)as Cv.
enough(u=v)by(now subst u).
rewrite(proj2 gc_cut2)in Tail.
destruct(Ya3 _ _ _ _ Tail)as[[_ Eq]|(q&x&Edge&Within)];[symmetry;exact Eq|].
pose proof(YfE _ _ _ _ Cv Edge)as Cx.
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)].
- destruct(Ya3 _ _ _ _ Within)as[[_ Eq]|(p&y&Choose&More)];[symmetry;exact Eq|].
destruct(Yi9I _ _ _ _ _ _ Choose)as(-> & [->| ->]).
+exact(Yi9H _ _ gc_col _ eq_refl Cv More Mark).
+exact(Yi9H _ _ panLang.Skip _ eq_refl Cv More Mark).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval v gc_c2)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(False_rect _(YggP v x Run))|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exact(Yi9H _ _ YcK _ eq_refl Cv Within Mark).
Qed.
Import QcMs QbeX.
Definition Yi9K:=Eval vm_compute in grow_bad gc_m2[]20.
Definition Yi9L f:=negb(Ydz Yi9K f).
Example collision_safe_closed:forallb(YaD gc_m2 Yi9L)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example before_collision:enclosing_cut Yi92 gc_m2 Yi9L Yby=Some Ygg.
Proof. vm_compute;reflexivity. Qed.
Example collision_spine:checked_sequence_spine gc_m2 Yi9L Ygg=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi9M(en u:state 64 HostMemory.HostMemory)branch:code en=Yi ->reached Yby en branch u -> (branch=gc_col \/branch=YcK) ->exists w,reached Yby en Ygg w/\caller_path gc_m2 gc_t2 u Ygg w.
Proof.
intros C At Arms.
pose proof(Yi9J en u branch C At Arms)as Hit.
destruct(Yi9B Yi92 gc_m2 Yi9L collision_safe_closed _ _ before_collision en u gc_t2 C Hit eq_refl)as(w&Enter&Path).
exists w;exact(conj Enter(sequence_spine_path gc_m2 Yi9L collision_safe_closed _ collision_spine w u gc_t2(YN _ _ C _ _ Enter)Path eq_refl)).
Qed.
End QcMw.
Module QcMx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBv QWA Qkq Qav Qbc QJ Qab QN QpF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import Q8V QcMw QXZ QGj Q6b Qak Qaf QbN Qbs.
Example handler_nonce_cut d:enclosing_cut Yi8t Yi9C Yi9E(YfB d)=Some(YEp d).
Proof. destruct d;vm_compute;reflexivity. Qed.
Example after_start_clear:excludes_site Yi9C Yi9E QGj.after_started=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi9N d(e t:S):code e=Yi ->reached(YfB d)e YcK t ->exists en,reached(YfB d)e Yby en/\reached Yby en YcK t.
Proof.
intros C At.
destruct(Yi9B Yi8t Yi9C Yi9E nonce_safe_closed _ _(handler_nonce_cut d)e t YcK C At eq_refl)as(x&Enter&Path).
pose proof(YN _ _ C _ _ Enter)as Cx.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(b&y&Edge&Within)];[discriminate Bad|].
pose proof(YfE _ _ _ _ Cx Edge)as Cy.
pose proof(reached_child _ _ _ _ _ _ Enter Edge)as R.
unfold YEp in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx YfYW Lookup)as Body;subst b end.
eexists;exact(conj R Within).
- exfalso;pose proof(YaR Yi9C Yi9E nonce_safe_closed _ _ _ _ Cy after_start_clear Within)as Bad.
discriminate Bad.
Qed.
End QcMx.
Module QcMy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QTg Qdl QbZ Qwr Qap Qf8 Qakx Qlb QeR Qw7 QWL Qab QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Qbd6.
Lemma Yi9O(x z:S)bs pl rows n bo arr tx log builder msg fence first hp stop rec:window_output x z hp stop bs rec ->Yd5 x bs pl rows n bo arr tx log builder msg fence first ->Yd5 z bs pl rows n bo arr tx log builder msg fence first/\ Ycb x z bs tx msg fence first.
Proof.
intros Out(RM&Cache&Idx).
destruct RM as(h&old&fresh&warm&L).
pose proof(Ydo x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(window_low _ _ _ _ _ _ Out a(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(unfold Yga8;cbn[List.map List.In];tauto))as BG.
pose proof(G(strlit "ts")ltac:(unfold Yga8;cbn[List.map List.In];tauto))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(Ysg x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(Ydes x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(Y3x x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
exact Pass.
Qed.
End QcMy.
Module QcMz.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbd5 Qbd6 QT Qan Qah QQ Qac Qai QJ QN QG Qb48 Qae.
Import Qbd7 QcLy QbdB Qbcw QbA7 QsA QY Qab Qap QU QbF QgY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Import QcMy Qf8 Qbd2 Qbcz QbZ Qdl QaR QaD QrE Qnu QaG Qlu Qw7.
Import QbA5 Qbd6 QZ Qaa Qau.
Theorem Yi9P input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfp s bs 72 20 key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yl t msg 32=Yl s msg 32/\ YF t ev/\Yd5 t bs pl rows n bo arr tx log builder msg fence first/\ Yfz s t bs tx msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(f_equal(fun z=>Yl z msg 32)Eq)|].
split;[unfold YF;rewrite(f_equal globals Eq:globals t=globals s);exact Act|].
split;[exact(Yfg s t _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)|].
intros X R;exists X;exact(conj(Ya0 s t _ _ _ _ _ Eq X R)(fun _ _ H=>H)). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycu s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf4f x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoZ s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yga0 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfg s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi5L input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yx7 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Yx7;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgaH input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi9O a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(Yfg y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
{ assert(E:Yl y msg 32=Yl x msg 32).
{ unfold Yl;refine(Yf4b x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark fence(w2n first-w2n fence)_(or_intror(conj eq_refl eq_refl))_).
unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Yl in*;rewrite(f_equal memory Et:memory t=memory b), (window_low _ _ _ _ _ _ Out(msg+n2w 32)%w), (f_equal memory Ea:memory a=memory y),E,(f_equal memory Ex:memory x=memory s);[reflexivity| |];rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
- unfold YF;rewrite(f_equal globals Et:globals t=globals b).
rewrite(window_globals _ _ _ _ _ _ Out _(or_introl eq_refl)),Ka by(unfold Yx7;cbn[List.map List.In];tauto).
rewrite(f_equal globals Ex:globals x=globals s);exact Act.
- split;[exact(Yfg b t _ _ _ _ _ _ _ _ _ _ _ _ Et Ib)|].
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yi6 x bs tx msg fence first O X R(Ya0 s x _ _ _ _ _ Ex X Old))as Joined.
assert(Y:Y7 y bs tx msg fence first Both).
{ refine(proj1(YgZw x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined _ _ _)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
exists Both;split;[|intros;now right].
exact(Ya0 b t _ _ _ _ _ Et Both(Pass Both(Ya0 y a _ _ _ _ _ Ea Both Y))).
Qed.
End QcMz.
Module QcN0.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QU Qap QP6 Qah QQ QbF Qac Qai Qaf QJ Qab Qnu QY QN QG QaT.
Import SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLl QcLz QcM0 Qbcw Qfv QbF QY Qnu Qan QU.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Import QcMz QcMJ Qf8 QfZ Qdl Qbae Qlu QbZ QP6 QaG QrE Qba.
Import QZ.
Theorem Yi9Q input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Yl z msg 32=Yl en msg 32/\ YF z ev/\Yd5 z bs pl rows n bo arr tx log builder msg fence first/\ Yfz en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yca en e bs tx msg fence first target(Ya0 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6k input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(Yfg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfg mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YVb mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(Yua e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YK9 e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Yi9P input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoZ mid x _ _ _ _ eq_refl Bk)Ixx)as(MsgKeep&ActL&IL&Move).
split.
{ unfold Yl;rewrite(f_equal memory Frame:memory z=memory last).
exact(eq_trans MsgKeep(Cells 32 ltac:(lia))). }
split;[unfold YF;rewrite(f_equal globals Frame:globals z=globals last);exact ActL|].
split;[exact(Yfg last z _ _ _ _ _ _ _ _ _ _ _ _ Frame IL)|].
intros X R.
pose proof(Pass X(Ya0 en e _ _ _ _ _ eq_refl X R))as Rm.
destruct(Move X(Ya0 mid x _ _ _ _ _ eq_refl X Rm))as(Y&Ry&Keep).
exists Y;exact(conj(Ya0 last z _ _ _ _ _ Frame Y Ry)Keep).
Qed.
Theorem Yi9R input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->YF z ev/\Yd5 z bs pl rows n bo arr tx log builder msg fence first/\ Yfz en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
exact(proj2(Yi9Q input ctxt s0 k en z ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix)).
Qed.
End QcN0.
Module QcN1.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbcb QSI QT QcMB Qkq QcM1 QcLl QcMC Q75 Q4t Qbl QQ QbF Qkm QJ QjJ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QyV QWa QFf QFY QaG QwB Qaq Qe0 Qab.
Definition nonce_part(hit:bool):=if hit then gc_col else before_mark Yp8 YcK.
  Lemma Yi9S(s x:S)ev hit q args:mapped s ->YF s ev ->lreach(nonce_part hit)s q x ->YJ q(strlit "increment_nonce")args ->gas_step s x ev/\YYV s x/\args=sender_args.
Proof.
intros M A R Here.
assert(Head:forall tail u,lreach(Seq YJj tail)u q x ->hasc(strlit "increment_nonce")tail=false ->u=x/\args=sender_args).
{ intros tail u Path Clear.
destruct(YdW _ _ _ _ _ Path)as[[->_]|[N|(z&_&Z)]].
- contradiction.
- destruct(YGb _ _ _ _ _ _ N)as(-> & ->);exact(conj eq_refl(eq_sym(proj2 Here))).
- exfalso;exact(Yfj _ _ _ _ _ _ Z Here Clear). }
destruct hit.
- change(lreach(Seq YJj(nonce_tail true))s q x)in R.
pose proof(Head _ _ R ltac:(vm_compute;reflexivity))as(-> & ->);repeat split;intros;reflexivity.
- set(slot:=match YcK with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcK with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
set(tail:=before_mark Yp8(nonce_tail false)).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq YJj tail)))s q x)in R.
destruct(Ymr _ _ _ _ _ _ _ R)as[[->_]|(v&_&_&Path)];[contradiction|].
destruct(YdW _ _ _ _ _ Path)as[[->_]|[N|(u&Write&Z)]].
+contradiction.
+exfalso;exact(Yfj _ _ _ _ _ _ N Here ltac:(vm_compute;reflexivity)).
+pose proof(Head _ _ Z ltac:(vm_compute;reflexivity))as(-> & ->).
assert(G:YgZV ev store)by(apply YgZY;vm_compute;reflexivity).
destruct(G(set_var(strlit "reservoir")v s)x None M A(or_introl eq_refl)Write)as(Step&Loc).
split;[exact Step|split;[|reflexivity]].
intros k I;rewrite(Loc eq_refl k I);unfold set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
Qed.
End QcN1.
Module QcN2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbt QWa Qbgd Qdl QT QcMJ QcMr QcMs Q4t Qaa Qap QaG Qf8 QrE QQ QbF Qac Qw7 QSU QQH QWL QJ Qab QN Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU Qmv QbeX QfZ Q75.
Import QcN1 SiteTracker QFf QFY QcLm QcLl.
Definition Yi9T(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,YH ev/\YF s ev/\ Yd5 s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")addr/\Ycp bs tx msg fence first s addr.
Lemma nonce_read(s:S)hit:mapped s ->Yi9T s ->YW1(nonce_part hit)s(strlit "increment_nonce")Yi4l ->YW1(nonce_part hit)s(strlit "increment_nonce")Yi4m.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0)Edits site args x p ls rt Here Route Enter.
destruct(Yi9S s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Edits site _ x p ls rt Here Route Enter)as Edit.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct Edit as[Edit|Indexed];[left|now right].
split;[|exact Edit].
assert(Outer:Yi62 s x ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCl s x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first s x(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A))))as Read.
pose proof(Ymd bs tx msg fence first s x addr Pass Key0)as Key.
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Read)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Read))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Read Low))).
- left;left;exact(conj(proj1(proj2(proj2 Read)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj(proj1(Yfg x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Read)) (conj(readable_frame true x c tx addr eq_refl Phase)Addr)).
Qed.
End QcN2.
Module QcN3.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbt QFf QSI QfZ QFY QbZ QT QU Q75 Qaa QaG QrE QQ Qw7 QWL Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcN0 QcN2 Qdl Qba Qan Qf8 Qap.
Definition Yi9U(s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,w2n YG<=w2n bs/\Yd5 s bs pl rows n bo arr tx log builder msg fence first/\ Yci s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yaj bs tx/\YH ev/\YF s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycp bs tx msg fence first s sender.
Lemma Yi9V input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9U s ->QJ.entry_call s(strlit "account_deployable")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi9T(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya0 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi9R input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yfg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)(conj _ _)))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymd bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya0 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.
Lemma Yi9W(s t:S)ev:Yi9U s ->YF s ev ->gas_step s t ev ->YYV s t ->Yi9U t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi62 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCl s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YTV s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _ _))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ymd bs tx msg fence first s t sender Pass Key).
Qed.
End QcN3.
Module QcN4.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLj Qbt QFf QSI QfZ QFY QbZ QT QU QcLx Q75 QaG QrE QQ Qw7 QWL Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcN3 Qdl Qap.
Lemma Yi9X input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9U s ->QJ.entry_call s(strlit "is_account_alive")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi9U(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi5K input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yca z q bs tx msg fence first ca(Ya0 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _ _)))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Yi4b en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymd bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya0 z q _ _ _ _ _ eq_refl X(Pass X(Ya0 s en _ _ _ _ _ eq_refl X R))).
Qed.
End QcN4.
Module QcN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFf QSI QFY Q75 QaG QQ Qbc Qkm QjJ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Import Qbcb QcMw Qkq QJ QY Q6Z Qb3w QaM.
Definition Yi9Y ev(p:prog 64):=forall(s u:S),mapped s ->YF s ev ->caller_path gc_m2 gc_t2 u p s ->exists x,reached p s YIm x/\gas_step s x ev/\YYV s x/\ caller_path gc_m2 gc_t2 u YIm x.
Lemma nonce_decl ev k sh e q:~YgZS k ->Yi9Y ev q ->Yi9Y ev(Dec k sh e q).
Proof.
intros Ne Q s u M Act Route.
destruct(YfQb _ _ _ _ _ _ _ _ Route eq_refl)as(v&E&Shape&Rest).
destruct(Q(set_var k v s)u M Act Rest)as(x&At&G&L&A).
exists x;split.
- eapply reached_trans;[eapply reached_child;[apply reached_root|apply dec_run;[exact E|exact Shape]]|exact At].
- split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma Yi9Z ev p q:YgZV ev p ->gc_m2(Seq p q)=false ->Yi9Y ev q ->Yi9Y ev(Seq p q).
Proof.
intros Gas Off Q s u M Act Route.
destruct(Qb3w.path_seq _ _ _ _ _ _ Route Off)as(z&Run&Rest).
destruct(Gas s z None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Az:YF z ev)by(unfold YF;rewrite(proj1 G);exact Act).
destruct(Q z u(YI _ _ _ _ Run M)Az Rest)as(x&At&H&L&A).
exists x;split.
- exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Run))At).
- exact(conj(YgZU _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))A)).
Qed.
Theorem Yi9a ev:Yi9Y ev YWE.
Proof.
apply nonce_decl;[unfold YgZS;intros[H|H];discriminate H|].
apply Yi9Z.
- apply gas_if,YgZZ;[apply YgZX;unfold YgZS;intros[H|H];discriminate H|apply YgZW].
- reflexivity.
- apply nonce_decl;[unfold YgZS;intros[H|H];discriminate H|].
apply nonce_decl;[unfold YgZS;intros[H|H];discriminate H|].
apply Yi9Z;[apply YgZY;vm_compute;reflexivity|reflexivity|].
change(Yi9Y ev YIm).
intros s u M A R;exists s;split;[apply reached_root|split;[repeat split;intros;reflexivity|]].
split;[unfold YYV;intros;reflexivity|exact R].
Qed.
Import QcN4 QcN2 QcN3 QaF QG QbF Qai Qac.
Lemma Ye4I(s w:S)k sh f args b:caller_path gc_m2 gc_t2 w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh/\shape_of v=rt/\ caller_path gc_m2 gc_t2 w b(set_var k v(set_locals(locals s)mid)).
Proof.
intros Path;inversion Path;subst;do 5 eexists;repeat split;first[eassumption|reflexivity].
Qed.
Theorem Yi9b input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcK) -> (forall w s,reached Yby en Ygg w ->evaluate(YsG,w)=(None,s) ->Yi9U s) ->Yi9T t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi9M en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYy,YgZ2 in E,Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye4I _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi9X input ctxt s0 k lower s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9a ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9W q x ev Post Active Gas Names)as X.
unfold YIm in PathX,Reach.
destruct(Ye4I _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&_&_&End).
pose proof(Qb3w.YUE _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
exact(Yi9V input ctxt s0 k lower x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)).
Qed.
End QcN5.
Module QcN6.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QSI QfZ QT QU QcLl Q7n Q4t Qco Qap QaG Qsl QQ Qbr Qkm QJ Qab Qbv QjJ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qdl Q75 QcN3 QFc.
Lemma Yi9c(s t:S)ev:mapped s ->Yi5b s ev ->evaluate(YsG,s)=(None,t) ->Yi9U t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read)Run.
destruct(YZV s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Y9O s t ev(load_table(memory s)ev 168)ca M K Ev(conj(Ycr s ev 168 M Fr ltac:(lia)eq_refl)(Ybx s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(Ymd bs tx msg fence first s t sender Move Read))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YXd en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YXd en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcN6.
Module QcN7.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import SourceSemantics Parameters.
Import QBv QcA Qs6 Qji QT QU QbFY Qkq QVx QwB Qb1 Qap QbD QGj QRF Q6b Qj7 Qs4 Qql QaM QQ Qbc Qac QJ QbK Qab QY QN QG QSe Qar Q2L.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yi9d {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yez(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) -> (forall en,reached(Yh guestFn_op_create)e Yby en ->Yhyd e ev rec en) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create)e YcK u2/\qbb e ev rec u2/\ evaluate(YcK,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t=Yj last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yhh _ _ _ _ create_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfYe u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YqP e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(Yhyf en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yho e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOV post w' e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ytd QGj.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(Yho e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(Yfy6 u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QGj.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
Theorem Yi9e {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yez(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) -> (forall en,reached(Yh guestFn_op_create)e Yby en ->Yhyd e ev rec en) ->YaE e ev rec ->Yad e ev ->YZ e -> (forall u2 last2 exn,reached(Yh guestFn_op_create)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDG _ _ _ create_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfYe u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YqP e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yj t=Yj z0)by(rewrite Exit;exact SFw).
destruct(Yhyg en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(Yho e z0 t ev rec SFt Iz).
+assert(SF3:Yj t=Yj last2)by(rewrite SFt;exact SF2).
exact(Yho e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(Yhyf en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yho e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOV post w' e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ytd QGj.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(Yho e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(Yfy6 u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
Theorem Yi9f {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yez(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) -> (forall en,reached(Yh guestFn_op_create2)e Yby en ->Yhyd e ev rec en) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create2)e YcK u2/\qbb e ev rec u2/\ evaluate(YcK,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t=Yj last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yhh _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfYk u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YqP e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(Yhyf en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yho e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOV post w' e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ytd QGj.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(Yho e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(Yfy6 u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QGj.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
Theorem Yi9g {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yez(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) -> (forall en,reached(Yh guestFn_op_create2)e Yby en ->Yhyd e ev rec en) ->YaE e ev rec ->Yad e ev ->YZ e -> (forall u2 last2 exn,reached(Yh guestFn_op_create2)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDG _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfYk u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YqP e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yj t=Yj z0)by(rewrite Exit;exact SFw).
destruct(Yhyg en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(Yho e z0 t ev rec SFt Iz).
+assert(SF3:Yj t=Yj last2)by(rewrite SFt;exact SF2).
exact(Yho e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(Yhyf en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yho e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOV post w' e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ytd QGj.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(Yho e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(Yfy6 u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QcN7.
Module QcN8.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import BBCall QpO QBv Qs6 QT QU Qkq QbFX QcN7 QbSQ QmM Qb1 QaF Qap Qft QbD Qj7 Qql QQ Qbc QJ QbK Qab Qaj Qgz QY QN QG QdU QpF Qar.
Import Q2L.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition pair_ready(d:bool) {F}(e:state 64 F)ev rec:=Yez(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ (forall en,reached(YfB d)e Yby en ->Yhyd e ev rec en) /\ (forall u2 last2 exn,reached(YfB d)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem Yi9h {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(Ya2 s(n2w 240)) ->pair_ready false e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgAc s z 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn Yz s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YgA7 s t ev rec(n2w 240)(fun z=>YgAc s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdX s z ev rec/\YjK z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYf _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi9d start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYg _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi9e start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
Theorem Yi9i {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(Ya2 s(n2w 245)) ->pair_ready true e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YgAc s z 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn Yz s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YgA7 s t ev rec(n2w 245)(fun z=>YgAc s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdX s z ev rec/\YjK z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYf _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi9f start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYg _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi9g start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
    End QcN8.
Module QcN9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeO QT Qab QJ Qat QaT.
Import Parameters.
Open Scope N_scope.
Local Abbreviation mark_created:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yep 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:mark_created=Seq created_mark marked_return.
Proof. reflexivity. Qed.
End QcN9.
Module QcNA.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QcLl QcLo QcLm Qap QJ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLu.
End QcNA.
Module QcNB.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QG QmN Qaq QT Qab Qql QbK QaF Q2L.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaH Qbp QaP Qa3 FrameIterationWork BBCopy Qb1 Qap.
Import ListNotations.
Import BBCall.
Import Qdl QYI.
  Import QcMo Qkq Qb1 Qj7.
Import QpF QBv.
Definition Yi9j(d:bool) {F}(e:state 64 F)ev rec:= (d=false ->forall site args,YJ site(strlit "get_account")args ->YcR(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\ (forall en,reached(YfB d)e Yby en ->Yhyd e ev rec en) /\ (forall u2 last2 exn,reached(YfB d)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Definition pair_entries {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev -> (reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(Ya2 s(n2w 240)) ->Yi9j false e ev rec) /\ (reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(Ya2 s(n2w 245)) ->Yi9j true e ev rec).
End QcNB.
Module QcNC.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN QT Qab Q2L.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaH Qbp QaP Qa3 FrameIterationWork BBCopy Qap.
Import ListNotations.
Import BBCall.
Import QYI.
  Import Qkq Qj7.
Import QpF QBv.
Import Qdl.
Definition Yi9k(d:bool) {F}(e:state 64 F)ev rec:= (forall en,reached(YfB d)e Yby en ->Yhyd e ev rec en) /\ (forall u2 last2 exn,reached(YfB d)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End QcNC.
Module QcND.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN QcMR QT Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qpf QaH Qbp QaP Qa3 FrameIterationWork BBCopy Qap.
Import ListNotations.
Import Q0n QIF.
Import QcMS.
Import BBCall QUq QOk.
Import QcMU QcMW QcMY QcMd QXF QSU QbX9 QYI QcMe.
Import QhV.
  Import QBv QcMt.
Import QcMG Qdl.
Import QcLl QcM1 QcLm Q8U.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcND.
Module QcNE.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLv Q8U Qgr QJ QN QmN QcMR QT Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qpf QaH Qbp QaP Qa3 FrameIterationWork BBCopy Qap.
Import ListNotations.
Import Q0n QIF.
Import QcMS.
Import BBCall QUq QOk.
Import QcMU QcMW QcMY QcMd QXF QSU QbX9 QYI QcMe.
Import QhV.
  Import QBv QcMt.
Import QcMG Qdl.
Import QcLl QcM1 QcLm Q8U.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcND QcNA.
End QcNE.
Module QcNF.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import BBCall BBCopy Qdl Qkq QcM1 Q2L QcM2 QcLl QcLm Q8U Q4t Qgr QaF FrameIterationWork Qa3 Qap Qbl Qah Qbp QaP QQ QaH Qac QQH Qai QJ Qab QY QN QG QmN QpF QcNC.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9l ev(en:RunState):=YW1(before_mark gc_m1 Yby)en(strlit "get_account")Yi4O/\ (forall s,reached Yby en gc_col s ->YW1 gc_col s(strlit "increment_nonce")Yi4m) /\ (forall s,reached Yby en Ygg s ->let root:=before_mark gc_m2 Ygg in Yi5Y s ev/\ YW1 root s(strlit "is_account_alive")Yi4O/\ YW1 root s(strlit "account_deployable")deploy_seed).
Definition inputs92(d:bool) (e:RunState)ev rec:= (forall en,reached(YfB d)e Yby en ->Yi9l ev en) /\ (forall u2,reached(YfB d)e YcK u2 ->tail_sites e ev rec u2).
Lemma Yi9m input ctxt s0 k lower(a u e:RunState)ev rec d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached Yz a(YfB d)e ->inputs92 d e ev rec ->Yi9k d e ev rec.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
split.
2:{ intros u2 last2 exn At I Run.
exact(Yi4y input ctxt s0 k lower a u u2 last2 e ev rec exn D U P Site(reached_trans _ _ _ _ _ _ Rd At)Body Low Fr Gap(T u2 At)I Run). }
intros en At.
destruct(G en At)as(Get&Inc&Others).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site R))as Me.
split;[|split].
- intros site f args Name Here;unfold YWW in Name;apply bool_decide_spec in Name;subst f.
exact(Yi4h input ctxt s0 k lower a u en e ev rec gc_m1 Yby site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YNK in Name;apply bool_decide_spec in Name;subst f.
exact(Yi4o input ctxt s0 k lower a u s e ev rec gc_col site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YI7 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(Yi5a s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(Yi5R input ctxt s0 k lower a u s e ev rec gc_m2 Ygg site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(Yi5P input ctxt s0 k lower a u s e ev rec gc_m2 Ygg site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcNF.
Module QcNG.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import BBCall BBCopy Qdl Qgr FrameIterationWork Qa3 Qap Qbp QaP QaH QJ Qab QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcNF.
End QcNG.
Module QcNH.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import BBCall BBCopy Qdl Qgr Qb1 FrameIterationWork Qa3 Qap Qbp QaP QaH QJ Qab QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcNF QZ Qko.
Import QcNG QgA Qbji Qco QaG.
  Lemma Yi9n(s:RunState)ev rec msg bs pl rows n bo arr tx log builder other fence first:Ym3 bs pl rows n bo arr tx log builder other fence first s ->YaE s ev rec ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&Mem)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
destruct(Ygqe s bs pl rows n bo arr tx log builder other fence first ev a b Mem)as(_&_&A&_).
destruct Mem as(_&_&Link&_).
intros hp P;destruct(A hp P)as(q&H&R).
exists q;split;[|exact R].
rewrite<-L,<-H,!Ybx,Link;reflexivity.
Qed.
End QcNH.
Module QcNI.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLv.
Import BBCall BBCopy Qdl Qkq QcLl QcLm Q8U Qgr FrameIterationWork Qa3 Qap Qbl Qbp QaP QaH QJ Qab QN QmN QpF.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcNF.
Import QcNG.
Import QcNH QwB.
Definition Yi9o(d:bool)(e:RunState):= (forall en,reached(YfB d)e Yby en ->forall s,reached Yby en gc_col s ->YW1 gc_col s(strlit "increment_nonce")Yi4l) /\ (forall u2,reached(YfB d)e YcK u2 ->YW1(before_mark Yp8 YcK)u2(strlit "increment_nonce")Yi4l/\ forall w last ex,tail_active u2 ->reached YcK u2 YhP w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi5D w).
End QcNI.
Module QcNJ.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcA Qji QT Qkq Q2L QcLl QcLo QcLm QwB QaF Qap Qbl Qah Qj7 Qs4 QQ Qac Qai QJ QY QN SiteTracker QG.
Import QaM Qab QaB Q8U Qic.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yp8 YcK).
Lemma Yi9p input ctxt s0 k lower(a u h last o:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YcK h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YW1 prefix h(strlit "increment_nonce")Yi4m ->qbb o ev rec h ->evaluate(YcK,h)=(Some(panSem.Return v),last) ->exists w mid,reached YcK h YhP w/\qbb o ev rec w/\ evaluate(YhP,w)=(None,mid) /\Yj last=Yj mid.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(W:YhyZ o ev rec prefix h YPf).
{ intros site f args Name Here;unfold YPf,YNK in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4x input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi4s input ctxt s0 k lower a u h o ev rec Yp8 YcK site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(Yhh _ _ _ _ sc_cut _ _ _ _ _(reached_root YcK h)Run)as(w&lst&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhya h pre o ev rec _ None YPf tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(YqP o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(YaG YhP _ _ _ _ eq_refl Bind)as(m&Sc&Ret).
exists w,m;exact(conj(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(conj Iw(conj Sc(eq_trans Exit(Ykz _ _ _ _ Ret))))).
Qed.
End QcNJ.
Module Qrc.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLv.
Import QgA QbSb Qgd BBCall BBCopy QpO Qnp Qdl QcE QZ Qkq QcMD QcMv QcMH QcMx QcN5 QcN2 QcN6 QcN8 QcMu Q75 Q7K Q4t Qgr Qaw Qb1 Qan QaF Qcm FrameIterationWork Qa3 Qap QbS Qam Qah QaI Qcj Qzs Qf8 QbFL QbFM QcB QrE Qql Qbp QaP QQ QaH QkJ Qac Qai Qay QJ Qab Qaj QY QN QDh QG Qao QmN QqY QpF QcNF QcNH QcNI.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9q(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->Yi9o d e.
Import QqY.
Theorem Yi9r input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yi9q start lower ->Yi7D start lower(fun v=>v=240 \/v=245) (YgAc).
Proof.
intros D start U P AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9n a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Ready:forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->reached QG.entry_call start(YfB d)e ->Yj e=Yj a ->pair_ready d e ev rec).
{ intros d e Op Handler Root Ea.
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi9A input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
split;[exact Prefix|].
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(YfB d)e Yby en ->reached Yby en Ygg w ->Yi5Y w ev/\Yi5b w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi97 input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y9a a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(YfB d)e Yby en ->reached Yby en branch t -> (branch=gc_col \/branch=YcK) ->Yi9T t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi9b input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi9c w s ev(path_mapped _ _ _ _ Men Rw) (proj2(Reads en w AtG Rw))RunW). }
apply(Yi9m input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler).
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit) (Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi5f w ev Mw Seed)|]].
exact(Yi6D input ctxt s0 k lower a u w ev D U P Site(reached_trans _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi9N d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH) (Nonce en h YcK AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi5I input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
destruct Eop as[E|E].
- assert(Fa:eval a Yar=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi9h start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>Ready false e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yar=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi9i start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>Ready true e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.
Theorem Yi9s input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yi9q start lower ->YgAi start lower ->YgAY start lower.
Proof.
intros D start U P AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(Yg5y start x y u pc Bx Run Ey P2).
exact(Yi9r input ctxt s0 k lower D U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz).
Qed.
End Qrc.
Module QJj.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbN Qav QN QT QWx Qbs.
Import string.
Import Qyi Qkq QwB Qji QhI QTd.
Import ListNotations.
Definition start_mark(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "start_child")|_=>false end.
Definition Yi9t f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";
"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";
"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";
"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Example start_excluded:forallb(YaD start_mark Yi9t)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Inductive start_spine:prog 64->Prop:= |start_here:start_spine YYG|start_dec k sh e b:start_spine b ->start_spine(Dec k sh e b) |start_seq a b:Yp8(Seq a b)=false ->excludes_site start_mark Yi9t a=true ->start_spine b ->start_spine(Seq a b) |start_bind k sh f args b:Yi9t f=true ->start_spine b ->start_spine(DecCall k sh f args b).
Example start_spine_checked:start_spine YcK.
Proof.
repeat first[apply start_here|apply start_dec|apply start_seq;[reflexivity|vm_compute;reflexivity|]|apply start_bind;[vm_compute;reflexivity|]].
Qed.
Lemma Yi9u {F} s f args b ls rt w:code s=Yi ->QJ.entry_call s f args b ls rt ->Yi9t f=true ->reached b(set_locals ls(dec_clock s))YhP(w:state 64 F) ->False.
Proof.
intros C Ent A R.
pose proof(YeI start_mark Yi9t start_excluded _ _ _ _ _ _ C Ent A)as No.
pose proof(YaR start_mark Yi9t start_excluded b(set_locals ls(dec_clock s))_ _ C No R)as Bad.
change(true=false)in Bad;discriminate Bad.
Qed.
Lemma Yi9v {F} p(s w:state 64 F):start_spine p ->code s=Yi ->reached p s YhP w ->caller_path Yp8 YYG w p s.
Proof.
intros Sp;revert s;induction Sp;intros s C Reach;destruct(Ya3 _ _ _ _ Reach)as[(Bad&_)|(q&u&Edge&Tail)];try discriminate Bad;pose proof(YfE _ _ _ _ C Edge)as Cu.
- unfold YYG in Edge;inversion Edge;subst.
+destruct(Ya3 _ _ _ _ Tail)as[(_& ->)|(b&v&Enter&Next)];[apply at_mark;reflexivity|].
unfold YhP in Enter;inversion Enter;subst;exfalso.
eapply Yi9u;[exact C|eassumption|vm_compute;reflexivity|exact Next].
+destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(b&v&Enter&Next)];[discriminate Bad|inversion Enter].
- inversion Edge;subst;eapply after_dec;[reflexivity|eassumption|reflexivity|eapply IHSp;eassumption].
- inversion Edge;subst.
+pose proof(YaR start_mark Yi9t start_excluded _ _ _ _ Cu H0 Tail)as Bad.
change(true=false)in Bad;discriminate Bad.
+eapply Yxi;[exact H|eassumption|eapply IHSp;eassumption].
- inversion Edge;subst.
+exfalso;eapply Yi9u;[exact C|eassumption|exact H|exact Tail].
+eapply after_bind;first[reflexivity|eassumption|eapply IHSp;eassumption].
Qed.
Example begin_excluded:forallb(YaD Yp8 Yi9t)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example begin_spine:checked_spine Yp8 Yi9t YcK=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi9w {F}(s w t:state 64 F):code s=Yi ->reached YcK s YhP w ->reached YcK s YYG t ->w=t.
Proof.
intros C At Other.
exact(YcdA Yp8 Yi9t begin_excluded YcK s w t YYG begin_spine C eq_refl(cut_path_reaches _ _ _ _ _(Yi9v _ _ _ start_spine_checked C At))Other).
Qed.
Lemma Yi9x {F}(s w last:state 64 F)ex:code s=Yi ->reached YcK s YhP w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->exists t,evaluate(YcK,s)=(Some(Exception(strlit "EvmErr")ex),t).
Proof.
intros C At Run.
assert(B:evaluate(YYG,w)=(Some(Exception(strlit "EvmErr")ex),last)).
{ unfold YYG;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run;reflexivity. }
destruct(Ykq _ _ _ _ _(Yi9v _ _ _ start_spine_checked C At)_ _ B)as(t&Done&_).
now exists t.
Qed.
End QJj.
Module QHw.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QFf QfZ Qyi QFY QyV Qdl QU Qkq Qan Qaa Qap QaG Qtt QCw QQ Qw7 QJ QN Qc5 Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition Yi9y(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca sender,YH ev/\YF s ev/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")sender/\Ycp bs tx msg fence first s sender/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca.
Lemma Yi9z(s t:S)ev:Yi9y s ev ->gas_step s t ev ->YYV s t ->Yi9y t ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Yi62 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCl s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ymd bs tx msg fence first s t sender Pass Key) (conj _(conj Floor(conj _(YTV s t bs tx msg fence first ca Pass Created))))))))).
- unfold YF;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Yq1 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
Lemma YiA0(s t:S)ev r:mapped s ->YF s ev ->YrA r ->evaluate(YcK,s)=(r,t) ->exists u last,reached YcK s(YHT false)u/\gas_step s u ev/\YYV s u/\ evaluate(YHT false,u)=(r,last).
Proof.
intros M A F Run.
set(slot:=match YcK with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcK with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YHT false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YHT false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached YcK s(Seq store(YHT false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:YgZV ev store)by(apply YgZY;vm_compute;reflexivity).
assert(L:YYV s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u&Write&Tail)|(Bad&Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step&Loc).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(Tail)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0& ->)|(v0& ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0& ->)|(v0& ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End QHw.
Module QHr.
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
Import Parameters SourceSemantics.
Import extra.
Import QbZl QfZ QQ0 Qbfe Qvv Qbg4 QbZZ QbfU Qdl QD8 QbZ QeA QT QDz QU QcLe Qan QaF Qah Qtt QQ QbF Qac Qai QJ Qab Qaj QY QN Qc5 QG Qau Qby Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiA1 input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycp bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ Ycb en t bs tx msg fence first/\ (forall a,YD msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YM0 input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Ynu tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgT2 en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&Msg).
pose proof(YgTP en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as Step.
exact(conj(conj New(conj Index(conj Floor All)))(conj(fun X H=>proj1(proj2 Step X H))Msg)).
- destruct(Yggt en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&Keep&High&Msg).
exact(conj(conj New(conj Index(conj Floor All)))(conj Keep Msg)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem YiA2 input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall a,YD msg 176 a ->memory t a=memory s a) /\ Tables t/\Ycb s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ycb s z bs tx msg fence first/\ (forall a,YD msg 176 a ->memory z a=memory s a)).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycb g z bs tx msg fence first/\ (forall a,YD msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YP6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZU input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- split;[|intros a C;rewrite(Words a C),(f_equal memory E:memory g=memory s);reflexivity].
exact(Yfr s g z _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yv4 z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YiA1 input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as(Final&Keep&Wlast).
split.
{ intros a C;rewrite(f_equal memory End:memory t=memory last),(Wlast a C).
rewrite(table_older_words _ _ _ _ Frame a);[exact(Wz a C)|].
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yn in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
unfold YD in C;lia. }
split;[exact(Yd0 last t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx End)(f_equal memaddrs End)(f_equal be End)Final)|].
refine(Yfr s z t _ _ _ _ _ Rz _).
refine(Yfr z u t _ _ _ _ _(fun X H=>proj1(Yv4 z u _ _ _ _ _ hp top Frame X H))_).
exact(Yfr u last t _ _ _ _ _ Keep(Ya0 last t _ _ _ _ _ End)).
Qed.
Theorem YiA3 input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Ycb s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
exact(proj2(YiA2 input ctxt initial k d s t ca lower bs pl rows n bo arr tx log builder msg fence first ret D Root Rd U P M I Addr K J Floor Call Time)).
Qed.
End QHr.
Module QcNK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ QHY Qyi QIU QGM QyV QZ QU Qkq QcLv QJj QwB Qb1 Qan Qap Qbk QaG QQ Qac QJ QY Qnc QN Qc5 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiA4(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex:mapped s ->reached YcK s YhP w ->reached YcK s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(Some(Exception(strlit "EvmErr")ex),stop) ->YH ev ->YaE s ev rec ->Y2W s a ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Yci a bs tx msg fence first ca ->Yi5D w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New.
assert(Flow:YrA(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yggi a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygh8 x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9w s w site(proj1 M)Sc Site)as ->.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
refine(conj(YghC a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To _))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(Yca a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yji a site bs tx msg fence first owns R(YbH _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End QcNK.
Module QcNL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ QHY Qyi QIU QGM QyV QZ QU Qkq QcLv QJj QwB Qb1 Qan Qap Qbk QaG QQ Qac QJ QY Qnc QN Qc5 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbZ Qdl.
Definition YiA5(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca sender sp fp,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yl s m 32=panSem.Word ca/\Yci s bs tx msg fence first ca/\ Yl s m 16=panSem.Word sender/\Ycp bs tx msg fence first s sender/\ Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).
Definition YiA6(s w:S):=YiA5 w/\exists a,reached YcK s(nonce_tail false)a/\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr").
Theorem YiA7(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:mapped s ->reached YcK s YhP w ->reached YcK s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(Some(panSem.Return v),stop) ->YH ev ->YaE s ev rec ->Y2W s a ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Yci a bs tx msg fence first ca ->Ycp bs tx msg fence first a sender ->YiA6 s w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New Read.
assert(Flow:YrA(Some(panSem.Return v)))by(left;now exists v).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yggi a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygh8 x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9w s w site(proj1 M)Sc Site)as ->.
split.
2:{ exists a;split;[exact Path|rewrite Gl,FLOOKUP_UPDATE;reflexivity]. }
assert(Keep:Ycb a site bs tx msg fence first).
{ intros owns R.
refine(Yji a site bs tx msg fence first owns R(YbH _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
refine(conj(YghC a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To(conj(Yca a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yca a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QfZ Qvv Qyi QyV Qdl QbZ QeA QU Qkq QHw QC1 QcLv QAn QHr QcNK QJj QwB Qb1 QaF Qah QQ QbF Qac Qai QJ QY QN Qkc QG.
Import ListNotations.
Theorem YiA8 input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YcK s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->Yi9y s ev ->YaE s ev rec ->reached YcK s YhP w ->evaluate(YcK,s)=(Some(panSem.Return v),last) ->YiA6 s w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(Flow:YrA(Some(panSem.Return v)))by(left;now exists v).
destruct(YiA0 s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi9z s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YggR x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ym7 x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycp bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya0 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(YiA3 input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(Ym7 fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yca en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(YiA7 s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(Yft s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi4i en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yca fin after _ _ _ _ _ _(Ya0 fin after _ _ _ _ _ Out) (Yca en fin _ _ _ _ _ _ Keep R)).
Qed.
End QcNL.
Module QcNM.
Import Base.
Import words.
Import panSem.
Import QaD QZ QlN Qaa QcF Qbh QaJ QWB Qau Qat QaT Qae Qkg Qa0 Qfu.
Import Qbd6 QdB QbO.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YiA9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop rec:Yak s bs pl rows n bo arr tx log builder msg fence first ->window_output s t hp stop bs rec ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec).
Proof.
intros Tables[Ptr Stop Al(Span&Limit)G Domain Byte Keep High]Floor Rows.
assert(Owned:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&Before&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ apply(Yic s t tx Floor);intros spec Member;exact(RecordCell _(transaction_field_fits spec Member)). }
intros spec Member;destruct(Rows spec Member)as(cap&row&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first spec(Yo row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Yba s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(YrR t hp stop row Span).
apply(Yfc s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents Low Wide b len Seg)as(Min&Len&Top).
specialize(Apart _ _ b len Owned Seg).
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YD in Cell;apply Keep;lia.
Qed.
End QcNM.
Module QcNN.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbd5 Qbd6 QT Qan Qah QQ Qac Qai QJ QN QG Qb48 Qae.
Import Qbd7 QcLy QbdB Qbcw QbA7 QsA QY Qab Qap QU QbF QgY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Import QcMy Qf8 Qbd2 Qbcz Qdl QrE Qnu QaG Qw7.
Import Qbff Qbfg Qc5 Qaj QcNM.
Theorem YiAA input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfp s bs 72 20 key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Look Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(Yd0 s t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycu s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf4f x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoZ s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yd0 s x _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ex)(f_equal memaddrs Ex)(f_equal be Ex)Ix)as Ixx.
destruct(Yggv x y bs pl rows n bo arr tx log builder msg fence first key r Mx Ixx Kx(fun hp row=>Yggw x bs 72 20 key hp row Bx)Mark)as(Iy&_).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi5L input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yx7 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Yx7;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgaH input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yd0 y a _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea)Iy)as(Layout&Ind&Fields&Links).
pose proof(YiA9 a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Layout Out Fields Links)as(Tf&Tl).
pose proof(Yga0 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfg s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Look))as Ly.
destruct(Yi9O a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(Yfg y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Ly))as((Rb&_&Ib) &_).
exact(Yd0 b t bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Et)(f_equal memaddrs Et)(f_equal be Et)(conj Rb(conj Ib(conj Tf Tl)))).
Qed.
End QcNN.
Module QcNO.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QU Qap QP6 Qah QQ QbF Qac Qai Qaf QJ Qab Qnu QY QN QG QaT.
Import SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLl QcLz QcM0 Qbcw Qfv QbF QY Qnu Qan QU QcNN QQ0 Qc5 Qaj.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Import QcMz QcMJ Qf8 QfZ Qdl Qbae QbZ QP6 QaG QrE Qba.
Theorem YiAB input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix Tables.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yca en e bs tx msg fence first target(Ya0 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6k input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(Yfg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfg mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YVb mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(Yua e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YK9 e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(YZU input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(Yd0 en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)eq_refl CeKey Sponge Get ltac:(lia))as(Mid&_).
pose proof(YiAA input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YoZ mid x _ _ _ _ eq_refl Bk)Ixx(Yd0 mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Mid))as Final.
exact(Yd0 last z _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)Final).
Qed.
End QcNO.
Module QcNP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbt QWa Qbgd Qdl QT QcMJ QcMr QcMs Q4t Qan Qaa Qap QaG QQ QbF Qac Qw7 QSU QWL QJ Qab QN Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU Qmv QbeX QfZ Q75.
Import QcN1 SiteTracker QFf QFY QcLm QcLl.
Import Qtt Qby Qc5 QD8 Qad Qae.
Definition YiAC(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,YH ev/\YF s ev/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")addr/\Ycp bs tx msg fence first s addr/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.
Lemma YiAD(s:S)hit:mapped s ->YiAC s ->YW1(nonce_part hit)s(strlit "increment_nonce")Yi4l.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0&J&Floor)site args x p ls rt Here Route Enter.
destruct(Yi9S s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
set(c:=set_locals ls(dec_clock x)).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
assert(F:table_heap_frame s c hp hp).
{ constructor.
- exact Ptr.
- change(Yn x hp);unfold Yn;rewrite G;exact Ptr.
- exact Align.
- split;[apply N.le_refl|exact Lim].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))G).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))G).
- exact D.
- exact B.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia. }
destruct Ix as(R&Reads&Fields&Links).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
refine(conj(Yq1 s c bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links F) (conj Addr(conj _(conj _ Floor)))).
- destruct Key0 as[Sep|Created];[now left|right].
exact(Yca s c _ _ _ _ _ _(fun X H=>proj1(Yv4 s c _ _ _ _ _ hp hp F X H))Created).
- change(FLOOKUP(globals x)(strlit "journal")=Some(ValWord log));rewrite G;exact J.
Qed.
End QcNP.
Module QcNQ.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbt QFf QSI QfZ QFY QbZ QT QU Q75 Qaa QaG QrE QQ Qw7 QWL Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcN0 QcN2 Qdl Qba Qan Qf8 Qap.
Import QcNO QcNP Qc5 Qtt Qby Qae Qad.
Definition YiAE(d s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,w2n YG<=w2n bs/\Yd5 s bs pl rows n bo arr tx log builder msg fence first/\ Yci s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yaj bs tx/\YH ev/\YF s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycp bs tx msg fence first s sender/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).
Lemma YiAF input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiAE d s ->QJ.entry_call s(strlit "account_deployable")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->YiAC(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya0 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi9R input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(YiAB input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yd0 s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yd0 z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)Floor)))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymd bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya0 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.
Lemma YiAG(d s t:S)ev:YiAE d s ->YF s ev ->gas_step s t ev ->YYV s t ->YiAE d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi62 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCl s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YTV s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ymd bs tx msg fence first s t sender Pass Key).
+pose proof(proj1 I)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct I as(R&Reads&Fields&Links).
refine(Yq1 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
End QcNQ.
Module QcNR.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbf QfZ QbZ QT QU Qan Qah Qf8 QrE QQ QbF Qbc Qac Qai QJ Qab QY QN QG Qaz QcLj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import alignment.
Import Qbfg Qc5 QcNQ Qaj QSI QcLx QcLj SiteTracker Qbt Qdl QaG QrE Qap.
Theorem YiAH input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first key ->Ya en(strlit "addr")key ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka Tables.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yj z=Yj last)by(rewrite<-Out;reflexivity).
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
pose proof(reached_trans _ _ _ _ _ _ At0 At)as Site.
pose proof(Yfg en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca en x bs tx msg fence first key(Ya0 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlJ x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
destruct(Yggx input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first key D Site U P ltac:(lia) (Yd0 en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)Floor Arg Tx Bl B)as(Post&_).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
exact(Yd0 last z _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Ez)(f_equal memaddrs Ez)(f_equal be Ez) (Yd0 y last _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte Post)).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiAI input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiAE d s ->QJ.entry_call s(strlit "is_account_alive")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->YiAE d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi5K input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yca z q bs tx msg fence first ca(Ya0 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Yi4b en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymd bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya0 z q _ _ _ _ _ eq_refl X(Pass X(Ya0 s en _ _ _ _ _ eq_refl X R))).
- refine(Yd0 z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(YiAH input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ eq_refl)Created)Addr(Yd0 s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
End QcNR.
Module QcNS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFf QSI QFY Q75 QQ Qbc Qkm QjJ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Import Qbcb QcMw Qkq QJ QY Qb3w QaM QcN4 QcN2 QcN3 QaF QG QbF Qai Qac QcN5 QcNR QcNQ QcNP Qvv QeA.
Theorem YiAJ input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcK) -> (forall w s,reached Yby en Ygg w ->evaluate(YsG,w)=(None,s) ->YiAE a s) ->YiAC t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi9M en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYy,YgZ2 in E,Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye4I _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiAI input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9a ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiAG a q x ev Post Active Gas Names)as X.
unfold YIm in PathX,Reach.
destruct(Ye4I _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3w.YUE _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiAF input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcNS.
Module Qrd.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLv Q8U.
Import BBCopy QpO Qdl QcE QZ Qkq QcNP QwB Qgr Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam Qf8 Qbp QaP QQ QaH QkJ Qac Qay QJ Qab QY QN QDh QG Qao QmN QpF Qrc.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition YiAK(d:bool)(e:RunState):= (forall en,reached(YfB d)e Yby en ->forall s,reached Yby en gc_col s ->YiAC s) /\ (forall u2,reached(YfB d)e YcK u2 ->YiAC u2/\ forall w last ex,tail_active u2 ->reached YcK u2 YhP w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi5D w).
Definition YiAL(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YiAK d e.
Lemma YiAM start lower:mapped start ->YiAL start lower ->Yi9q start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(YiAD s true(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(YiAD h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
End Qrd.
Module Qrg.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLv Q8U.
Import BBCopy QpO QSI Qdl QcE QZ Qkq QcNQ QcNS QcNP QcMx QwB Qgr Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam Qf8 Qbp QaP QQ QaH QkJ Qac Qai Qay QJ Qab QY QN QDh QG Qao QmN QpF Qrd.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition YiAN(a:RunState)(d:bool)(e:RunState):= (forall en,reached(YfB d)e Yby en ->forall w s,reached Yby en Ygg w ->evaluate(YsG,w)=(None,s) ->YiAE a s) /\ (forall u2,reached(YfB d)e YcK u2 ->forall w last ex,tail_active u2 ->reached YcK u2 YhP w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi5D w).
Definition YiAO(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YiAN a d e.
Lemma YiAP input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YiAO start lower ->YiAL start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(YfB d)e Yby en ->reached Yby en branch t ->(branch=gc_col \/branch=YcK) ->YiAC t).
{ intros en branch t V R Arms.
exact(YiAJ input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi9N d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
End Qrg.
Module QcNT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QSI QfZ QZ QlN QT QU Q7n Qko Qaa Qap Qf8 QrE QQ Qbr Qab Qaj QcF QDU Qs2 Qbh QaJ QN Qau Qc5 Qat QsA QaT Qae QdB QbE Qkg Qa0 Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma YiAQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->(forall spec,List.In spec tx_rows ->Ygp s tx spec) ->Yl s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\ Yb7 t tx/\(forall spec,List.In spec tx_rows ->Ygp t tx spec).
Proof.
intros Tables Order Links Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yl s msg 152=Word(Yo r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfV _ _)Away base len Own));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yl;apply(W _ _ _ L Le End(proj1(YfV _ _)Away _ _ Own)).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YOh s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(Yic s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->Ygp s tx spec ->Ygp t tx spec).
{ intros spec Member(cap&q&P&Slot&Row).
unfold Yn in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(YrR t hp stop q(proj1 Span)).
apply(Yfc s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybv s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yo r<>Yo q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yo(old++fresh))(map Yo siblings)(Yo r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfV _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
intros spec I;exact(Keep spec I(Links spec I)).
Qed.
Theorem YiAR {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YsG,s)=(None,t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Tables Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
destruct(Y9O s t ev(Yo r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yo r))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yh6 s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
destruct(Yd0 s en _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Entry)(f_equal memaddrs Entry)(f_equal be Entry)Tables)as(_&_&TF&Links).
destruct(YiAQ en fin bs pl rows n bo arr tx log builder msg fence first(Yo r)ca(n2w 1)rv Rm TF Links SlotE Me Tab Key V SetCall)as(_&_&Tfin&Lfin).
destruct(YZV s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run)as(_&_&It&_).
destruct(Yfg t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)as(Rf&_&Read).
exact(Yd0 fin t bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Exit)(f_equal memaddrs Exit)(f_equal be Exit)(conj Rf(conj Read(conj Tfin Lfin)))).
Qed.
End QcNT.
Module QcNU.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QSI QfZ QZ QT QU QcLl Q7n Q4t Qko Qan Qco Qap QaG Qf8 Qsl QQ Qbr Qkm QJ Qab Qbv QjJ QN SiteTracker.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qba Qdl Q75 QcN3 QFc QcNT QcNQ Qc5.
Definition YiAS(a s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 168=Yl s msg 152/\YjZ s msg 152/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca/\ Yd5 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yaj bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycp bs tx msg fence first s sender/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Lemma YiAT(a s t:S)ev:mapped s ->YiAS a s ev ->evaluate(YsG,s)=(None,t) ->YiAE a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(YZV s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Y9O s t ev(load_table(memory s)ev 168)ca M K Ev(conj(Ycr s ev 168 M Fr ltac:(lia)eq_refl)(Ybx s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
pose proof(YiAR s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(conj(Ymd bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YXd en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YXd en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcNU.
Module Qrb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLv Q8U.
Import BBCopy QpO QSI Qdl QcE QZ Qkq QwB Qgr Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam Qf8 Qbp QaP QQ QaH QkJ Qac Qay QJ Qab QY QN QDh QG Qao QmN QpF Qrd.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import Qrg QcNU.
Definition YiAU(a:RunState)(d:bool)(e:RunState):= (forall en,reached(YfB d)e Yby en ->forall w,reached Yby en Ygg w ->exists child,YiAS a w child) /\ (forall u2,reached(YfB d)e YcK u2 ->forall w last ex,tail_active u2 ->reached YcK u2 YhP w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi5D w).
Definition YiAV(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YiAU a d e.
Lemma YiAW start lower:mapped start ->YiAV start lower ->YiAO start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child&Ready).
exact(YiAT a w s child(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V R))Ready Warm).
Qed.
End Qrb.
Module Q0f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbt QWa Qbgd Qdl QbZ QkC QZ QT Qkq QcMJ QcMr QcMs Q4t Qan QaF Qaa QbQ Qap QaG Qf8 QrE QQ QbF Qba Qac Qw7 QSU QQH QWL Qai QJ Qab QY QN QG Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QP6 Qmv QbeX QcMH QfZ Q75 Qko QcNU QC0 QQ0 Qc5 Qtt Qby Qae Qaj.
Definition YJh(a h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,YH ev/\YF h ev/\empty_word h/\ Yd5 h bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first h ev/\ w2n YG<=w2n bs/\Yaj bs tx/\ FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\ Yl h ev 168=Yl h msg 152/\ Ybu h bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Theorem YiAX input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YJh a h ev bs tx msg fence first ->reached Yby h Ygg w ->Yi5Y w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->YiAS a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YH4 true x tx addr).
{ destruct(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo x bs tx addr(proj2(proj2 Ix))(Yi6E x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfg x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycp bs tx msg fence first c addr).
{ refine(Ymd bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya0 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi6k input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfg z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yl w ev 168=Yl w msg 152).
{ split;[exact(Yi5Z w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjZ w msg 152).
{ apply(Y9a z w msg Frame);apply Linked;apply(Y9a x c msg eq_refl).
refine(Yi6S h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yua c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi92 Yi94 warming_closed Yby warming_spine h w Ygg(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(Yek7(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yca z w bs tx msg fence first ca(Ya0 z w _ _ _ _ _ Frame) (Yca c z bs tx msg fence first ca Move(Yca x c bs tx msg fence first ca(Ya0 x c _ _ _ _ _ eq_refl) (YTV h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YK9 c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymd bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya0 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yn x hp);unfold Yn;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Yq1 h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yd0 z w _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi4R input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YZU input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yl(Yj w)ev 168=Yl(Yj w)msg 152);rewrite Frame.
change(Yl z ev 168=Yl z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yl z ev 168=Yl x msg 152).
assert(MsgX:Yl x msg 152=Yl h msg 152).
{ unfold Yl;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yl x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YKL input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yl;apply Keep;intros i In E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
End Q0f.
Module QcNV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv QT QcMG Qkq QcMQ QU QfZ QbdE QcMq Qkc Q7K QZ Qab Q8V QcMt QcMK QcMu QcMP Qan QaF Qap QcB Q6b Qql QQ Qba QQH Qai QJ QbK Qaj QY QN QG QpF QcMH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Q0f QdB Qkg Qa0.
Lemma YiAY input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall en,reached(YfB d)e Yby en ->Yb7 en tx/\ forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yez(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\ forall en,reached(YfB d)e Yby en ->Yi99 en/\ (Yl e ev 168=Yl e msg 152 ->YJh a en ev bs tx msg fence first) /\ Yi6Q e en msg/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi98 start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi4Q input ctxt s0 k lower a u e e ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi6P start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YVN d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi75 e ev rec bs pl rows n bo arr tx log msg fence first builder start d early C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi76 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yx HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi6m ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y9a pre en msg Frame(Links H))|]. refine(Yi8y e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F&L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal). }
change(Yl(Yj en)ev 168=Yl(Yj en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcNV.
Module QcNW.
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
Import alist.
Import extra.
Import Qbdc QBv Qbv3 QTg QbdJ QbdI QbdE QO8 QBV QZ QT QcME QcMF QcMM QcMK QcMN Qli Qan Qap QcB Q6b Qql QAB QQ Qfx Qac Qw7 Qaq QJ QbK Qaj QN Qaa Qwr QcMO QG Qae Qad QcMH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcMP QcNM Qbd6 Qc5 Qdu Qtt Qby QWL.
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Definition YiAZ builder(x:S):=rjbL e ev rec x/\(Yi6l ev bs pl rows n bo arr tx log msg fence first builder x/\ Yl x ev 168=Yl e ev 168/\Yl x msg 152=Yl e msg 152/\Yi6Q e x msg) /\ Ybu x bs pl rows n bo arr tx log builder msg fence first.
Lemma YiAa builder(x z:S):YiAZ builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yl z ev 168=Yl x ev 168 ->YiAZ builder z.
Proof.
intros(Ix&L&R&Reads&Fields&Links)Iz C W.
pose proof(Yi72 e ev rec bs pl rows n bo arr tx log msg fence first builder x z(conj Ix L)Iz C W)as Post.
refine(conj Iz(conj(proj2 Post)_)).
pose proof R as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct C as((D&B&G&Keep) &_).
refine(Yq1 x z bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr| |exact Align|lia| | |exact D|exact B|].
- unfold Yn;rewrite G by(unfold Ynv;cbn[List.map List.In];tauto);exact Ptr.
- apply G;unfold Ynv;cbn[List.map List.In];tauto.
- apply G;unfold Ynv;cbn[List.map List.In];tauto.
- intros a Lo;apply Keep;left;change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Lemma YiAb builder second early:mapped e ->Yb5 e YcZ YcY YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y3T(creation_cut early second)e(YiAZ builder).
Proof.
intros M Layout Floor Fe Gap.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as(Ix& (Live&A&B0&Link) &R&Reads&Fields&Links).
assert(Window:window_output x z hp(Yac hp size)bs(n2w scratchStart)).
{ destruct Out as[Old New Al Span Glob Dom Byte Keep High].
constructor;try assumption.
- intros name In;apply Glob;unfold Yga8 in In;cbn[List.map List.In]in In.
repeat destruct In as[<-|In];try discriminate;contradiction.
- intros q Lo End;apply Keep;lia.
}
destruct(YiA9 x z bs pl rows n bo arr tx log builder msg fence first hp _ _ R Window Fields Links)as(Tf&Tl).
pose proof(Yi6o ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Final.
refine(conj(Yi6t x z e ev rec hp _ Fe Gap Out Ix) (conj(conj Final _) (conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj Tf Tl))))).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Ydo x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi6o ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi6S x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yl.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&Roof&_).
change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW e en second _ M Layout(YgaX early second e en f args Visit))as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygaj x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem YiAc builder(start:S) (second early:bool):panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yb5 e YcZ YcY YG -> (second=false ->forall site args,YJ site(strlit "get_account")args ->YcR(creation_prefix second)e(YiAZ builder)site(strlit "get_account")args) ->Yez(creation_cut early second)e(YiAZ builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(YiAb builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=YiAZ builder).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B I;apply(YiAa builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YNf x z ev E D B)|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]).
assert(CheckCut:Yjk(sender_pair second 2)(effect_function(Yi6v second)5)(creation_cut early second)=true)by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yjk(sender_pair second depth)(effect_function(Yi6v second)5)q=true ->Yez(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YCA(creation_cut early second)e Q T _(Yqm _ _ Q T(Yi6v second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi73 e early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi73 e early second site x _ _ At Here)as(orig&Ro&Co).
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(YiAa builder x z(conj Ix Len) (YHO start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi71 start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi6J start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhCV in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(YiAa builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi70 ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(YiAa builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6z ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi6w _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcNW.
Module QcNX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv Qdl QT QcMG QcMJ QcMK QcML QcMP QoG Qan QaF Qap Q6b Qsl QQ Qba Qac Qai Qaq QJ QbK QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcMQ QcNW Qc5 QQ0 QC0.
Lemma YiAd input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YJ site(strlit "get_account")args ->YcR(creation_prefix false)e(YiAZ e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(Ix&Live&Tables)Enter Body Fl.
pose proof(Yi76 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(conj Ix Live)Enter Body Fl)as(Iz&Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ysk a u e x z YjM(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6p start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yd0 x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(Yi4R input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(YZU input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Tc Addr Created Floor Body Time)).
Qed.
End QcNX.
Module QcNY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBv QT QcMG Qkq QcMQ QbdE QcMq Q7K Qab Q8V QcMt QcMK QcMu QcMP Qan QaF Qap QcB QQ Qba Qai QJ Qaj QY QN QG QpF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Q0f QdB Qkg Qa0 QcNW QcNX Qc5.
Lemma YiAe input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yb7 e tx -> (forall spec,List.In spec tx_rows ->Ygp e tx spec) ->forall en,reached(YfB d)e Yby en ->Yb7 en tx/\ forall spec,List.In spec tx_rows ->Ygp en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(YVN d e en(proj1 M)At)as(pre&Run&Frame).
pose proof(proj1(proj2 Seed))as(Ix&_).
assert(Initial:YiAZ e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))). }
assert(Post:YiAZ e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(YiAc e ev rec bs pl rows n bo arr tx log msg fence first builder start d false C Root M Floor Fr Gap Scratch _ e None pre(reached_root _ _)Initial Run Logic.I).
intros ->site args Here.
exact(YiAd input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
exact(proj2(proj2(Yd0 pre en bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End QcNY.
Module QcNZ.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbt Qlu Qbcb QSI QfZ Qvv QFY Qdl QbZ QeA QT QU Qkq QHw QcN0 QcNR QcNO QcNQ QcMw QcN5 Qb3w QaF QrE QQ QbF Qbc Qac Qai QJ QY QN Qc5 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import extra.
Import ListNotations.
Lemma YiAf input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiAE d s ->QJ.entry_call s(strlit "account_deployable")QSI.YnJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->exists child,Yi9y(set_var(strlit "deployable")val(set_locals(locals s)z))child.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya0 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi9R input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(YiAB input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created) (Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yd0 s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qlu.Yfz s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya0 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yd0 z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YTV s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ymd bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Theorem YiAg input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcK) -> (forall w s,reached Yby en Ygg w ->evaluate(YsG,w)=(None,s) ->YiAE a s) ->exists child,Yi9y t child.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi9M en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYy,YgZ2 in E,Path.
destruct(Qb3w.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye4I _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiAI input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi9a ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiAG a q x ev Post Active Gas Names)as X.
unfold YIm in PathX,Reach.
destruct(Ye4I _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3w.YUE _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiAf input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcNZ.
Module QcNa.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QfZ Qvv Qyi QyV Qdl QbZ QeA QU Qkq QHw QC1 QcLv QAn QHr QcNK QJj QwB Qb1 QaF Qah QQ QbF Qac Qai QJ QY QN Qkc QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YiAh input ctxt s0 k lower(d u s w last:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YcK s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->Yi9y s ev ->YaE s ev rec ->reached YcK s YhP w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi5D w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Fault.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
destruct(Yi9x s w last ex(proj1 M)Sc Fault)as(t&Run).
assert(Flow:YrA(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
destruct(YiA0 s t ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi9z s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YggR x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ym7 x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycp bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya0 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(YiA3 input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(Ym7 fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yca en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(YiA4 s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka).
- destruct(Yft s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi4i en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
Qed.
End QcNa.
Module QqJ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QgA QbSb Qgd BBCall BBCopy QpO Qdl QcE QZ Qkq QcMH QcMx Qgr Qaw Qb1 Qan QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaI Qcj Qzs Qf8 QbFL QbFM QcB QrE Qql Qbp QaP QQ QaH QkJ Qac Qai Qay QJ Qab Qaj QY QN QDh QG Qao QmN QpF QcNF QcNH QcNI.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import Qrb QcNV Q0f QcNU QdB Qkg Qa0 Qcc QbD QaG QcNY Qc5 QcNQ QSI QcNZ QcNa QcMx Qkq.
Definition YiAi(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) -> ~(exists z,YgAc a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\ Yb7 a tx/\ (forall spec,List.In spec tx_rows ->Ygp a tx spec).
Lemma YiAj input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YiAi start lower ->YiAV start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9n a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(Yme start x Yce lower M Base U P eq_refl(reached_trans _ _ _ _ _ _ At(Yck head x Past))Tx)as Arena.
assert(Pb:Yad a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YF x ev)in Act;unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yd0 a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YiAe input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YiAY input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(YfB d)e Yby en ->forall w,reached Yby en Ygg w ->YiAS a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(YiAX input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y9a a e msg Ea Init))). }
split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex(child&r&Stack)Sc Fault.
destruct(Yi9N d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached Yby en Ygg b ->evaluate(YsG,b)=(None,s) ->YiAE a s).
{ intros b s R RunW;exact(YiAT a b s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ AtG R)) (Ready en AtG b R)RunW). }
destruct(YiAg input ctxt s0 k lower a u en h YcK D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact(YiAh input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
Qed.
End QqJ.
Module Qhx.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QcLv Q8U.
Import QgA QbSb Qgd BBCall BBCopy Qdl QcE QZ Qkq QcMH QcMx Qgr Qaw Qb1 Qan QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaI Qcj Qzs Qf8 QbFL QbFM QcB QrE Qql Qbp QaP QQ QaH QkJ Qac Qai Qay QJ Qab Qaj QY QN QDh QG Qao QmN QpF QcNF QcNH QcNI.
Import QcNL QcNS QcNP QqJ Qrc Qrd Qrg Qrb.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import Qrb QcNV Q0f QcNU QdB Qkg Qa0 QwB Qcc QbD QaG QcNY Qc5 QcNQ QSI QcNZ QcNa QcMx Qkq.
Definition YiAk(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->Yi9o d e.
Definition YiAl(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YiAK d e.
Lemma YiAm start lower:mapped start ->YiAl start lower ->YiAk start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(YiAD s true(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(YiAD h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
Definition YiAn(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YiAN a d e.
Lemma YiAo input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YiAn start lower ->YiAl start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(YfB d)e Yby en ->reached Yby en branch t ->(branch=gc_col \/branch=YcK) ->YiAC t).
{ intros en branch t V R Arms.
exact(YiAJ input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi9N d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
Definition YiAp(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YiAU a d e/\ forall h,reached(YfB d)e YcK h ->tail_active h ->forall w last v,reached YcK h YhP w ->evaluate(YcK,h)=(Some(panSem.Return v),last) ->YiA6 h w.
Lemma YiAq start lower:mapped start ->YiAp start lower ->YiAn start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as((G&T) &_).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child&Ready).
exact(YiAT a w s child(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V R))Ready Warm).
Qed.
Definition YAe(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\ YcA bs tx msg fence first x ev/\ Yl a ev 168=Yl a msg 152/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\ Yb7 a tx/\ (forall spec,List.In spec tx_rows ->Ygp a tx spec).
Lemma YiAr input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YAe start lower ->YiAp start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9n a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
pose proof(Yme start x Yce lower M Base U P eq_refl(reached_trans _ _ _ _ _ _ At(Yck head x Past))Tx)as Arena.
assert(Pb:Yad a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YF x ev)in Act;unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yd0 a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YiAe input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YiAY input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(YfB d)e Yby en ->forall w,reached Yby en Ygg w ->YiAS a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(YiAX input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y9a a e msg Ea Init))). }
assert(Both:forall h,reached(YfB d)e YcK h ->tail_active h ->forall w last v(failed:bool),reached YcK h YhP w -> (if failed then evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")v),last)else evaluate(YcK,h)=(Some(panSem.Return v),last)) ->if failed then Yi5D w else YiA6 h w).
{ intros h V(child&r&Stack)w last ex failed Sc Fault.
destruct(Yi9N d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached Yby en Ygg b ->evaluate(YsG,b)=(None,s) ->YiAE a s).
{ intros b s R RunW;exact(YiAT a b s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ AtG R)) (Ready en AtG b R)RunW). }
destruct(YiAg input ctxt s0 k lower a u en h YcK D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
destruct failed.
- exact(YiAh input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
- exact(YiA8 input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault). }
split.
- split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex Act Sc Fault;exact(Both h V Act w last ex true Sc Fault).
- intros h V Act w last v Sc Done;exact(Both h V Act w last v false Sc Done).
Qed.
Lemma YiAs start lower:YAe start lower ->YiAi start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop _.
exact(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop).
Qed.
End Qhx.
Module QcNb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import BBCall QBv Qs6 QT QU QbFX QcN7 QbSQ QmM Qb1 QaF Qap Qft QbD Qj7 QQ Qbc QJ Qab Qaj Qgz QY QN QG QdU Qar.
Import QcN8 Qkq.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiAt {F}(s z:state 64 F)ev rec op:=exists h value t u last,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\ evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\ Yj z=Yj t/\reached(Yh(Yax op))h YcK u/\ qbb s ev rec u/\ evaluate(YcK,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\Yj t=Yj last.
Theorem YiAu {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_create)e ->reached QG.entry_call start(Yh guestFn_op_create)e ->Yj e=Yj(Ya2 s(n2w 240)) ->pair_ready false e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YiAt s z ev rec 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn Yz s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 240))=Yi)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YgA7 s t ev rec(n2w 240)(fun z=>YiAt s z ev rec 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 240)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdX s z ev rec/\YjK z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYf _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi9d start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYg _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 240)with guestFn_op_create in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi9e start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
Theorem YiAv {F}(start s t:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s -> (forall e,reached Yz s(Yh guestFn_op_create2)e ->reached QG.entry_call start(Yh guestFn_op_create2)e ->Yj e=Yj(Ya2 s(n2w 245)) ->pair_ready true e ev rec) ->evaluate(Yz,s)=(None,t) -> (YdX s t ev rec/\Yad t ev) \/(exists z,YiAt s z ev rec 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(Yjn Yz s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya2 s(n2w 245))=Yi)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YgA7 s t ev rec(n2w 245)(fun z=>YiAt s z ev rec 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yj h=Yj(Ya2 s(n2w 245)) ->Yx h=Yx s/\mapped h/\YaE h ev rec/\Yad h ev/\YZ h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx F)En).
split;[exact MGh|split;[change(mapped(Yj h));rewrite En;exact M|split;[exact(YeG s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold YZ,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yx h=Yx s ->Yj z=Yj t' ->qbb h ev rec t' ->YdX s z ev rec/\YjK z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx F)HEnd).
pose proof(YeG t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfYf _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi9f start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfYg _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 245)with guestFn_op_create2 in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi9g start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
  End QcNb.
Module Qpd.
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
Import Parameters.
Import Qc1R Qc1Q QcE QT QaF Q4O Qap QbJ QaG QbD QQ Qaq QJ Qab QN QbF Qc1M.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QbWz QbwB Qhh QbJ QaG Qbu QBh Qa2 Qc1M Qc27 QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Import Qkz Qb1 QDP Qaa Qgp.
Import QY Qac Qc1B Qc1S Qc8.
Local Opaque Yi guestAst.
  Definition YYz(start d s t:S)ev rec tail lower:=Yeu s t ev rec/\YfEY(memory t)ev rec tail=true/\ YhNd start d t ev lower/\ exists child fresh kind m,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yju t fresh ev rec kind m/\Yad t child.
Theorem YiAw(start s d t:S)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yz d ->Yj d=Yj s ->clock t<=clock(snd(evaluate(Yz,d))) ->clock t<=clock s ->Yb4 start s -> (forall ev rec tail root stack,YaC s ev rec tail ->YaE s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->YYz start d s t ev rec tail lower) ->Yb4 start t.
Proof.
intros M Base U P Cut Site Eq End T Bank Pub.
pose proof Bank as(ev&rec&tail&root&stack&Live&N&Spill&Launch&Banks&Pl&_).
destruct(proj1 Live)as(E&R&_).
assert(C:YaC s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Pub ev rec tail root stack C Live N Pl)as(Obs&Parked&Sw&child&fresh&kind&m&Et&Ct&Fr&Sep&Below&NZ&Link&Buf).
destruct(YZa start s t root stack ev rec tail N Spill Launch T Obs)as(Sp&La).
destruct(YaK _ _ _ N)as((_&Gap&_) &_).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfEb s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eaddr;rewrite Eaddr,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Diff:~YF t ev).
{ unfold YF in*;intro A;rewrite Et in A;injection A as<-;lia. }
destruct(Sw Diff fresh Ct)as(Cap&Origin&Ready).
pose proof(Origin t eq_refl End)as New.
refine(YhN0 start s t ev rec tail child fresh Bank _ C Obs Et Ct Buf _).
- exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YhOh start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep) (conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+destruct Link as(_&Prev&Kind&_).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+cbn[parked_banks];rewrite Parked,Old;reflexivity.
- intros old top A B;right;exists kind,m;split;[exact NZ|split;[exact Link|]].
refine(YhNX d t ev fresh lower old top(proj1(path_mapped _ _ _ _ M Site))_ Cap _ B).
+intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg58 start st p lower M Base U P Alc(reached_trans _ _ _ _ _ _ Site Sub)Low).
+rewrite(f_equal(@globals _ _)Eq:globals d=globals s);exact A.
Qed.
End Qpd.
Module QcNc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QNA Qqp Qag Qav QaF Qce QbH Qdc Qe3 Qfd Qdf Qaq QJ QaS QaR QN Qlk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example generic_floor_checked:check_marks[]Yz=true/\Yg8 Yz=true/\ excludes_site Ynb Yno Yz=true/\ List.forallb(YaD YgRZ writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiAx {F}(d s:state 64 F)bs tx msg fence first owns(addr:word 64):code d=Yi ->Y7 d bs tx msg fence first owns ->reached Yz d Ybn s ->w2n bs<=w2n addr ->YaJ(w2n addr+8)(globals d) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ YaJ(w2n addr+8)(globals s).
Proof.
intros Code(hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&Top&Fit&Bs&_)Site Above Alloc.
destruct generic_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached Yz d q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
split.
- rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)Yz d Ybn s Code ltac:(vm_compute;reflexivity)Site));exact Bs.
- refine(Yom Yz d _ Code NoReset YgRZ Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
End QcNc.
Module QcNd.
Import QaS.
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
Import alignment.
Import SourceSemantics Parameters.
Import QZ QT QdX QaF Qaa QbQ Qap QaG QbHI QQ QbGK QiX QJ Qaj QcNc Qbv QY QaR QN QG Qlk Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition quiet_path {F}(d s:state 64 F):=exists f h, (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\ reached Yz d(Yh f)h/\ reached(Yh f)h Ybn s.
Definition YiAy {F}(d s t:state 64 F):=forall bs tx msg fence first owns,Y7 d bs tx msg fence first owns ->Yl t msg 32=Yl s msg 32.
Definition quiet_words {F}(d s t:state 64 F):=forall bs tx msg fence first owns,Y7 d bs tx msg fence first owns ->forall addr,w2n bs<=w2n addr ->YaJ(w2n addr+8)(globals d) ->memory t addr=memory s addr.
Lemma YiAz {F}(d s t:state 64 F):quiet_words d s t ->YiAy d s t.
Proof.
intros Keep bs tx msg fence first owns R.
pose proof R as(hp&_&_&_&Ptr&_&Max&BT&TF&FM&Top&Fit&_).
apply(Keep bs tx msg fence first owns R).
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists hp;split;[exact Ptr|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma quiet_start_words input ctxt s0 k(d s entry final t:S)child cr cm out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->reached Ybn s(Yh guestFn_frame_start)entry ->mapped entry ->empty_word entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YiP entry cm ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->Yx t=Yx final -> (forall a,w2n a<scratchStart ->memory entry a=memory s a) ->FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->quiet_words d s t.
Proof.
intros D DispatchCode Site(f&h&Kind&AtH&Inner)Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp bs tx msg fence first owns Rt addr Above Alloc.
destruct(YiAx d s bs tx msg fence first owns addr DispatchCode Rt(reached_trans _ _ _ _ _ _ AtH Inner)Above Alloc)as(Name&hp&Heap&Bound&High).
change(w2n Yy)with scratchStart in High.
pose proof(YfdN input ctxt s0 k f h entry child bs hp addr D(reached_trans _ _ _ _ _ _ Site AtH)Kind(reached_trans _ _ _ _ _ _ Inner Start)Act Fr(eq_trans Bs Name) (eq_trans Hp Heap)High Above Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:Yfq child cr addr).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:YiP entry(load_table(memory entry)child 112)).
{ change(YiP entry(theWord(Yl entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final), (Yfad entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
Qed.
End QcNd.
Module QcNe.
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
Import alignment.
Import SourceSemantics Parameters.
Import QIw QbfL QDs QbfI QbfH Qbgb QDQ QbgV QbgU QZ QT Qil Qaa Qap Qbk QaG Qah QbP QQ Qac Qai QJ QaU Qab QpW QY QN Qc5 QG Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiB0(en:S)msg:=exists bs pl rows n bo arr tx log builder fence first,sourceBase<=w2n bs/\Ybu en bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Y14 en en bs tx msg fence first.
Lemma YiB1 input ctxt s0 k lower(en entry final:S)child cr cm out msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn en ->lower<=clock(snd(evaluate(Ybn,en))) ->YiB0 en msg ->reached Ybn en(Yh guestFn_frame_start)entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->Yz1 entry child cr cm ->transfer_arguments en entry cm -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->Yl final msg 32=Yl en msg 32.
Proof.
intros D start U P Root Time(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&T&J&Rows)At Run Ev Cur Fr Lo Gap Ptr Mode Args Keys Older.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
assert(Ready:Yzd en bs pl rows n bo arr tx log builder msg fence first final).
2:{ exact(proj1(proj2(proj2 Ready))32(or_introl eq_refl)). }
refine(Ygg2 en bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygj5 en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root eq_refl Di Bi At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Ygg5 en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move(Ygg8 en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(Yhy(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0C input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End QcNe.
Module QcNf.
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
Import alignment.
Import SourceSemantics Parameters.
Import QbeA Qc1D Qc1E QHO QbgS QbgV QbgU QZ QT QmC Qa4 Qgp Qhh Qb1 Qaa QbQ Qap QiK Qbk QaG Q4N Quk QQ QbF Qj1 Qg5 Qxf Qqk Qac Qai Qbr Qq8 QiX QJ Qab Qaj Qlr QY QN QG Qwz Qlk Qae QUA Qar QIw Qc1M Qah Qco QjY Qc8 Qain QbP Qc1x Qc1r QdU Qbtx QbD QcNd QaF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcNe Qc2c.
Lemma generic_publication_packet input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->(Ymc s \/YBm s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) -> (YBm s ->YhPS s t) /\ ((forall root,YBm s ->YiB0 s root ->Yl t root 32=Yl s root 32) /\ exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yju t cr ev rec(n2w 1)msg/\ (Yl t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymc s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->quiet_words d s t) /\ Yl t ev 112=Yl s ev 112/\Yad t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Ykn ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhN6 s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhN9 Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yrz en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Y5o en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr&OldLink).
rewrite Cur in Cr;injection Cr as<-.
assert(Lready:Yju ready cr ev rec(n2w 1)msg)by(change(Yju(Yj ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(YhA5 Ybn s ready endcall cr ev rec(n2w 1)msg mark mark2 rv After Mr CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&_&_&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(YVJ en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40)(Ybx en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXu en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(Ygd6 en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(PaidReady:YBm s ->Yz1 entry child cr msg).
{ intro LiveRows.
split.
+apply NNPP;intro Miss.
refine(Ygip s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss LiveRows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbU _ _(YbM _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfS1 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YuF opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbVf en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
split.
{ intros LiveRows.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Ptr(conj(PaidReady LiveRows)(conj _(conj Registered OlderEntry)))))))))))).
intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
split.
{ intros root LiveRows RootTables.
unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
refine(YiB1 input ctxt s0 k lower s entry final child cr msg out root D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr(PaidReady LiveRows)_ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(YiP entry msg \/Yz1 entry child cr msg) /\YF final child/\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yeu entry final child cr/\ Yl final child 112=Yl entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiP entry msg).
{ exact(YdDf site entry msg(w2n msg)Room(N.le_refl _)(YCh site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgdD input ctxt s0 k entry final child cr msg out D(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_introl Q)(conj Ef(conj CurF(conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygit input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_intror Q)(conj Ef(conj CurF(conj Watch Pointer)))). }
destruct Observed as(Mode&Ef&CurF&Watch&Pointer).
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yl t cr i=Yl entry cr i).
{ intros i I Ne;unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y9t child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold Yju;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
{ unfold Yl;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->Yl t msg i=Yl site msg i).
{ intros i I;rewrite<-(Fields i ltac:(lia));unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite Yq by lia;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry(Registered _(or_intror(or_introl eq_refl))) (Registered _(or_introl eq_refl))).
exact(YdDf site entry msg(w2n msg)Room(N.le_refl _)(YCh site entry Msite Men)HighCell(Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply Yq;pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia. }
unfold Yl;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by(pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by lia;lia. }
destruct(YdZq en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(YjP opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold Yn8 in I;apply Above;rewrite Yq by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yem final t child Final _).
destruct Mode as[Qt0|Paid].
+refine(YhOD input ctxt s0 k entry final child cr out D Hit Men(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
*assert(Kept:forall i,List.In i[8;16;232] ->Yl entry child i=Yl opened child i).
{ intros i I;apply Above;rewrite Yq by(cbn in I;intuition lia);lia. }
destruct Placed as(b&h&n&f&top0&W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
*change(YiP entry(theWord(Yl entry child 112)));rewrite Ptr;exact Qt0.
+assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(proj2(proj2(YhON input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
Lemma generic_publication_records input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->(Ymc s \/YBm s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) -> (forall root,YBm s ->YiB0 s root ->Yl t root 32=Yl s root 32) /\ exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yju t cr ev rec(n2w 1)msg/\ (Yl t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymc s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->quiet_words d s t) /\ Yl t ev 112=Yl s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.
Lemma YiB2 input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->(Ymc s \/YBm s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yju t cr ev rec(n2w 1)msg/\ (Yl t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\ transfer_arguments s t msg) /\ (Ymc s ->forall d:S,code d=Yi ->reached QG.entry_call(set_clock k s0)Yz d ->quiet_path d s ->YiAy d s t) /\ Yl t ev 112=Yl s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
destruct(proj2(generic_publication_records input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run))as(child&cr&msg&A&C&F&G&H&L&T&Keep&Rest).
exists child,cr,msg;split;[exact A|split;[exact C|split;[exact F|split;[exact G|split;[exact H|split;[exact L|split;[exact T|]]]]]]].
split;[|exact Rest].
intros Q d Code At Path;exact(YiAz d s t(Keep Q d Code At Path)).
Qed.
End QcNf.
Module QcNg.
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
Import alignment.
Import SourceSemantics Parameters.
Import QbeA QbgS QbgV QbgU QZ QT Qgp Qb1 Qaa Qap QiK QaG QQ QbF Qac Qai Qq8 QJ Qab Qaj QY QN QG Qwz Qlk Qc1M Qah Qc8 QdU QbD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qpd QcNf Qc1O Qc1R Qc1N Qc1S Qbx3 Qbwk QNA QaF Qbwn QCG Qbu.
Import ListNotations.
Theorem YiB3 input ctxt s0 k lower(d s t u:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Ybn s ->nested_frames root stack((ev,rec)::tail) ->YaE s ev rec ->Yad s ev ->Yjb s ev ->Yeu d s ev rec -> (Ymc s \/YBm s) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->lower<=clock t ->Yx u=Yx t ->YYz start d d u ev rec tail lower.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(YwF input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
{ rewrite(f_equal fst Eq:memory u=memory t).
destruct Mode as[Qt|Rows].
- exact(YhFd input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap St Qt Run).
- exact(YhG8 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Rows U P Time Run). }
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- intros a A;rewrite Keep;[exact(Obs a A)| |].
+destruct A as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia].
+intros i I E;subst a;destruct A as([(j&Small&J)|Hi] &_).
*apply(f_equal w2n)in J;rewrite !Off in J by(cbn in I;intuition lia);lia.
*rewrite Off in Hi by(cbn in I;intuition lia);cbn in I;intuition lia.
- split.
+refine(YhFg s u ev rec tail root stack N St Fits _).
intros i I;apply Keep;[rewrite Off by(cbn in I;intuition lia);lia|].
intros j J H;apply(f_equal w2n)in H;rewrite !Off in H by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
+split.
*intros Diff r Cur.
rewrite(f_equal snd Eq:globals u=globals t)in Cur.
destruct(YhNP input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run r Cur)as(Origin&Ready&_).
split;[exact(YhNZ d t u ev r lower Eq(YhNY input ctxt s0 k lower d s t ev rec D Root At Ms Ga Fr Gap St Mode U P Time Run Pl r Cur))|].
split;[exact(YhNc start d u t r _ _ _ At Run(f_equal fst Eq)Origin)|].
intros child A;refine(YhNN t u child r Eq(Ready child _)).
unfold YF in A;now rewrite(f_equal snd Eq:globals u=globals t)in A.
*destruct(YiB2 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)as(child&cr&msg&Act&C&Fc&G&L&Link&_&_&_&B).
exists child,cr,(n2w 1),msg.
unfold YF,Yju,Yl;rewrite(f_equal snd Eq:globals u=globals t),(f_equal fst Eq:memory u=memory t).
assert(NZ:(n2w 1:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link(Yem t u child Eq B)))))))).
Qed.
End QcNg.
Module QcNh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOm Qaj QbOl Q3c QzG QZ QT QU Qmv Qap QaG Qft QaM QQ QN QCO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiB4 {F}(a en:state 64 F)ev:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ (recipient=(ev+n2w 240)%w \/exists pm,Yl a ev 112=panSem.Word pm/\ (Yfyv ev(pm+n2w 32)%w ->Yl a pm 32=panSem.Word recipient)).
Lemma YiB5 {F}(a h en:state 64 F)ev:Yx h=Yx a ->YiB4 h en ev ->YiB4 a en ev.
Proof.
intros Data;unfold YiB4,Yl;rewrite(f_equal fst Data:memory h=memory a);auto.
Qed.
Lemma YiB6 {F}(h u en:state 64 F)ev op tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->caller_path Yb8 tgt u(Yh(Yax op))h ->YFe u en ->YiB4 h en ev.
Proof.
intros Op M Fr Ev Path(sender&recipient&Caller&To&LocalTo&_).
destruct(Yfz5 h u ev op tgt Op M Fr Ev Path)as(pm&dest&Ptr&_&Actual&Kind).
unfold Ya in Actual;rewrite LocalTo in Actual;injection Actual as<-.
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right;exists pm;auto].
Qed.
End QcNh.
Module QcNi.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbcM Qbez Qlk QbcK QZ QT Qap QaG Qft QGj QaM QQ QjM QJ Qab Qaj QlI QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate Yi.
Import asm.
Definition YiB7 {F}(a en:state 64 F)ev:=exists pm,Yl a ev 112=panSem.Word pm/\YgXx en ev pm.
Lemma YiB8 {F} op p(a h t en:state 64 F)ev ret: (op=244 \/op=250) ->Yh(Yax op)=p ->mapped h ->YH ev ->YF a ev ->Yx h=Yx a ->evaluate(p,h)=(Some(panSem.Return ret),t) ->reached p h Ybn en ->YiB7 a en ev.
Proof.
intros Op<- M Fr Ev Data Run At.
assert(Args:fst(Yls(Yh(Yax op)))=fst(Yls(YpE op)))by(destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgI nil(Yh(Yax op))=Some(DecCall(strlit "started")One(strlit "generic_call") (fst(Yls(Yh(Yax op))))QGj.after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YgY4 op _ h t ret eq_refl Op Args Cut M Run)as(pre&actual&mid&flag&post&fin&_&_&Entry&_&Recipient&_).
pose proof(YgfW op h en actual Op(proj1 M)At Entry)as<-.
assert(Active:YF h ev)by(unfold YF;rewrite(f_equal snd Data:globals h=globals a);exact Ev).
destruct(Recipient ev Fr Active)as(pm&Slot&Key).
exists pm;split;[unfold Yl;rewrite<-(f_equal fst Data:memory h=memory a);exact Slot|exact Key].
Qed.
End QcNi.
Module QcNj.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QfZ Qbgp Qdl QD8 QqS QZ QT QcS Qil Qan QaF Qap Qbk QaG QbF Qai QJ Qaj QY QN Qc5 QG Qbb Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiB9 input ctxt s0 k lower(d u entry fin:S)child cr m sender key out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->reached Yz d(Yh guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word m ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Ybu entry bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yl entry m 16=panSem.Word sender ->Yl entry m 32=panSem.Word key ->Ycp bs tx msg fence first entry sender ->Yci entry bs tx msg fence first key ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->Yx u=Yx fin ->Yci u bs tx msg fence first key/\ (forall i,List.In i[32;152;160] ->Yl u msg i=Yl entry msg i).
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables Journal Floor Sent Addr Sender K Body End.
assert(Id:You entry entry bs tx msg fence first).
{ split;[intros own R;exact R|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Tables)))as Fields.
unfold YgC;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(Ygjs entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry fin child cr m sender key out D U P(reached_trans _ _ _ _ _ _ Site At)Body(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Body)) (N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act Cur Fr Low Gap Ptr Order Fresh(conj Tables Id)Journal Sent Addr Sender K)as Post.
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Du&_&Bu&_).
assert(Dom:memaddrs u=memaddrs fin)by(now rewrite Du,Df,(YbH _ _ _ _ At)).
assert(Byte:be u=be fin)by(now rewrite Bu,Bf,(reached_byte_order _ _ _ _ At)).
split.
- refine(Yca fin u _ _ _ _ _ _ _(Yca entry fin _ _ _ _ _ _(proj1(proj2 Post))K)).
intros owns R;exact(proj1(YgQD fin u bs tx msg fence first End Dom Byte owns R)).
- intros i I;unfold Yl;rewrite(f_equal fst End:memory u=memory fin).
exact(proj1(proj2(proj2 Post))i I).
Qed.
Definition YiBA(entry:S)m key:=Yl entry m 32=panSem.Word key/\ exists bs pl rows n bo arr tx log builder anchor fence first sender,Ybu entry bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\ w2n YG<=w2n bs/\Yl entry m 16=panSem.Word sender/\ Ycp bs tx anchor fence first entry sender/\Yci entry bs tx anchor fence first key.
End QcNj.
Module QcNk.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QfZ Qbgp Qdl QD8 QZ QT QcS Qil Qan QaF Qap QaG QbF Qai QJ Qaj QN Qc5 QG QcNj Qby Qtt QmG Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiBB {F}(s:state 64 F)m anchor:=exists bs pl rows n bo arr tx log builder fence first sender key,Ybu s bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Yl s m 16=panSem.Word sender/\Yl s m 32=panSem.Word key/\ (Ycv bs sender \/Yci s bs tx anchor fence first sender) /\Yci s bs tx anchor fence first key.
Lemma YiBC(s entry:S)m anchor hp:table_heap_frame s entry hp hp ->FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") -> (forall off,off<=168 ->Yl entry m off=Yl s m off) ->YiBB s m anchor ->YiBB entry m anchor.
Proof.
intros Frame J Cells(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&key& (R&Ix&Fld&Links) &Log&Mark&Send&Recv&A&B).
pose proof(Yq1 s entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,key.
rewrite J,Cells,Cells by lia.
refine(conj Tables(conj Log(conj Mark(conj Send(conj Recv _))))).
assert(Lift:forall k,Yci s bs tx anchor fence first k ->Yci entry bs tx anchor fence first k).
{ intros k K;refine(Yca s entry _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yv4 s entry bs tx anchor fence first hp hp Frame X Y)). }
split;[destruct A as[Sep|H];[now left|right;exact(Lift sender H)]|exact(Lift key B)].
Qed.
Lemma YiBD input ctxt s0 k lower(d u entry fin:S)child cr m key out anchor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->reached Yz d(Yh guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word m ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->YiBB entry m anchor ->Yl entry m 32=panSem.Word key ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->Yx u=Yx fin -> (exists bs tx fence first,Yci u bs tx anchor fence first key) /\ Yl u anchor 32=Yl entry anchor 32.
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&addr&Tables&J&Floor&Sent&Addr&Sender&Key)Read Body End.
rewrite Read in Addr;injection Addr as<-.
pose proof(YiB9 input ctxt s0 k lower d u entry fin child cr m sender key out bs pl rows n bo arr tx log builder anchor fence first D U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables J Floor Sent Read Sender Key Body End)as(K&Words).
split;[|exact(Words 32(or_introl eq_refl))].
exists bs,tx,fence,first;exact K.
Qed.
Lemma YiBE(s entry:S)m anchor hp:table_heap_frame s entry hp hp ->YiBB s m anchor ->Yl entry anchor 32=Yl s anchor 32.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&first&_&_& ((h&_&_&_&H&_&_&_&_&_&Fit&Bound&_) &_) &_).
destruct Frame as[Ptr _ _ _ _ _ _ _ Older].
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp);unfold Yl;apply Older;rewrite Yq by lia;lia.
Qed.
End QcNk.
Module Qzi.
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
Import QfZ Qvv QHY Qdl QbZ Qbfw QeA Qma QZ Qhw QU QcLf QC0 QC1 QAn QcLn QHr Qan QaF Qaa Qap Qj7 QQ QbF QcNL Qac Qai QcLr QzN QJ QcNk QCG QY QN Qkc Qc5 QG Qad Qau.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yu0(s:S)(msg:word 64):=exists bs pl rows n bo arr tx log builder fence first m ca sender sp fp,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yl s m 32=panSem.Word ca/\Yci s bs tx msg fence first ca/\ Yl s m 16=panSem.Word sender/\Ycp bs tx msg fence first s sender/\ Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\ w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).
Lemma YiBF(s:S)m msg:Ya s(strlit "cm")m ->Yu0 s msg ->YiBB s m msg.
Proof.
intros Cm(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&sp&fp&Tables&J&Floor&Name&Addr&New&Sent&Read&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,ca.
exact(conj Tables(conj J(conj Floor(conj Sent(conj Addr(conj Read New)))))).
Qed.
Lemma YiBG(s:S):YiA5 s<->exists msg,Yu0 s msg.
Proof.
split.
- intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&I).
exists msg,bs,pl,rows,n,bo,arr,tx,log,builder;exact I.
- intros(msg&bs&pl&rows&n&bo&arr&tx&log&builder&I).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg;exact I.
Qed.
Theorem YiBH bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yf5 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(Yf5,s)=(None,z) -> (forall a,YD msg 176 a ->memory z a=memory s a) /\ Ybu z bs pl rows n bo arr tx log builder msg fence first/\ Yci z bs tx msg fence first ca/\Ycb s z bs tx msg fence first/\ Y2W s z/\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi4r s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ym7 s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi4K input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(Ym7 b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ym7 v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:Y2W s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v), (Yggo c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (Yggo a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(YiA2 input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep&Tf&N).
pose proof(proj2(Yi4T input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(Ym7 f z bs pl rows n bo arr tx log builder msg fence first ca F Tf(Yca e f _ _ _ _ _ _ N Ke))as(Tz&Kz).
assert(All:Ycb s z bs tx msg fence first).
{ intros owns R.
apply(Ya0 f z _ _ _ _ _ F),N,(Ya0 v e _ _ _ _ _ E),Keep, (Ya0 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya0 s a _ _ _ _ _ A owns R))). }
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C), (f_equal memory E:memory e=memory v),(MarkKeep addr C), (f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f), (Yi4i e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yy)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v), (Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
Theorem YiBI msg input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yf5 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->reached Yz d YeQ z ->Yu0 s msg ->Ya s(strlit "kind")(n2w 2) -> (forall key,key=strlit "cm" \/List.In key YfL ->FLOOKUP(locals z)key=FLOOKUP(locals s)key) ->qbb o ev rec s ->evaluate(Yf5,s)=(None,z) ->Yjb s ev ->Yu0 z msg/\Yjb z ev/\ Yl z msg 32=Yl s msg 32.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M Hit(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp)Kind Names I Pre Fits.
destruct(YiBH bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z D U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre)as(Words&Tz&Kz&All&Close&Above).
destruct(Yft s ev rec(proj1(proj1 I)))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
split.
2:{ split;[refine(Yi51 s z ev Fe Fits _);intros addr L;apply Above;lia|].
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound0&_).
pose proof(w2n_lt hp);unfold Yl;apply Words;unfold YD;rewrite Yq by lia;lia. }
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yl;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k d YeQ z _ D Root Hit(proj1 journal_globals_fixed)) (eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|R];[now left|right;exact(Yca s z _ _ _ _ _ _ All R)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact Ms.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End Qzi.
Module Q8j.
Import Parameters SourceSemantics SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf QfZ Qvv QHY Qyi QIU QGM QFY QyV Qdl QbZ QeA QZ QT QU Qkq QHw QC1 QAn QHr QJj QwB Qb1 Qan QaF Qaa Qap Qbk QaG Qah Qtt QmG Qj7 QQ QbF Qac Qw7 Qai QJ Qab Qzi QY Qnc QN Qkc Qc5 QG Qae Qbb Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YDQ {F}(s:state 64 F)ev msg:=exists bs pl rows n bo arr tx log builder fence first ca sender,YH ev/\YF s ev/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "sender_address")sender/\(Ycv bs sender \/Yci s bs tx msg fence first sender) /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca.
Lemma YiBJ(s t:S)ev msg:YDQ s ev msg ->gas_step s t ev ->YYV s t ->YDQ t ev msg.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Yi62 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCl s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ymd bs tx msg fence first s t sender Pass Key) (conj _(conj Floor(conj _(YTV s t bs tx msg fence first ca Pass Created))))))))).
- unfold YF;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Yq1 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
Theorem YiBK(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:mapped s ->reached YcK s YhP w ->reached YcK s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(v,stop) ->YrA v ->YH ev ->YaE s ev rec ->Y2W s a ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Yci a bs tx msg fence first ca ->Ycp bs tx msg fence first a sender ->Yu0 w msg.
Proof.
intros M Sc Path Run Flow Fr Stack Keys Tables J Floor Ca Sender New Read.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yggi a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygh8 x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9w s w site(proj1 M)Sc Site)as ->.
assert(Keep:Ycb a site bs tx msg fence first).
{ intros owns R.
refine(Yji a site bs tx msg fence first owns R(YbH _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(YghC a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside) (conj _(conj Floor(conj Cm(conj To(conj(Yca a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yca a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
Import ListNotations.
Theorem YiBL msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YcK s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YDQ s ev msg ->YaE s ev rec ->reached YcK s YhP w ->evaluate(YcK,s)=(v,last) ->YrA v ->Yu0 w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
destruct(YiA0 s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(YiBJ s x ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(YggR x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ym7 x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycp bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya0 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(YiA3 input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(Ym7 fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yca en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(YiBK s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v M Sc Pa Tail Flow Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(Yft s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi4i en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yca fin after _ _ _ _ _ _(Ya0 fin after _ _ _ _ _ Out) (Yca en fin _ _ _ _ _ _ Keep R)).
Qed.
Theorem YiBM msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YcK s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YDQ s ev msg ->YaE s ev rec ->reached YcK s YhP w ->evaluate(YcK,s)=(Some(panSem.Return v),last) ->Yu0 w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
exact(YiBL msg input ctxt s0 k lower d u s w last ev rec _ D U P Root Rd DRun Cut I Stack Sc Run(or_introl(ex_intro _ v eq_refl))).
Qed.
  Definition YiBN {F}(d u:state 64 F)anchor:=forall(second:bool)e h ev rec w last,let handler:=Yh(if second then guestFn_op_create2 else guestFn_op_create)in reached Yz d handler e ->Yj e=Yj d ->reached handler e YcK h ->qbb d ev rec h ->reached YcK h YhP w ->evaluate(YcK,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->Yj u=Yj last ->YDQ h ev anchor.
End Q8j.
Module QcNl.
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
Import alignment.
Import SourceSemantics Parameters.
Import QT QfZ QZ QaG QJ QN Qap Q8j.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YiBO {F}(d u:state 64 F) (key:word 64) :=forall anchor,YiBN d u anchor ->exists bs tx fence first,Yci u bs tx anchor fence first key.
Definition YiBP {F}(d u:state 64 F) :=exists child fresh m key,YF u child/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) /\ Yl u fresh 16=panSem.Word(n2w 2) /\Yl u child 112=panSem.Word m/\Yl u fresh 40=panSem.Word m/\Yl u m 32=panSem.Word key/\ w2n child+280<=w2n(m+n2w 32)%w/\YiBO d u key.
End QcNl.
Module QcNm.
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
Import alignment.
Import SourceSemantics Parameters.
Import QNA QbgS QZ Qgp Qb1 QaF QcNg QcNf QbD Qah Qpd QQ Qbu Qac Qai Qq8 QJ Qaj QCG QY QN QG Qlk QcNd QcNh QcNi QcNl QaG QIw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Definition YiBQ {F}(d u:state 64 F)(v:N):=exists en mid child cm,reached Yz d Ybn en/\ evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yx u=Yx mid/\YF u child/\ Yl u child 112=panSem.Word cm/\w2n child+280<=w2n(cm+n2w 32)%w/\ transfer_arguments en u cm/\ (forall ev rec,YF d ev ->FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord rec) ->Yeu d en ev rec/\Yl u ev 112=Yl en ev 112/\ ((v=244 \/v=250) ->YiAy d en u/\YiB7 d en ev) /\ (~(v=244 \/v=250) ->YiB4 d en ev)).
  Definition YiBR {F}(d u:state 64 F)(v:N):=forall fresh,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) -> (Yl u fresh 16=panSem.Word(n2w 2) ->(v=240 \/v=245) /\YiBP d u) /\ ((v=240 \/v=245) ->Yl u fresh 16=panSem.Word(n2w 2)) /\ (~(v=240 \/v=245) ->YiBQ d u v).
Theorem YiBS v input ctxt s0 k lower(d s t u:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Ybn s ->nested_frames root stack((ev,rec)::tail) ->YaE s ev rec ->Yad s ev ->Yjb s ev ->Yeu d s ev rec -> (Ymc s \/YBm s) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->lower<=clock t ->Yx u=Yx t ->~(v=240 \/v=245) ->YaE d ev rec -> ((v=244 \/v=250) ->Ymc s/\quiet_path d s/\YiB7 d s ev) -> (~(v=244 \/v=250) ->YiB4 d s ev) ->YYz start d d u ev rec tail lower/\YiBR d u v.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq NotCreate Entry Quiet Paid.
split;[exact(YiB3 input ctxt s0 k lower d s t u ev rec tail root stack D U P Site At N St Pl Fits Obs Mode Run Time Eq)|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(YwF input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiB2 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)as(child&cr&msg&Act&C&Fc&G&L& (_&_&Tag&_) & (Ptr&Top&Args) &Hold&Parent&B).
intros fresh Cur;split;[intro Kind|].
2:{ split;[intro Create;contradiction|intros _].
exists s,t,child,msg;refine(conj At(conj Run(conj Eq _))).
refine(conj _(conj _(conj Top(conj _ _)))).
- unfold YF;rewrite(f_equal snd Eq:globals u=globals t);exact Act.
- unfold Yl;rewrite(f_equal fst Eq:memory u=memory t);exact Ptr.
- unfold transfer_arguments,Yl;rewrite(f_equal fst Eq:memory u=memory t);exact Args.
- intros e r A R.
destruct Entry as((E&Old&_) &_).
unfold YF in A,E;rewrite E in A;injection A as<-.
rewrite Old in R;injection R as<-;refine(conj Obs(conj _(conj _ Paid))).
{ unfold Yl;rewrite(f_equal fst Eq:memory u=memory t);exact Parent. }
intro Op;destruct(Quiet Op)as(Q&Origin&Recipient);split;[|exact Recipient].
intros bs tx msg0 fence first owns Rt;unfold Yl;rewrite(f_equal fst Eq:memory u=memory t).
exact(Hold Q d(proj1(path_mapped _ _ _ _ M Site))Site Origin bs tx msg0 fence first owns Rt). }
rewrite(f_equal snd Eq:globals u=globals t),C in Cur;injection Cur as<-.
unfold Yl in Kind,Tag;rewrite(f_equal fst Eq:memory u=memory t),Tag in Kind;discriminate Kind.
Qed.
End QcNm.
Module QdN.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QMC QbSz QaF Qcm FrameIterationWork QbS Qam QTq QN QDh.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiBT:list N:=YfTF++[81;86;87;243;253;32;84;93;59;63;49;71].
Definition copy_bytes:list N:=[60;55;57;62;94;82;83].
Definition Yoi:list N:=[160;161;162;163;164].
Definition Ypd:list N:=[240;241;242;244;245;250].
Definition YiBU:list N:=copy_bytes++Yoi++[85;255]++Ypd.
Definition YiBV(i:N):=negb(List.existsb(N.eqb i)YiBT).
Lemma YiBW:List.filter YiBV YfTU= [55;57;60;62;82;83;85;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.
Lemma YiBX {F}(s y:state 64 F)j pc(op:word 8):Ysv s y j ->~YbS s y j ->eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w op)) ->w2n op<>243 ->w2n op<>253 ->w2n op<>32 ->~List.In(w2n op)[84;93;59;63;49;71] ->List.In(w2n op)YiBU.
Proof.
intros((((Ar&Ml) &_) &_) &_)NC Pc Fetch N1 N2 NK Done.
destruct Ar as[Bad|[J Na]];[contradiction|].
destruct J as[Bad|(p&b&Pos&Get&Out&N6&N7)];[contradiction|].
rewrite Pc in Pos;injection Pos as<-;rewrite Fetch in Get;injection Get as W.
assert(E:w2n op=w2n b).
{
pose proof(w2n_lt op)as X;pose proof(w2n_lt b)as Y;change(w2n op<256)in X;change(w2n b<256)in Y.
change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;exact W. }
rewrite<-E in N6,N7.
assert(Not:~List.In(w2n op)YiBT).
{ unfold YiBT;rewrite List.in_app_iff;intros[A|[H|[H|[H|[H|[H|[H|H]]]]]]].
- apply Na;exists pc,op;auto.
- destruct Ml as[Bad|M];[contradiction|];apply M;exists pc;split;[exact Pc|rewrite Fetch,H;reflexivity].
- exact(N6(eq_sym H)).
- exact(N7(eq_sym H)).
- exact(N1(eq_sym H)).
- exact(N2(eq_sym H)).
- exact(NK(eq_sym H)).
- exact(Done H). }
assert(K:List.In(w2n op)(List.filter YiBV YfTU)).
{ apply List.filter_In;split;[rewrite E;exact(YgCB b Out)|].
unfold YiBV;apply Bool.negb_true_iff.
destruct(List.existsb _ _)eqn:B;[|reflexivity].
apply List.existsb_exists in B as(q&I&EQ);apply N.eqb_eq in EQ;subst q;contradiction. }
rewrite YiBW in K.
repeat(destruct K as[H|K];[rewrite<-H;cbn;solve[repeat(first[left;reflexivity|right])]|]).
contradiction.
Qed.
End QdN.
Module QYd.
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
Import Qs6 QaF QbD QQ Qbc Qj7 Qap Qb1 QJ Qab Qaj QT QN QG Qs4 QaG QrE Q1C QC0 Qdl QQH QWL Qw7 QVo Q2r Qij Qa4 Qkc Qac Qai QbF QY Qql Qf8 Qah Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Y62(s mid en:S)ev:mapped s ->YF s ev ->YH ev ->evaluate(YrS,s)=(None,mid) ->Yj en=Yj mid ->Yi62 s en ev.
Proof.
intros M A Fr Run Eq.
refine(Y0p s mid en ev _(YNf mid en ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _))).
- intros key In.
refine(YbU key _(Yoh key)YrS _ s mid _(proj1 M)Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Range;refine(YfZh s mid ev None a M A _ Run).
intros i L;apply(Yi64 ev Fr a i Range);destruct L as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem YiBY input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yhz0 a u ev rec 71(or_introl eq_refl)Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
destruct(Yfh bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygm3 Yz a h t ev cm target r(qbb a ev rec)At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1 Q)))) (fun x y=>Yho a x y ev rec)_ _ I Body Good).
- intros stmt x y o fuel Check Mx(Bw&Buf)Step Flow.
exact(conj(YOV x y a ev rec stmt fuel o Check Mx Fr Gap Bw Step Flow) (proj2(Ytd stmt x y ev rec fuel o Check Mx Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(Y62 h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Y0p a h en ev(YNf a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFQ ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfg a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YH4 true en tx target).
{ destruct(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yft en ev rec(proj1(proj1 Q)))as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
exact(Yi4N input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q).
Qed.
End QYd.
Module Qr6.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import BBCall BBCopy Qdl QcE Qgr Qb1 QaF Qcm FrameIterationWork Qa3 Qap QbS Qam Qf8 Qbp QaP QaH QkJ Qay QJ QN QDh QG Qao QmN QqJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Local Abbreviation S104:=(state 64 HostMemory.HostMemory).
Definition dispatch_ready(byte:N)(pre:S104->word 64->word 64->Prop)(start:S104)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=byte ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->pre a ev rec.
Definition YiBZ(a:S104)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yd5 a bs pl rows n bo arr tx log builder msg fence first/\YcA bs tx msg fence first a ev.
End Qr6.
Module QQA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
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
Import Qfa Qbf Qg0 QiD Qas QT QU Qap QaV Qj7 Qs4 QSo QdE QAB QyM QQ QWN QQR QeU Qac Qkr Qon QJ Qab Qaj Qmx QN Qak QM7 QZ Qaa.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Definition Ypl {F}(o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):= (YH ev/\w2n rec+104<=w2n ev) /\qbb o ev rec x/\ Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yff x bs pl rows n bo arr tx log builder msg fence first.
Lemma YiBa {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r base off:YO2 ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t base off=Yl s base off) \/exists u last,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u base off=Yl s base off/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yir body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yl z base off=Yl s base off).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y5W s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact Safe. }
assert(Se:YcN(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YX5 body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yho o z t ev rec Ft Iz)|unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(Yho o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiBb {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t ev 112=Yl s ev 112) \/exists u last,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ev 112=Yl s ev 112/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Site B.
refine(YiBa body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
Lemma YiBc {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r base off:YO2 ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u base off=Yl s base off/\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Yn9 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdES(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
assert(Slot:Yl z base off=Yl s base off).
{ apply Mem;left;pose proof(proj2 Safe);lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
assert(Iz:qbb o ev rec z).
{ apply(Yfy7 s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(Yfej s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yho o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiBd {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ev 112=Yl s ev 112/\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Site B.
refine(YiBc body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
Lemma YiBe {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N&Ix&LF&LH);split;[exact N|split;[exact(YqP o x y ev rec E Ix)|split]].
- exact(YdC3 x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma YVX {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yj y=Yj x ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply YiBe;[unfold Yx;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.
Lemma YiBf {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r base off:YO2 ev(base+n2w off)%w ->mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t base off=Yl s base off) \/exists u last w,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u base off=Yl s base off/\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Safe Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(YiBe o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:Yl z base off=Yl s base off).
{ refine(reader_invocation body start(fun u=>Yl u base off=Yl s base off)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yl;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(proj1(proj2(YVX o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaf8 _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:Yzo s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YVk _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YVX o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.
Lemma YiBg {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t ev 112=Yl s ev 112) \/exists u last w,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ev 112=Yl s ev 112/\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M Site B.
refine(YiBf body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.
  End QQA.
Module Q5E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QkZ QaB Qas QZ QT QU QCk QeY Qco Qap Qj7 Qs4 Qsl QQ Qhl Qbr Qec QgY Qab Qbv Qbj QaJ Q1u QN Qat QaT Qc9 Qjf Qy6 Qae Qa9 QcU QR6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem YiBh {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr ret:w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Yl s msg 152=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Yb0 s bs tx ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t/\Yak t bs pl rows n bo arr tx log builder msg fence first/\Yb0 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
pose proof(YfyL s t o ev rec r hp addr ret Fr N(YcS s ev rec(proj1(proj1 Ix)))M Ev S168 Row Hp Lim Addr Ix Run)as Q.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YMH tab(array_order(table_arrays_at r))(Yde(table_arrays_at r))addr hp(Yaw r))by(right;rewrite Bytes;exact(conj Hi Fit)).
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YdF2 en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv RMen(or_introl eq_refl)S152(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)as(stop&target&_&_&_&_&_&RMfin&_).
pose proof(YddJ en fin bs pl rows n bo arr tx log builder msg fence first(Yo r)addr(n2w 1)rv RMen(Yek s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Q)|split].
- exact(Ycu fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(Yek fin t _ _ FrT Ifn).
Qed.
  Theorem YiBi {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr c ret:w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Yl s msg 152=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r=20 ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->Yb0 s bs tx ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t/\Yak t bs pl rows n bo arr tx log builder msg fence first/\Yb0 t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
enough(G:qbb o ev rec u/\Yak u bs pl rows n bo arr tx log builder msg fence first/\Yb0 u bs tx).
{ destruct G as(G1&G2&G3);split;[exact(Yho o u t ev rec EndFrame G1)|split]; [exact(Ycu u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(Yek u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiBh en fin o ev rec bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr(Yho o s en ev rec eq_refl Ix) (Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(Yek s en _ _ eq_refl Idx)WCall)as(I1&I2&I3).
split;[exact(Yho o fin u ev rec Inner I1)|split]; [exact(Ycu fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(Yek fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Ix(conj RM Idx)).
Qed.
End Q5E.
Module Q27.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qfa QiD Qs6 Qas Qgu QZ QT QU QoG Qco Qaa Qap Qc0 Qah QrX Qf8 QaV Qbo QQA Q5E Qj7 Qs4 Qql Qsl QdE QQ QbF Qfx Qac Qai QJ Qec QgY Qbj QY QaJ QkB QN Qkc Qat QG QcU Qad Qab QHe QYn Qfp Qjr.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiBj {F}(s t o:state 64 F)ev rec stmt fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap(Bw&Buf)Step Flow.
exact(conj(YOV s t o ev rec stmt fuel r Check M Fr Gap Bw Step Flow) (proj2(Ytd stmt s t ev rec fuel r Check M Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
Qed.
Lemma YiBk {F}(o s t:state 64 F)ev rec:Yj t=Yj s ->qbb o ev rec s/\Yl s ev 112=Yl o ev 112 ->qbb o ev rec t/\Yl t ev 112=Yl o ev 112.
Proof.
intros Frame(Q&Eq);split;[exact(Yho o s t ev rec Frame Q)|].
unfold Yl;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBl {F}(s t o:state 64 F)ev rec stmt fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yl s ev 112=Yl o ev 112 ->qbb o ev rec t/\Yl t ev 112=Yl o ev 112.
Proof.
intros Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiBj s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(Yhyh s ev rec Fr Gap(proj1(proj1 Q)))as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y56 stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.
Lemma YiBm {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:mapped s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->qbb o ev rec t/\Yak t bs pl rows n bo arr tx log builder msg fence first/\ Yb0 t bs tx/\locals t=locals s/\Yl t ev 112=Yl s ev 112.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiBi en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr(Yho o s en ev rec eq_refl Ix) (Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(Yek s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
assert(Slot:Yl t ev 112=Yl s ev 112).
{ unfold Yl;rewrite(f_equal memory Ft:memory t=memory z).
refine(YgEu en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body _ _).
change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(Yho o z t ev rec Ft I1)|split;[exact(Ycu z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(Yek z t _ _ Ft I3)|exact(conj Loc Slot)]]].
Qed.
Theorem YiBn input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yka(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true ->reached QG.entry_call start fb h ->Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->qbb h ev rec t/\Yl t ev 112=Yl h ev 112.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiBb _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBk h l1 t ev rec F1)].
destruct(YiBd _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBk h l2 l1 ev rec F2).
destruct(YiBg _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBk h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yeo(effect_function YcN 2)Yka=true/\ keeps_local(strlit "addr")Yka=true/\keeps_local(strlit "c")Yka=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBl u3 l3 h ev rec Yka 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBl u3 u4 h ev rec Yka 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(Ysa Yka u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Yka u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Yka,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(Yka,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(YiBm u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBk h last l3 ev rec Ft).
pose proof(Yho h u5 en ev rec eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yet en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfyM input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Kept:Yl z ev 112=Yl en ev 112).
{ refine(Y7G input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen _ _ U P Body ltac:(lia));rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YiBl u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(Yho h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End Q27.
Module QUa.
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
Import QgA QiD Qb1 QaF Qap QaG QbD Qah Q27 QQA Qj7 QdE QQ QbF Qbc QeU Qac QhV Qai QJ QY QN Q1C QJ8 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YU9(a:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first aa ak,Ygl a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak/\ Yff a bs pl rows n bo arr tx log builder msg fence first.
Lemma YiBo(a:S)ev rec bs pl rows n bo arr tx log builder msg fence first:Ym3 bs pl rows n bo arr tx log builder msg fence first a ->YaE a ev rec ->YkS a ->YU9 a ev rec.
Proof.
intros(e&r&aa&ak&_&_&_&L)St Core.
pose proof L as((E&R&_) &T&_).
pose proof St as((A&B&_) &_).
unfold YF in E,A;rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak.
exact(conj L(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)).
Qed.
Theorem YiBp input ctxt s0 k lower(a u:S)ev rec op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YU9 a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YDf)by(destruct Which as[->| ->];cbn;tauto).
refine(Yhz0 a u ev rec op Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YVX h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->| ->].
- exact(proj1(YiBn input ctxt s0 k _ YBD h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia))).
- exact(proj1(YiBn input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QUa.
Module QcNn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qfa QiD Qas Qgu QT QU QoG Qan Qaa Qc0 Qah QrX Qf8 QaV Qbo Q27 QQA Qj7 Qs4 QYc QdE QQ QbF Qba Qfx Qac Qai QJ Qec QgY QY QN Qkc QG Qad QZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Theorem YiBq input ctxt s0 k fb chg T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true ->Yeo(effect_function YcN 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yaj bs tx ->reached QG.entry_call start fb h ->Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->qbb h ev rec t/\Yl t ev 112=Yl h ev 112.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiBb _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBk h l1 t ev rec F1)].
destruct(YiBd _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBk h l2 l1 ev rec F2).
destruct(YiBg _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBk h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBl u3 l3 h ev rec chg 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBl u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(YiBm u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBk h last l3 ev rec Ft).
pose proof(Yho h u5 en ev rec eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yet en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi3x input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (Yek u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz&Kept).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiBl u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(Yho h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End QcNn.
Module QcNo.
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
Import Qb1 QV9 QaF Qap QbD Qah Qzs QbFM QUa QQA Qj7 QcNn QQ QbF Qbc Qac Qai QJ QY QN Q1C QJ8 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiBr input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 59)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YU9 a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 59 YDf)by(cbn;tauto).
refine(Yhz0 a u ev rec 59 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YVX h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj1(YiBq input ctxt s0 k _ YAy size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QcNo.
Module QmT.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QgA QbSb Qgd BBCopy QcE Qgr QaF Qcm FrameIterationWork Qa3 QbS Qam QaI Qcj QUa Qul Qbp QaP QaH QkJ QhV Qay QJ Qec QN QDh QG Qao QmN Qr6 QpS.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YiBs(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->YkS(dec_clock x).
Lemma YiBt start lower:YiBs start lower ->Yi8g start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Eop))).
Qed.
Lemma YiBu start lower byte:Ynp start lower ->YiBs start lower -> (byte=49 \/byte=63) ->dispatch_ready byte YU9 start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiBo a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yx2(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl) (Yek(dec_clock x)a _ _ eq_refl I)))).
Qed.
End QmT.
Module Qfw.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QgA QbSb Qgd BBCopy QcE Qgr QaF Qcm FrameIterationWork Qa3 QbS Qam QaI Qcj QUa Qul Qbp QaP QaH QkJ QhV Qay QJ Qec QN QDh QG Qao QmN Qr6 QmT.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Definition YVE(extra:list N)(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (List.In(w2n op)extra \/w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->YkS(dec_clock x).
Lemma YiBv extra start lower:YVE extra start lower ->YiBs start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror Eop)).
Qed.
Lemma YiBw extra start lower byte:Ynp start lower ->YVE extra start lower ->List.In byte extra ->dispatch_ready byte YU9 start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiBo a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yx2(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl) (Yek(dec_clock x)a _ _ eq_refl I)))).
Qed.
End Qfw.
Module QcNp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qjr QgA Qfa QiD QbYl QI5 QbYk QM7 QbIM QbYo Qas Qgu QZ QT QU QoG QeY Qb1 Qan Qco QaF Qaa Qap QaG Qc0 QbD Qah QrX Qf8 QaV Qfp Qbo Q27 QQA Qj7 Qs4 Qsl QdE QQ QbF Qfx Qac QhV Qai QJ Qec QgY Qab QP3 QQz Qbj QY QaJ QN Qkc Qat QJ8 QG QaT QbE Qad QbIR QYc QV9 Qul Qx1 Qaz Qzs Qba Qbb8.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiBx {F}(o s t:state 64 F)ev rec msg:Yj t=Yj s ->qbb o ev rec s/\Yl s msg 32=Yl o msg 32 ->qbb o ev rec t/\Yl t msg 32=Yl o msg 32.
Proof.
intros Frame(Q&Eq);split;[exact(Yho o s t ev rec Frame Q)|].
unfold Yl;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiBy {F}(s t o:state 64 F)ev rec stmt fuel r msg:w2n(msg+n2w 32)%w+8<=scratchStart ->Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yl s msg 32=Yl o msg 32 ->qbb o ev rec t/\Yl t msg 32=Yl o msg 32.
Proof.
intros Low Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiBj s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(YYo s ev rec _ Fr Gap(proj1(proj1 Q))Low)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y56 stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.
Lemma YiBz {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:mapped s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Ygz t tx(YE bs) /\Ygc s t tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr C E Post.
destruct N as(Fr&_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
split.
{ apply(Yj5 z t _ _ Ft).
refine(YffJ en z ev bs pl rows n bo arr tx log builder msg fence first _ a(ev+n2w 240)%w c rv Fr(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2 LF))) (Yj5 s en _ _ eq_refl(proj1(proj2(proj1 LH))))M Act S168 S152 eq_refl eq_refl Body). }
destruct(YgQn s t en z _ _ eq_refl Ft(YgQp en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YgX s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybv _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yl s msg 152=Word(Yo item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgQY s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
Theorem YiC0 input ctxt s0 k fb T chg(ext:bool)h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->Yaj bs tx ->reached QG.entry_call start fb h ->Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n YG<=w2n bs ->qbb h ev rec t/\Yl t msg 32=Yl h msg 32.
Proof.
intros D start Shape Ct(Cc&Ka&Kc)Order Root Bh U P Run Good Low Sponge.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhzI h msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj(proj1(proj1(proj2(proj2(proj2 Bh)))))Sponge). }
assert(Safe:YO2 ev(msg+n2w 32)%w).
{ pose proof(proj1(proj1 Bh))as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
split;[intro Same;rewrite Same,Yq in Below by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiBa _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r msg 32 Safe Ms S0 Bh Run Good)as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBx h l1 t ev rec msg F1)].
destruct(YiBc _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBx h l2 l1 ev rec msg F2).
destruct(YiBf _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S2 B2 R2 Good)as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBx h l3 l2 ev rec msg F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBy u3 l3 h ev rec chg 2 _ msg Below Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBy u3 u4 h ev rec chg 2 None msg Below Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(YiBm u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
destruct(YiBz u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as(Cache&Slot5&_).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBx h last l3 ev rec msg Ft).
pose proof(Yho h u5 en ev rec eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yet en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct ext.
{ assert(RmEn:=Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5).
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Visit.
pose proof(Yek u5 en _ _ eq_refl Idx5)as Reads.
pose proof(Yi3y input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D Visit U P ltac:(lia)Sponge Fr Gap Ien RmEn Reads Order Kaddr Key Body)as Iz.
pose proof(proj1(YgVO input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D Visit U P ltac:(lia)Sponge RmEn(Yj5 u5 en _ _ eq_refl Cache)Reads Order Kaddr ltac:(rewrite Off;change(w2n Yy)with scratchStart;lia)ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia)Body))as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiBy u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(Yho h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))). }
pose proof(YfyM input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(YgQg input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5))as Records.
pose proof(proj1(proj2 Records))as Kept.
exact(YiBy u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(Yho h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
Theorem YiC1 input ctxt s0 k lower(a u:S)ev rec op bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63 \/op=59) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first a ->YkS a ->w2n YG<=w2n bs ->Yl u msg 32=Yl a msg 32.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YF in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhzI a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YDf)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(YYo a ev rec _ Fr Gap St Below)as(_&Hand&_).
pose proof(YcS a ev rec St)as Floor0.
refine(YZu Yz a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YVX h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yl t msg 32=Yl h msg 32).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof Rm as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Ch:Yeo(effect_function YcN 2)Yka=true/\ keeps_local(strlit "addr")Yka=true/\keeps_local(strlit "c")Yka=true)by(vm_compute;repeat split;reflexivity).
destruct Which as[->|[->| ->]].
- exact(YiC0 input ctxt s0 k _ YBD Yka false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- exact(YiC0 input ctxt s0 k _ hash_tail Yka false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiC0 input ctxt s0 k _ size_tail YAy true h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct(conj Cc(conj Ka Kc))Order Site Bh U P Body Good ltac:(lia)Sponge). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
refine(Y1d t ev rec _ _ Below Stack _).
unfold Yl in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
exact Slot.
Qed.
End QcNp.
Module QcNq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qgu QT Ql5 Qap Qbo Q27 Qj7 Qs4 QQ QJ QN QZ Qaa QcNp QM7 Qab Qfa Qfx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
  Definition YiC2(ev msg ptr:word 64)off:= (ptr=ev/\off=112) \/ (ptr=msg/\off=32/\w2n(msg+n2w 32)%w+8<=scratchStart).
Lemma YiC3 ev msg ptr off:YH ev ->YiC2 ev msg ptr off ->YO2 ev(ptr+n2w off)%w.
Proof.
intros(Floor&Top&_)Which;change scratchEnd with 2965299200 in Top.
assert(E:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Which as[(-> & ->)|(-> & -> &Low)].
- split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !E in Same by lia|rewrite E by lia];lia.
- split;[intro Same;rewrite Same,E in Low by lia|];lia.
Qed.
Lemma YiC4 {F}(o s t:state 64 F)ev rec ptr off:Yj t=Yj s ->qbb o ev rec s/\Yl s ptr off=Yl o ptr off ->qbb o ev rec t/\Yl t ptr off=Yl o ptr off.
Proof.
intros Frame(Q&Eq);split;[exact(Yho o s t ev rec Frame Q)|].
unfold Yl;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.
Lemma YiC5 {F}(s t o:state 64 F)ev rec stmt fuel r msg ptr off:YiC2 ev msg ptr off ->Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yl s ptr off=Yl o ptr off ->qbb o ev rec t/\Yl t ptr off=Yl o ptr off.
Proof.
intros[(-> & ->)|(-> & -> &Low)].
- exact(YiBl s t o ev rec stmt fuel r).
- exact(YiBy s t o ev rec stmt fuel r msg Low).
Qed.
End QcNq.
Module QcNr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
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
Import Qfa Qbf QiD QbIS Qas QU QaV QQA Qj7 Qs4 QSo QAB QQ QQR QeU Qac Qon QJ Qab Qaj QN QM7 QZ Qap QcNq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiC6 {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r ptr ofs:YiC2 ev msg ptr ofs ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t ptr ofs=Yl s ptr ofs) \/exists u last w,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ptr ofs=Yl s ptr ofs/\locals u=locals s|+ (key,w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Watch Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yir body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yl z ptr ofs=Yl s ptr ofs).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y5W s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(YiC3 ev msg ptr ofs Fr Watch). }
assert(Se:YcN(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YX5 body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yho o z t ev rec Ft Iz)|unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(Yho o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YiC7 {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r ptr ofs:YiC2 ev msg ptr ofs ->arithmetic_reader 5 f=true ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\Yl t ptr ofs=Yl s ptr ofs) \/exists u last w,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ptr ofs=Yl s ptr ofs/\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Watch Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=fun y:state 64 F=>Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b y/\Yl y ptr ofs=Yl s ptr ofs).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx(B&P);split;[exact(YiBe o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|unfold Yl;rewrite(f_equal(@fst _ _)Ex:memory y=memory x);exact P]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Bs eq_refl)Entry Body Fl0)as(Qz&Slot).
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
- right;exists(set_var key v(set_locals(locals s)z)),last,v.
exact(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(YVX o z(set_var key v(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail Ft)))))).
- left;split;[exact(Yho o z t ev rec Ft(proj1(proj2 Qz)))|unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact Slot].
Qed.
Theorem YiC8 {F}(h t:state 64 F)q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:YiC2 ev msg ptr ofs ->mapped h ->Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yah r -> (qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs) \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ptr ofs=Yl h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Watch Ms Bh Run Good.
pose proof(YiC3 ev msg ptr ofs(proj1(proj1 Bh))Watch)as Safe.
set(Post:=fun t:state 64 F=> (qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs) \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ Yl u ptr ofs=Yl h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yj t=Yj last).
change(Post t).
assert(Back:forall x y,Yj y=Yj x ->Post x ->Post y).
{ intros x y Frame[Done|(u&last&c&A&M&I&Ptr&D&C&E&Eq)].
- left;exact(YiC4 h x y ev rec ptr ofs Frame Done).
- right;exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YiC6 _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S0 Bh Run Good)as[Done|(u1&l1&v1&S1&M1&B1&P1&L1&R1&F1)];[left;exact Done|].
apply(Back _ _ F1).
destruct(YiBc _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&P2&A2&_&R2&F2).
apply(Back _ _ F2).
rewrite P1 in P2.
destruct(YiC6 _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S2 B2 R2 Good)as[Done|(u3&l3&v3&S3&M3&B3&P3&L3&R3&F3)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P2))|].
apply(Back _ _ F3).
rewrite P2 in P3.
destruct(YiC6 _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S3 B3 R3 Good)as[Done|(u4&l4&v4&S4&M4&B4&P4&L4&R4&F4)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P3))|].
apply(Back _ _ F4).
rewrite P3 in P4.
destruct(YiC6 _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S4 B4 R4 Good)as[Done|(u5&l5&v5&S5&M5&B5&P5&L5&R5&F5)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P4))|].
apply(Back _ _ F5).
rewrite P4 in P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YiC7 _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r ptr ofs Watch Ar6 Ms S5 B5 R5 Good)as[Done|(u6&l6&v6&S6&M6&B6&P6&L6&R6&F6)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P5))|].
apply(Back _ _ F6).
rewrite P5 in P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YiC7 _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r ptr ofs Watch Ar7 Ms S6 B6 R6 Good)as[Done|(u7&l7&v7&S7&M7&B7&P7&L7&R7&F7)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P6))|].
apply(Back _ _ F7).
rewrite P6 in P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YiC7 _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r ptr ofs Watch Ar8 Ms S7 B7 R7 Good)as[Done|(u8&l8&v8&S8&M8&B8&P8&L8&R8&F8)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P7))|].
apply(Back _ _ F8).
rewrite P7 in P8.
destruct(YiBf _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S8 B8 R8 Good)as[Done|(u9&l9&v9&S9&M9&B9&P9&L9&R9&F9)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P8))|].
apply(Back _ _ F9).
rewrite P8 in P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YiC7 _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r ptr ofs Watch Ar10 Ms S9 B9 R9 Good)as[Done|(u10&l10&v10&S10&M10&B10&P10&L10&R10&F10)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P9))|].
apply(Back _ _ F10).
rewrite P9 in P10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact B10|split;[exact P10|]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QcNr.
Module QcNs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbIM Qas QZ QT Qqq QU Qco Qaa QbD QQA Q5E Qs4 QdE QyM QQ Qec QgY Qaj Qbj QkB QN Qkc Qat QcU Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiC9 {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:YZ s ->mapped s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->locals t=locals s/\YZ t/\(forall i,i<280 ->Yl t ev i=Yl s ev i) /\(Yad s ev ->Yad t ev) /\exists aa ak,Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N&Ix&LF&LH).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Setup:Ygs s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(Yft s ev rec(proj1(proj1 Ix)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YiBi en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr(Yho o s en ev rec eq_refl Ix) (Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl(Yek s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact Loc|].
pose proof(Yho o z t ev rec Ft I1)as Jt.
pose proof(Ype s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(Yff6 en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz&High&Buf&Hz).
split;[exact(proj1(Ype z t ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yl;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;lia. }
split;[intros b0;exact(proj2 Jt)|].
destruct Sz as(_&_&St&_&aa&ak&Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(YgQ z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz(f_equal(@Yx _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End QcNs.
Module QcNt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo QbIM Qas Qgu QZ QU Qaw Qc0 Qah QrX QaV Qbo QQA Qj7 QcNr QcNs QdE QQ QbF Qfx Qac Qai QJ Qab Qbj QY QN QG Qar QcNq QcNp.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiCA input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:YiC2 ev msg ptr ofs ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t -> (qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs) \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\YZ u/\ Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u/\ Yl u ptr ofs=Yl h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros Watch D start Root Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YiC8 h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch Ms Bh Run0 Good)as[Done|(u3&l3&c&S3&M3&B3&Ptr3&A3&C3&R3&F3)];[left;exact Done|].
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;exact(YiC4 h l3 t ev rec ptr ofs F3(YiC5 u3 l3 h ev rec Ye7 2 _ msg ptr ofs Watch Cc M3 Fr Gap I3 E Lf Ptr3)). }
destruct(YiC5 u3 u4 h ev rec Ye7 2 None msg ptr ofs Watch Cc M3 Fr Gap I3 E Logic.I Ptr3)as(I4&Ptr4).
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YiC9 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Keep:Yl u5 ptr ofs=Yl u4 ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)].
- exact(High5 112 ltac:(lia)).
- exact(proj1(proj2(YiBz u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5))). }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(eq_trans Keep Ptr4)(conj A5(conj R5 F3))))))).
Qed.
End QcNt.
Module QcNu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZ Qi9 Qaa QbD QAb QQA Qql QdJ Qj6 QQ Qhq QJ QN Qdu QG Qar QcNq.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiCB {F}(start x t o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ptr ofs:YiC2 ev msg ptr ofs ->let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b t/\ Yad t ev/\YZ t/\Yl t ptr ofs=Yl x ptr ofs.
Proof.
intros Watch site Cs Root M(N& (Xx&Bf0) & (_&Links) &Handles)Bf Ba Enter Body.
destruct N as(Fe&Gap);pose proof(conj Fe Gap)as N.
destruct(YHO start x t o site ev rec args Ydm ls rt _ Cs Root(conj eq_refl eq_refl)M Fe Gap(conj Xx(conj Bf Ba))Enter Body Logic.I)as(Xt&Bt&At).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
2:{ split;[exact Bt|split;[exact At|]].
destruct Watch as[(-> & ->)|(-> & -> &Below)];[|exact(Low _ Below)].
unfold Yl;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(conj Xt Bt)|]].
- split;[split;[exact(proj1 Sz)|]|exact(YVZ x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(YAQ x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yl;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcNu.
Module QcNv.
Import asm.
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
Import Qjr Qx1 QiD Qas QT QU QbIO QbIP Qan Qah Qf8 Qj7 Qs4 Qul QQ QbF Qba Qbc Qac Qai QJ Qec QgY QY Qajk QaJ QN Qkc QG Qaz Qak Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem YiCC input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Gap Ix RM C Idx Order Addr High Fit Run addr Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yho o ex en ev rec eq_refl Ix)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y7G input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(YffF input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YdcM en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QcNv.
Module QcNw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo QbTO Qas QZ QT QU QoG Qi9 Qan Qaa Qah QaV QQA Qj7 QcNt QcNu Qs4 QcNv QYc QQ QbF Qba Qac Qai QJ Qab Qaj Qbj QY QN QG QdU Qak Qar Qad QcNq Qbb8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiCD input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ptr ofs:YiC2 ev msg ptr ofs ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start fb h ->Yaj bs tx ->Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t -> (qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs) \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last,reached fb h YAi u/\mapped u/\qbb h ev rec u/\Yl u ptr ofs=Yl h ptr ofs/\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros Watch D start fb Root Order Bh Sponge U P Run Good Low.
pose proof Bh as(N&_).
destruct N as(Fr&Gap).
destruct(YiCA input ctxt s0 k Ytf h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch D Root Bh U P Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Ba&Bx&Ptrx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(YiCB start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ptr ofs Watch C Hit M Bx(proj2(proj1(proj2 Bx)))Ba Ent Eval)as(By&Bfy&Bay&Ptry).
pose proof(YVX h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YVX h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&Ien&_& (RMen&Cache&Idx) &_).
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(reached_trans _ _ _ _ _ _ Root In)as HitCode.
destruct(Yi3x input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge Fr Gap Ien RMen Idx Order Kaddr(or_introl(conj Hi Fit))Body)as(Iz&Upper).
assert(Ptrz:Yl z ptr ofs=Yl en ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)];[exact Upper|].
exact(proj1(YgVO input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge RMen Cache Idx Order Kaddr Hi Fit Body)). }
pose proof(YiCC input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D HitCode U P ltac:(lia)Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;apply Cells.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Ptr5:Yl u5 ptr ofs=Yl h ptr ofs).
{ unfold Yl;rewrite(f_equal memory Frame:memory u5=memory y);exact(eq_trans Ptry Ptrx). }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next) (conj(Yho h z u ev rec eq_refl Iz)(conj(eq_trans Ptrz Ptr5)(conj Tail(eq_trans F Ft)))))).
Qed.
End QcNw.
Module QcNx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo Q7W QrV Qgu QT Ql5 Qap QbD QbOQ QaV Qbo Qj7 Qs4 QQ Qac Qaq QJ QbK Qaj QN Qkc Qak QZ Qaa QcNq.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YiCE {F}(x z h:state 64 F)ev rec args p ls rt r msg ptr ofs:YiC2 ev msg ptr ofs ->panSem.code x=Yi ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec z/\Yl z ptr ofs=Yl x ptr ofs.
Proof.
intros Watch Cy Fr Gap(Bank&Buf)Span En Body Flow.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1 Bank))as(sp&Top&_&Bound).
destruct(proj1(proj1 Bank))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
split.
2:{ unfold Yl;apply W;destruct Watch as[(-> & ->)|(-> & -> &Low)];[right|left;lia].
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YDV h x z ev rec Fr Gap _ _ Bank Buf).
- intros k _;rewrite G;reflexivity.
- intros addr A;apply W;right;lia.
Qed.
Lemma YiCF {F}(x z h:state 64 F)ev rec r msg ptr ofs:YiC2 ev msg ptr ofs ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->Yl x ptr ofs=Yl h ptr ofs -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->qbb h ev rec z/\Yl z ptr ofs=Yl h ptr ofs.
Proof.
intros Watch M Fr Gap B Ptr0 Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun y:state 64 F=>qbb h ev rec y/\Yl y ptr ofs=Yl h ptr ofs).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)by(intros s t E _ _(H&Ptr);split;[exact(YqP h s t ev rec E H)|unfold Yl;rewrite(f_equal(@fst _ _)E:memory t=memory s);exact Ptr]).
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Ptr)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YiCE u y h ev rec args p ls rt o msg ptr ofs Watch(proj1(path_mapped _ _ _ _ M At))Fr Gap I(Span site args u At Here(proj2 I))Entry Body Flow)as(Q&Eq);exact(conj Q(eq_trans Eq Ptr)). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)(conj B Ptr0)E Lf).
- destruct(Guard _ _(reached_root _ _)(conj B Ptr0)E Logic.I)as(Q&Ptr).
exact(YiC5 y z h ev rec copy_pc 3 r msg ptr ofs Watch ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)Fr Gap Q R Lf Ptr).
Qed.
End QcNx.
Module QcNy.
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
Import BBCopy QbTT QbTU Qb1 QaF Qap QbD Qah Qzs QbFM QUa QQA Qj7 QcNw QcNx QQ QbF Qbc Qac Qai QJ QY QN Q1C QJ8 QG.
Import QT QZ QaV QQz QYn QeY Qab QdX Qan QcNq QgA QhV QP3 QdE QeU QaG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiCG input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YeD a ->Ygl a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ->Yff a bs pl rows n bo arr tx log builder msg fence first ->YiC2 ev msg ptr ofs ->qbb a ev rec u/\Yl u ptr ofs=Yl a ptr ofs.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready L LH Watch.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 60 YDf)by(cbn;tauto).
assert(Handler:forall h t r,reached Yz a(Yh(YuP 60))h ->Yj h=Yj a ->evaluate(Yh(YuP 60),h)=(r,t) ->Yah r ->qbb a ev rec t/\Yl t ptr ofs=Yl a ptr ofs).
{ intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Bh:Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YVX h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yl t ptr ofs=Yl h ptr ofs).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct(YiCD input ctxt s0 k h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs Watch D Site Order Bh Floor U P Body Good ltac:(lia))as[Done|(Warm&Code&x&last&Visit&Mx&Ix&Ptr&Tail&Frame)].
- exact Done.
- apply(YiC4 h last t ev rec ptr ofs Frame).
destruct(YiCF x last h ev rec r msg ptr ofs Watch Mx Fr Gap Ix Ptr(Y9I a ev rec M Fr Gap St Pb Ready h E(YgEQ h ev(proj1 Mh)Warm Code)x Visit)Tail Good)as(Q&Slot);exact(conj Q Slot). }
destruct Final as(((Stack&Obs) &Buf) &Slot);split.
2:{ unfold Yl;rewrite<-(f_equal memory E:memory h=memory a);exact Slot. }
refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
}
split.
- refine(Yhz0 a u ev rec 60 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good;exact(proj1(Handler h t r At E Body Good)).
- assert(Hand:Yfq ev rec(ptr+n2w ofs)%w).
{ destruct Watch as[(-> & ->)|(-> & -> &Lo)].
- exact(proj1(proj2(Yhyh a ev rec Fr Gap St))).
- exact(proj1(proj2(YYo a ev rec _ Fr Gap St Lo))). }
refine(YZu Yz a a u ev rec 60 _ Byte(reached_root _ _)Fetch M Fr Gap(YcS a ev rec St)Hand _ Run).
intros h t r At E Body Good.
destruct(Handler h t r At E Body Good)as(((Stack&Obs) &Buf) &Slot).
unfold Yl in Slot;rewrite<-Slot.
destruct Watch as[(-> & ->)|(-> & -> &Lo)].
+exact(proj2(proj2(Yhyh t ev rec Fr Gap Stack))).
+exact(Y1d t ev rec _ _ Lo Stack eq_refl).
Qed.
Theorem YiCH input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YeD a ->YU9 a ev rec ->qbb a ev rec u/\Yl u ev 112=Yl a ev 112.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
exact(YiCG input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ev 112 D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_introl(conj eq_refl eq_refl))).
Qed.
Theorem YiCI input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->YeD a ->eval a Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Ym3 bs pl rows n bo arr tx log builder msg fence first a ->YkS a ->w2n YG<=w2n bs ->Yl u msg 32=Yl a msg 32.
Proof.
intros D start U P Root Ready Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YF in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YhzI a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
exact(proj2(YiCG input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak msg 32 D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_intror(conj eq_refl(conj eq_refl Below))))).
Qed.
Theorem YiCJ input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YeD a ->YU9 a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head.
exact(proj1(YiCH input ctxt s0 k lower a u ev rec D U P Root Fetch Run Low St Pb Fr Gap Ready Head)).
Qed.
End QcNy.
Module QcNz.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNz.
Module QcO0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcO0.
Module QcO1.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcO1.
Module QcO2.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QJ QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcO2.
Module QcO3.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import BBCall BBCopy Qgr FrameIterationWork Qa3 Qbp QaP QaH QJ QN QmN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcO3.
