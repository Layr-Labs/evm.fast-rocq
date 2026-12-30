From Candidate Require Import ProofBatch0098 ProofBatch0096 ProofBatch0058 ProofBatch0054 ProofBatch0000 ProofBatch0010 ProofBatch0023 ProofBatch0007 ProofBatch0063 ProofBatch0062 ProofBatch0034 ProofBatch0036 ProofBatch0086 ProofBatch0025 ProofBatch0121 ProofBatch0040 ProofBatch0024 ProofBatch0013 ProofBatch0012 ProofBatch0046 ProofBatch0002 ProofBatch0085 ProofBatch0001 ProofBatch0003 ProofBatch0039 ProofBatch0055 ProofBatch0045 ProofBatch0090 ProofBatch0092 ProofBatch0018 ProofBatch0070 ProofBatch0089 ProofBatch0035 ProofBatch0014 ProofBatch0067 ProofBatch0057 ProofBatch0081 ProofBatch0022 ProofBatch0084 ProofBatch0011 ProofBatch0056 ProofBatch0021 ProofBatch0095 ProofBatch0006 ProofBatch0080 ProofBatch0044 ProofBatch0009 ProofBatch0097 ProofBatch0004 ProofBatch0072 ProofBatch0059 ProofBatch0100 ProofBatch0075 ProofBatch0051 ProofBatch0047 ProofBatch0073 ProofBatch0037 ProofBatch0107 ProofBatch0077 ProofBatch0083 ProofBatch0042 ProofBatch0101 ProofBatch0076 ProofBatch0053 ProofBatch0028 ProofBatch0032 ProofBatch0029 ProofBatch0068 ProofBatch0064 ProofBatch0082 ProofBatch0091 ProofBatch0069 ProofBatch0065 ProofBatch0116 ProofBatch0119 ProofBatch0117 ProofBatch0118 ProofBatch0099 ProofBatch0026 ProofBatch0043 ProofBatch0052 ProofBatch0049 ProofBatch0120 ProofBatch0110 ProofBatch0106 ProofBatch0108 ProofBatch0066 ProofBatch0038 ProofBatch0041 ProofBatch0078 ProofBatch0111.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module Q6i.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Import QcLu QPD Q3h.
Import Qae Qdv Qbh QakL QaG QaL QUH Q4s QadZ Qbt QbX Qqv Qbe QE0.
Definition Yi5Q {F}(x:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
YdR x bs pl rows n bo arr tx log builder msg fence first.
Section Sender.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>Yi5Q x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yi5R(x y:state 64 F):Yl y=Yl x ->P x ->P y.
Proof.
intros E(V&I);split;[rewrite(f_equal(@globals _ _)E:globals y=globals x);exact V|exact(Yfp x y _ _ _ _ _ _ _ _ _ _ _ _ E I)].
Qed.
Lemma YFg(s t:state 64 F):P s ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros(V&Rt&Cache&Idx)Keys Ev D B Keep.
split;[now rewrite Ev|].
pose proof Rt as(hp&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
assert(Hp:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[apply(YVH s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H Hp Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(YdgD s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]].
Qed.
Hypothesis Fe:YH ev.
Lemma Yi5S a i:w2n a+8<=scratchStart ->i<=280 ->a<>(ev+n2w i)%w.
Proof.
intros L H ->;pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq in L by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi5T x y a e:Yvv[72;184]a e=true ->P x ->evaluate(panLang.Store a e,x)=(None,y) ->P y.
Proof.
intros Sq I Run;pose proof(proj1 I)as Ev.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YFg x y I);try assumption;try solve[rewrite(proj2(Ybl _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run))).
apply(Yi5S addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yi5U x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->mapped x ->P x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->P y.
Proof.
intros K M I Enter Run;pose proof(proj1 I)as Ev;pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(en:=set_locals ls(dec_clock x))in*.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YdFn en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
apply(YFg x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:Ye0(Yi guestFn_charge_gas)en addr).
{ apply(YBO(Yi guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 M)Ev(Yy0[]0 eq_refl) (Ywq[]_ eq_refl)eq_refl).
intros i In;apply(Yi5S addr i Low);cbn in In;intuition lia. }
exact(Yg3(Yi guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)QUH.charge_lookup Found)as ->.
pose proof(YfZe en y _(proj1 M)Run)as G.
apply(YFg x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A&K&W).
apply(YGH en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(Yi5S addr i Low);cbn in In;intuition lia.
Qed.
End Sender.
End Q6i.
Module QBm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH QkL QbW5 QY QT QZ Qap QaL QaG QbU Qbt QUH QQ Q6i Q4s QJ Qah QaI Qm3 QaR QN QadZ Qdv Qae Qam QaW QbX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
 
Definition Y77 {F}(s t:state 64 F) (ev:word 64):=memaddrs t=memaddrs s/\be t=be s/\
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory t a=memory s a).
Lemma YRf {F}(s t:state 64 F)ev:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Y77 s t ev.
Proof.
intros E D B;refine(conj D(conj B(conj _ _))).
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
Qed.
Lemma Yi5V {F}(s t u:state 64 F)ev:Y77 s t ev ->Y77 t u ev ->Y77 s u ev.
Proof.
intros(D&B&K&W)(D' &B' &K' &W').
refine(conj(eq_trans D' D)(conj(eq_trans B' B)(conj _ _))).
- intros k In;exact(eq_trans(K' k In)(K k In)).
- intros k In;exact(eq_trans(W' k In)(W k In)).
Qed.
Theorem Yi5W {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(hp&old&fresh&warm&Hp&Al&Lim&O1&O2&O3&O4&O5&Bs&Ts&Rb&Rt&Rm&G&Nd&Own)Dom Be Keys Keep.
assert(SS:w2n Yz=scratchStart)by(reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yo;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf2Q s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Yf2R s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf2R s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf2R s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.
Lemma YBT(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Y77 s t ev ->Ylw s t ev msg/\YeT s t bs tx msg fence first.
Proof.
intros(hp&_&_&_&_&_&Hi&_&_&_&Msg&Fit&_)(D&B&K&W).
split.
- split;[unfold Yj;apply W;left|intros a A;exact(W a(or_intror A))].
refine(N.le_trans _ _ _ _ Hi);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros owns R;exists owns;split;[exact(Yi5W s t bs tx msg fence first owns R D B K(fun a A=>W a(or_introl A)))|auto].
Qed.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi5X a i:w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->i<280 ->a<>(ev+n2w i)%w.
Proof. intros[L|H]Fit;[apply(Yi5S ev Fe a i L);lia|exact(YdFG ev a i H Fit)]. Qed.
Lemma Yi5Y(x y:state 64 F)a e:Yvv[72;184]a e=true ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->evaluate(panLang.Store a e,x)=(None,y) ->Y77 x y ev.
Proof.
intros Sq Ev Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _)));try assumption;try solve[rewrite(proj2(Ybl _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run))).
apply(Yi5X addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yi5Z(x y:state 64 F)f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Y77 x y ev.
Proof.
intros K M Ev Enter Run;pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(en:=set_locals ls(dec_clock x))in*.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YdFn en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:Ye0(Yi guestFn_charge_gas)en addr).
{ apply(YBO(Yi guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 M)Ev(Yy0[]0 eq_refl) (Ywq[]_ eq_refl)eq_refl).
intros i In;apply(Yi5X addr i Low);cbn in In;intuition lia. }
exact(Yg3(Yi guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)QUH.charge_lookup Found)as ->.
pose proof(YfZe en y _(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A&K&W).
apply(YGH en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(Yi5X addr i Low);cbn in In;intuition lia.
Qed.
End Writes.
End QBm.
Module QcLv.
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
Import QcLP QbI QMK QU7 Qhe QNP Qb6 QT QU QcLe QcLn QZ QaF Quu QQ QBm Q6i Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Lemma Yi5a input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi54 s ->QJ.entry_call s(strlit "is_account_alive")QU7.YnY b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi54(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&Order&ev&Fr&Ev) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4l input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor Order(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&_).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj(Yfp z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yca z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order _))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- exists ev;split;[exact Fr|].
change(YF z ev);unfold YF.
rewrite(Y5M en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
Qed.
Lemma Yi5b(s t:S)ev:Yi54 s ->YF s ev ->gas_step s t ev ->YZz s t ->Yi54 t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&Order&child&Fr&Ev)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Y77 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBT s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj _(conj(YR6 s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- exists ev;split;[exact Fr|unfold YF;rewrite G;exact Act].
Qed.
End QcLv.
Module QcLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QMK QU7 QNP QcLn QaF QQ Qbk Qj0 Qao Qjq QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition Yi5c ev(p:prog 64):=forall(s x:S)site args,mapped s ->YF s ev ->lreach p s site x ->YN site(strlit "account_deployable")args ->gas_step s x ev/\YZz s x/\args=QU7.YnY.
Lemma Yi5d ev k sh e q:~Ygag k ->Yi5c ev q ->Yi5c ev(Dec k sh e q).
Proof.
intros Ne Q s x site args M Act Route Here.
destruct(YlZ _ _ _ _ _ _ _ Route)as[[->_]|(v&_&_&Rest)];[contradiction|].
destruct(Q(set_var k v s)x site args M Act Rest Here)as(G&L&A).
split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma Yi5e ev p q:Ygaj ev p ->hasc(strlit "account_deployable")p=false ->Yi5c ev q ->Yi5c ev(Seq p q).
Proof.
intros Gas Free Q s x site args M Act Route Here.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&Run&Rest)]];[contradiction| |].
- exfalso;exact(YgF _ _ _ _ _ _ L Here Free).
- destruct(Gas s u None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Au:YF u ev)by(unfold YF;rewrite(proj1 G);exact Act).
destruct(Q u x site args(YQ _ _ _ _ Run M)Au Rest Here)as(H&L&E).
exact(conj(Ygai _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))E)).
Qed.
Theorem Yi5f ev:Yi5c ev Yi57.
Proof.
apply Yi5d;[unfold Ygag;intros[H|H];discriminate H|].
apply Yi5e.
- apply gas_if,Ygan;[apply Ygal;unfold Ygag;intros[H|H];discriminate H|apply Ygak].
- vm_compute;reflexivity.
- apply Yi5d;[unfold Ygag;intros[H|H];discriminate H|].
apply Yi5d;[unfold Ygag;intros[H|H];discriminate H|].
apply Yi5e;[apply Ygam;vm_compute;reflexivity|vm_compute;reflexivity|].
change(Yi5c ev(DecCall(strlit "deployable")One(strlit "account_deployable")QU7.YnY panLang.Skip)).
intros s x site args M Act Route Here.
destruct(YgU _ _ _ _ _ _ _ _ Route)as[(-> & ->)|(b&l&ty&val&z&_&_&_&_&Rest)].
+split;[split;[reflexivity|split;[reflexivity|split;[reflexivity|auto]]]|split;[unfold YZz;intros;reflexivity|exact(eq_sym(proj2 Here))]].
+exfalso;exact(YgF _ _ _ _ _ _ Rest Here eq_refl).
Qed.
End QcLw.
Module QcLx.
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
Import QbbZ QU7 QT QcLv Qkd QcLi QcLj QcLR QcLw QcLn QcLm QaJ Qbp QQ QbS Qab Qai Qj0 QJ Qjq Qaa QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Lemma Yi5g input ctxt s0 k lower(a u s:S)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->Yi53 s ev ->YTy(before_mark gc_m2 YgO)s(strlit "account_deployable")deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgaC,YgaG in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(Yi5a input ctxt s0 k lower w z b l ty val D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)
(Yi55 s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in*.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &_&_&_&_&_&child&_&Active).
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5f child q x site args Mq Active Rest Here)as(G&Names& ->).
apply Yi4u.
exact(Yi56 x(strlit "account_deployable")p ls rt(Yi guestFn_account_deployable)Mx(Yi5b q x child Post Active G Names)ltac:(vm_compute;reflexivity)Enter).
Qed.
End QcLx.
Module QZd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QmH QaA Q9j QkL Qxo Q7E QbW5 QbNh Qee QbbP QbbQ QPD Q8h Qbd QY QT QU QZ Qap QaF QgB QaH Qsi QQ Qfq Qa9 Qab QVS Qbs Qao QJ Qac Qah Qb9 QXZ Qain QaI QN Qas QaQ Qae Qbq QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi5h {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:YdR s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->Yd6 s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) &_& (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y7t hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybn s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya8 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaF])old YaF b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yet s bs pl rows n bo arr tx log builder msg fence first ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I&O)E D B;exact(conj(Yis s t bs pl rows n bo arr tx log builder msg fence first I E D B)(YdfQ s t bs msg E O)).
Qed.
Lemma Yi5i(s:S):ga_rt s ->Y6g s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&R&K&A).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact(conj R(conj(or_introl K)A)).
Qed.
Lemma YKy op(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:YH ev ->Yl h=Yl s ->Yao s bs pl rows n bo arr tx log buf msg fence first ->YcB bs tx msg fence first s ev ->(op=241 ->Ylw s pre ev msg) ->
(forall pm addr,Yj s ev 112=panSem.Word pm ->Yj s pm 32=panSem.Word addr ->Ycv bs tx msg fence first s addr ->Ycv bs tx msg fence first pre addr) ->exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0K ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj pre pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first pre addr.
Proof.
intros(Lo&Hi&_)E Tables(pm&addr&Ptr&Field&Key&Loc)Cells Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:op=241 ->Yj pre pm 32=Yj s pm 32).
{ intro Call;destruct(Cells Call)as(Low&High);destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yj in*;rewrite(f_equal memory E:memory h=memory s).
refine(conj Ptr(conj _(conj Field(conj(fun E=>eq_trans(Cell E)Field) (Pass pm addr Ptr Field Key))))).
destruct Loc as[->|Top].
- pose proof(Tables)as(hp&_&_&_&_&_&Hp&_&_&_&Msg&Fit&_).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply YdFG;lia|right;lia].
Qed.
Lemma Yi5j op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeC op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0K ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->exists addr,Ycv bs tx msg fence first x addr/\Ya(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Safe&Old&New&Key).
pose proof(binding_spine_path sender_site YgTY sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgZX h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeC op)=Some args).
{ rewrite(YgZd _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YTF]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YTF in Av;cbn[eval]in Av;rewrite(Ybe _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
specialize(New eq_refl);unfold Yj in New;rewrite New in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
exists addr;split;[exact Key|].
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
Lemma Yi5k op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeC op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0K ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->Y6g(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5j op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
assert(Phase:YGz true x tx addr).
{ destruct(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 x bs tx addr(proj2(proj2 Ix))(Yi5h x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YRx x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Arg.
Qed.
End QZd.
Module QcLy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY QT QAS QZ Qap QbU Qbt QaF Qh2 QaU QQ QBm QWG QjV QJ QN QeU QbX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Opaque evaluate guestAst Yh.
Definition creation_cells {F}(x z:state 64 F)ev:=Y77 x z ev/\Yj z ev 112=Yj x ev 112.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi5l i:i<280 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma creation_pop(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->creation_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter QAS.YeXj)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YCC en ev 16 M Fe E ltac:(lia)eq_refl)as(sp&Read).
destruct(YEH en z ev sp v E Read Body)as(G&_&W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yj;apply W;apply Yi5l;lia].
+rewrite G;auto.
+intros a Low;apply W;apply(Yi5X ev Fe a 16 Low);lia.
- pose proof(YO4 en z tag ex(proj1 M)Body)as Eq.
split;[exact(YRf x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.
Lemma creation_charge(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->creation_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(YbND(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YRf x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(Yi5Z ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in*.
unfold Yj;set(addr:=(ev+n2w 112)%w).
assert(Safe:Ye0(Yi guestFn_charge_gas)en addr).
{ apply(YBO(Yi guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 M)Ev(Yy0[]0 eq_refl) (Ywq[]_ eq_refl)eq_refl).
intros i In;apply Yi5l;cbn in In;intuition lia. }
exact(Yg3(Yi guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
End QcLy.
Module QcLz.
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
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH QHs QbbR Qbu3 Qcf Q8h Qo3 QJb QyR QY QT QcLy Qkh Qh7 QZ Qap Qbp QaF Qye QQw QaU QYH QpP Qyw QQ QeF Qi2 Qab QBm Qao QJ Qah QN QG Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma Yi5m {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->creation_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
- refine(conj D(conj B(conj _ _))).
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdFG;lia|apply YdFG;lia].
- unfold Yj;apply High;try(apply(Yi5l ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi5n {F}(x y z:state 64 F)ev:creation_cells x y ev ->creation_cells y z ev ->creation_cells x z ev.
Proof. intros(A&B)(C&D);exact(conj(Yi5V x y z ev A C)(eq_trans D B)). Qed.
Definition Yi5o f:=YhDg f||bool_decide(f=strlit "extend_memory").
Definition Yi5p:=before_mark account_mark(creation_prefix false).
Example account_initial_checked:Yj9(fun _=>false)(effect_function Yi5o 5)Yi5p=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi5q {F}(start e y:state 64 F)ev rec:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->evaluate(Yi5p,e)=(None,y) ->creation_cells e y ev/\rjbL e ev rec y.
Proof.
intros Cs Root M Fe Gap Ie Run.
set(o:=e).
set(Q:=fun x=>rjbL e ev rec x/\creation_cells e x ev).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E D B(I&L);split;[exact(rjbL_data e x z ev rec E I)|].
apply(Yi5n e x z ev L);split;[exact(YRf x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]. }
assert(I0:Q e)by exact(conj Ie(conj(YRf e e ev eq_refl eq_refl eq_refl)eq_refl)).
enough(Post:Q y)by exact(conj(proj2 Post)(proj1 Post)).
refine(YAp Yi5p e Q T _(Yo1 _ _ Q T Yi5o _ M 5)M(fun _=>false)_ _ account_initial_checked e None y(reached_root _ _)I0 Run Logic.I).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(YgQ account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)e)At Here)as(q&A&Hq).
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Root A Hq)as(w&V&Hw).
split;[exact(YFA start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)|].
exact(Yi5n e x z ev Len(Yi5m start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)). }
unfold YhDg in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(Yi5n e x z ev Len(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(Yi5n e x z ev Len(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros;discriminate.
Qed.
Lemma Yi5r {F}(start e x:state 64 F)ev rec site args:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->reached(creation_prefix false)e site x ->YN site(strlit "get_account")args ->creation_cells e x ev/\YF x ev.
Proof.
intros C Reach M Fe Gap I At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Q8h.binding_spine_path account_mark YgZg YXn _(proj1 YgZh)e x site(proj1 M)At Site)as Path.
destruct(YfJ _ _ _ _ _ Path)as(t&Run&Same).
destruct(Yi5q start e t ev rec C Reach M Fe Gap I Run)as(Fx& ((Sx&_) &_)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
- apply(Yi5n e t x ev Fx);split.
+refine(YRf t x ev(eq_sym Same)_ _).
*rewrite D,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
*rewrite B;exact(QQw.reached_byte_order _ _ _ _ At).
+unfold Yj;rewrite(f_equal fst Same:memory t=memory x);reflexivity.
- unfold YF;rewrite<-(f_equal snd Same:globals t=globals x);exact(proj1(proj1 Sx)).
Qed.
End QcLz.
Module QcM0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QmH QaA Q9j QkL Qxo Q7E QbW5 QbNh Qee QbbP QbbQ QPD Q8h Qbd QY QT QU QZ Qap QaF QgB QaH Qsi QQ Qfq Qa9 Qab QVS Qbs Qao QJ Qac Qah Qb9 QXZ Qain QaI QN Qas QaQ Qae Qbq QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QZd QcLz QbfJ QHs Q6i QBm QpP QG.
Lemma Yi5s(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)h ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->YdR h bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first h ev ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y6g(set_locals ls(dec_clock x)).
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter.
destruct(Yi5r start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKy 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylu bs tx msg fence first h x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjS h x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
assert(Phase:YGz true x tx addr).
{ destruct(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 x bs tx addr(proj2(proj2 Ix))(Yi5h x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YRx x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QcM0.
Module QcM1.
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
Import Qeb QaA Qbd QY QT QU QnK QZ QaH Qd6 QQ Qac Qoy Qbh QaI QN Qaq Qas QaQ Qae Qbq QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import Qlx QeQ Qcp Qb9 Qb8r Qsq Qa3.
Definition Yi5t {F}(s t:state 64 F)msg:=YjQ s msg 152 ->YjQ t msg 152.
Lemma Y4H {F}(s t:state 64 F)msg:Yl t=Yl s ->Yi5t s t msg.
Proof.
intros Frame L hp Ptr.
destruct(L hp ltac:(change(Yo(Yl s)hp);rewrite<-Frame;exact Ptr))as(r&Cell&Row).
exists r;split.
- exact(eq_trans(f_equal(fun x=>Yj x msg 152)Frame)Cell).
- exact(YhF s t hp r(f_equal memory Frame)(f_equal memaddrs Frame)(f_equal be Frame)Row).
Qed.
 
Lemma Yi5u {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yao t bs pl rows n bo arr tx log builder msg fence first ->memaddrs t=memaddrs s ->be t=be s ->Yj t msg 152=Yj s msg 152 ->
(forall r b len a,List.In r warm ->YZ r b len ->YB b len a ->memory t a=memory s a) ->Yi5t s t msg.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_)
(top&os&fs&ws&P&_&_&_&_&_&_&_&_&_&_&_&Ws&G&_)D B Field Keep Init h Ptr.
pose proof(Yc3 t h top Ptr P)as Eq;subst top.
destruct(Init hp H)as(r&S&Tr).
destruct(Ybn _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pr&q&po&Eq& (_&Slot) &_).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
change(Yj s msg 152=Word(Yx q))in Slot;rewrite S in Slot;injection Slot as Same.
pose proof(Ya8 s hp hp r q(proj1 Tr)(proj1(proj1 Gr q I))Same)as Id;subst q.
pose proof(Yeq s t hp r Tr D B(fun b len a=>Keep r b len a Iq))as Post.
destruct(Ybn _ _ _ _(Build_record_table 152 20 24 4)Ws(or_introl eq_refl))as(pre&item&rest&E& (_&Cell) &_).
change(Yj t msg 152=Word(Yx item))in Cell;rewrite Field,S in Cell;injection Cell as Adr.
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;right;rewrite E;apply in_elt).
pose proof(proj1(proj1 G item It))as Ready.
pose proof(Ya8 t hp h r item(proj1 Post)Ready Adr)as Id;subst item.
exists r;exact(conj(eq_trans Field S)(conj Ready(proj2 Post))).
Qed.
Lemma Yi5v {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi5t s t msg.
Proof.
intros(h&old&fresh&warm&L)T Ptr D B K.
pose proof(Yc3 s hp h Ptr(proj1 L))as Eq;subst h.
refine(Yi5u s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L T D B _ _).
- destruct L as(_&_&_&BT&TF&FM&Top&Fit&_).
unfold Yj;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r b len a I Seg Cell.
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&G&_).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp _ r b len G Ir Seg)as Low.
destruct(proj1(proj1 G r Ir))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YB in Cell;apply K;lia.
Qed.
End QcM1.
Module QcM2.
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
Import Qeb QaA Qbd QY QT QU QnK QZ QaH Qd6 QQ Qac Qoy Qbh QaI QN Qaq Qas QaQ Qae Qbq QaW QcM1 Qb8E Qa3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition Yi5w {F}(s t:state 64 F)(tx msg:word 64):=
(forall off,off+8<=176 ->Yj t msg off=Yj s msg off) /\Yi5t s t msg.
Lemma Yi5x {F}(s t:state 64 F)tx msg:Yl t=Yl s ->Yi5w s t tx msg.
Proof. intros Eq;split;[|exact(Y4H s t msg Eq)]. intros off _;exact(f_equal(fun x=>Yj x msg off)Eq). Qed.
Lemma Yi5y {F}(s u t:state 64 F)tx msg:Yi5w s u tx msg ->Yi5w u t tx msg ->Yi5w s t tx msg.
Proof. intros(A&L)(B&R);split;[|exact(fun H=>R(L H))]. intros off I;exact(eq_trans(B off I)(A off I)). Qed.
Lemma Yi5z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi5w s t tx msg.
Proof.
intros R0 R1 H0 D B K;split;[revert R0 R1 H0 D B K|exact(Yi5v s t bs pl rows n bo arr tx log builder msg fence first hp R0 R1 H0 D B K)].
intros(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_&_&_&Tx&_&G&_)R Ptr Dom Byte Keep.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
intros off Fit0;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yi60 {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yao t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\
List.In item fresh/\Yan s tx(record_offset spec)(Yx item)) ->mapped s ->Yl en=Yl s ->Yl t=Yl fin ->Ya en(strlit "t")(Yx item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Yi5w s t tx msg.
Proof.
intro Layout;pose proof Layout as(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
intros Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|(spec&_&_&I&_)];apply in_or_app;left;apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybd en hp item).
{ pose proof(YkI s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Ykr en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfk _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
assert(Fields:forall off,off+8<=176 ->Yj t msg off=Yj s msg off).
{ intros off Bound;unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Fields|].
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi5u s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout Post _ _(Fields 152 ltac:(lia))_).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
- change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
- intros q b len a Iq Seg Cell.
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
assert(Ne:Yx item<>Yx q).
{ refine(Yf2W(old++fresh)warm item q ND _ Iq).
destruct Where as[Old|(spec&_&_&J&_)];apply in_or_app;auto. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfk _ _)Peer b len Seg)Cell).
Qed.
Lemma Yi61 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->mapped s ->Ya s(strlit name)key ->evaluate(YdZ(record_offset spec)name,s)=(None,t) ->Yi5w s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post Member Off M A Run.
pose proof Lay as(_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(Ylk s t _ name tx(Yx item)key(proj1 M)TG Slot A Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(Yi60 s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.
Lemma Yi62 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yi5w s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post M Run.
pose proof Lay as(_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
refine(Yi60 s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QcM2.
Module QcM3.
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
Import Qjh QwN Qeb QaB Qhe QbXp QHV QbMg Qee QbYf QCu Qb6 QbhJ Qbbb QZl Qcy Qar QT QU QcM2 Qan Q1J Qaj QU2 QgT QgB QOL Qr1 QQ QbS Qa6 Qs4 Qn5 QML Q5I Qab Qai QiQ QJ Qaj0 QeI Qgl Qac QnS Qaa Qbh QaI QNe QN QG Qaz QaQ Qae Qbo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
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
Import SourceSemantics Parameters.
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
Import Parameters.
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
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Definition Yi63(s t:state 64 F):=RM t/\Yi5w s t tx msg.
Lemma Yi64(s t:state 64 F):RM s ->Yl t=Yl s ->Yi63 s t.
Proof. intros R E;exact(conj(proj1(Yfxc bs pl rows n bo arr tx log builder msg fence first s t R E))(Yi5x s t tx msg E)). Qed.
Lemma Yi65(s u t:state 64 F):Yi63 s u ->Yi63 u t ->Yi63 s t.
Proof. intros(_&A)(B&C);exact(conj B(Yi5y s u t tx msg A C)). Qed.
Lemma Yi66(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi63 s t.
Proof. intros A B H D E Keep;exact(conj B(Yi5z s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma Yi67 phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->Yi63 s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(Yfxf bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T&_) &K).
split;[split;[exact T|]|exact K].
exact(Yi61 s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key
R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=Yi63.
Local Abbreviation Move:=Yi64.
Local Abbreviation Join:=Yi65.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.
Lemma Yi68(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(Yio s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7B mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcR mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(Yi62 mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.
Lemma Yi69(s t:state 64 F)key ret:reached root start(Yi guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmT(Yi guestFn_get_account_optional)).
destruct(YaD(YdZ 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yi67 true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YZS s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(Yi67 false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(YZS mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yio u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yi68 marked last key value AtBlock(proj1 C)BlockZ(YDM mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
Theorem Yi6A input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yi63 bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(Yi63 bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(Yi64 bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Yi65 bs pl rows n bo arr tx log builder msg fence first s u v A(Yi64 bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Yi65 bs pl rows n bo arr tx log builder msg fence first s u v A(Yi66 bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(Yi65 bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(Yi69 bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(Yio s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(Yi66 bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
Theorem Yi6B input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yi63 bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Yi63 bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Yi65 HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(Yi64 bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(Yi64 bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(Yi61 x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(Yi62 x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(Yi66 bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
Theorem Yi6C input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let buf:=YE bs in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->YbZ s bs tx ->Yak bs tx ->Ya s(strlit "addr")target ->Ycb s bs tx msg fence first target ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\YfR t tx buf/\YbZ t bs tx/\
Yb8 s t bs tx msg fence first/\Yi5w s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yao u bs pl rows n bo arr tx log builder msg fence first/\YfR u tx buf/\YbZ u bs tx/\
Yb8 s u bs tx msg fence first/\Yi5w s u tx msg).
change(R t).
refine(YMa input ctxt s0 k(Yi guestFn_get_account)s s t ret R D At(reached_root _ _)
(conj Tables(conj C(conj Idx(conj(fun _ V=>V)(Yi5x s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu&Own&Rec).
exact(conj(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)
(conj(Yi9 u v _ _ E Cu)(conj(YdO u v _ _ E Iu)
(conj(fun X H=>Ya4 u v bs tx msg fence first E X(Own X H))
(Yi5y s u v tx msg Rec(Yi5x u v tx msg E)))))).
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu&Own&Rec)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yo in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YIn u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Ydbv u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+split;[exact(YddY u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(Yxy u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(Yi5y s u v tx msg Rec(Yi5z u v bs pl rows n bo arr tx log builder msg fence first hp Ru(YIn u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)Hb(table_memory_domain _ _ _ _ HF)
(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re&Ce&Ie&Own&Rec)OptRun.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(Qaa.Yn _ _ _ _ _ _ At Reach)as Site.
destruct(Ylf en bs tx msg fence first target(Yca s en _ _ _ _ _ _ Own Mode)Ie)as(Tx&Bl).
destruct(YgpE input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia)Sponge ltac:(unfold Yak in Order;lia) (conj Re(conj Ce Ie))Tx Bl(AddrP target Addr)OptRun)as(Rl&Cl&Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+intros X H;exact(YgaU input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re X(Own X H)).
+exact(Yi5y s en last tx msg Rec(proj2(Yi6B input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi6D input ctxt initial k(c z:S)key lower bs pl rows n bo arr tx log builder msg fence first v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot(Yi guestFn_get_account)c ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->YdR c bs pl rows n bo arr tx log builder msg fence first ->Ya c(strlit "addr")key ->Ycv bs tx msg fence first c key ->w2n YG<=w2n bs ->Yak bs tx ->evaluate(Yi guestFn_get_account,c)=(Some(panSem.Return v),z) ->lower<=clock z ->Yb8 c z bs tx msg fence first/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\Yi5w c z tx msg.
Proof.
intros D boot Into U P Ic Addr Key Floor Order Call Time.
destruct Key as[Key|Created].
2:{ destruct(Yi6C input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor(proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic))Order Addr Created Call)as(Post&Cache&Ix&Pass&Records).
exact(conj Pass(conj(conj Post(conj Cache Ix))Records)). }
assert(Mode:Yd6 c bs tx key).
{ destruct Key as[Low|Hi];[exact(YoS c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R&Cache&Ix).
destruct(Yf5 c bs tx key Ix Mode)as(Tx0&Bl0).
split.
{ intros owns X;exact(proj1(YgUX input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 Addr R owns X)). }
split;[exact(Y92 input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order Addr Mode Call)|].
exact(proj2(Yi6A input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 Addr R)).
Qed.
End QcM3.
Module QcM4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QSa Qee Qb6 QY QcLy Qsq Qan QZ Qap QaF QgB QakO Quu Qmj Qd6 QBm Q6i Qac QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section Live.
Context(ev bs pl rows n bo arr tx log msg fence first:word 64).
Definition Yi6E builder(x:S):=YdR x bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev.
Lemma Yi6F builder(x z:S):Yl z=Yl x ->Yi6E builder x ->Yi6E builder z.
Proof.
intros E(I&T).
exact(conj(Yfp x z _ _ _ _ _ _ _ _ _ _ _ _ E I)
(YfP bs tx msg fence first x z ev E T)).
Qed.
Lemma Yi6G builder(x z:S):YF x ev ->YF z ev ->creation_cells x z ev ->Yi6E builder x ->Yi6E builder z.
Proof.
intros Ex Ez(Outer&Slot) (Idx&Target).
destruct(YBT x z ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
exact(conj(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first x z(conj Ex Idx)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A))))
(Ygj8 bs tx msg fence first x z ev Pass Cells Slot Target)).
Qed.
Lemma Yi6H builder(x z:S)hp stop:YH ev ->w2n YG<=w2n bs ->fresh_output x z hp stop ->Yi6E builder x ->Yi6E builder z.
Proof.
intros Fr Floor Out((RM&Cache&Idx) &Target).
destruct RM as(h&old&fresh&warm&L).
pose proof(Yc3 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(YqZ x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(YdgN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(YZM x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
refine(Ygj8 bs tx msg fence first x z ev _ _ _ Target).
+intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ A=>A)).
+split.
*pose proof L as(_&_&_&_&_&_&Top&FH&_).
apply Keep;right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros a Above;apply High;lia.
+unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Live.
End QcM4.
Module QcM5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QHs Qhe QbfJ Qee Qb6 QT QU QcLz Qap QgB QpP QQ QBm QZd QVS Q6i Qao QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi6I(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)h ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->YdR h bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first h ev ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->let c:=set_locals ls(dec_clock x)in
exists key,Ya c(strlit "addr")key/\Ycv bs tx msg fence first c key/\YGz true c tx key.
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter c.
destruct(Yi5r start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKy 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylu bs tx msg fence first h x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjS h x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
assert(Phase:YGz true x tx addr).
{ destruct(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 x bs tx addr(proj2(proj2 Ix))(Yi5h x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
exists addr;split;[exact Addr|split;[|exact(readable_frame true x c tx addr eq_refl Phase)]].
destruct Key as[A|Created];[left;exact A|right].
exact(Yca x c bs tx msg fence first addr(Ya4 x c bs tx msg fence first eq_refl)Created).
Qed.
End QcM5.
Module QcM6.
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
Import Qbcb Qbcc Qbcd Qbcf Qbcg QT QU Qbc Qan QdA QaP QeA Qcd Qaw Qfu QN Qasp Qae Qam Qad.
Import Qbch QbcH QbcD QbcC QHs QbcI QSa QpP QbNM QFy Qt2 Qau Qab Qap QkC QQ QJ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Definition Yi6J(fn:decl 64):Prop:=forall(e z:S)hp stop ret,mapped e ->Scratch e ->Yo e stop ->aligned 3 stop ->w2n hp+24<=w2n stop ->w2n stop<=w2n Yz ->Ya e(strlit "out")hp ->evaluate(Yi fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.
Theorem Yi6K:Yi6J guestFn_compute_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Room Cap Out Run.
set(frame:=Y6r(Y0Q hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(Ygcx e z stop hp Yc9 Yc8
YG ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y0Q hp a)in A;unfold Y0Q in A;lia)ltac:(intros a A D;change(Y0Q hp a)in A;unfold Y0Q in A;unfold YnF in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygcq e z _ stop _(or_introl eq_refl)C H Ptr Run)|].
change(forall a,Y0Q hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YG<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold Y0Q in Keep;change(w2n Yz)with scratchStart in*;intros;apply Keep;lia.
Qed.
Theorem Yi6L:Yi6J guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Room Cap Out Run.
set(frame:=Y6r(Y0Q hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(YgdC e z stop hp Yc9 Yc8
YG ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y0Q hp a)in A;unfold Y0Q in A;lia)ltac:(intros a A D;change(Y0Q hp a)in A;unfold Y0Q in A;unfold YnF in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygcq e z _ stop _(or_intror eq_refl)C H Ptr Run)|].
change(forall a,Y0Q hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YG<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold Y0Q in Keep;change(w2n Yz)with scratchStart in*;intros;apply Keep;lia.
Qed.
Lemma Yi6M {F}(x y o:state 64 F)ev rec hp stop:YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap HF(Banks&Buffer&fp0&fp&sp& (Hp&Fp&Sp) &L&H&A&B&C&Al&Af&As0).
pose proof(fresh_globals _ _ _ _ HF)as G;pose proof(fresh_high _ _ _ _ HF)as Hi.
pose proof(fresh_old _ _ _ _ HF)as Hb;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as<-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(YeX x ev rec(proj1 Banks))as(ptr&_&Lo&Hr).
destruct(YCh o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W&Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(fresh_new _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(fresh_span _ _ _ _ HF)as Span;change(w2n Yz)with scratchStart in Span.
unfold Ybz;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.
Lemma Yi6N(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3Q(creation_prefix second)h(rjbL h ev rec).
Proof.
intros M Layout Fe Gap.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(Yi6M x z h ev rec hp(Yab hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck h en second _ M Layout Visit)as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygbx x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End QcM6.
Module QcM7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcC QHs QyR QcLz QeF QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
 
Definition fills_output(k:mlstring) (size:word 64)f(args:list(exp 64)):bool:=match args with|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32")
|[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address")
|[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.
Definition output_pair k size f args tail:prog 64:=DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).
Definition Yi6O(second:bool)f:=Yi5o f||(negb second&&bool_decide(f=strlit "get_account")).
Fixpoint sender_pair second(fuel:nat) (q:prog 64):bool:=match fuel,q with|S n,DecCall k One g[panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>bool_decide(g=strlit "alloc") &&fills_output k size f args&&Yj9(sender_pair second n)(effect_function(Yi6O second)5)tail|_,_=>false end.
Lemma Yi6P second n q:sender_pair second n q=true ->exists fuel k size f args tail,n=S fuel/\q=output_pair k size f args tail/\
fills_output k size f args=true/\
Yj9(sender_pair second fuel)(effect_function(Yi6O second)5)tail=true.
Proof.
destruct n as[|n];cbn[sender_pair];intros H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End QcM7.
Module QcM8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qo3 QY QT Qh7 QAS QZ Qap QbU Qbt QaF Qye Qh2 QaU QpP QQ Qi2 QBm QWG QjV Qao QJ QN QG QeU Qam QbX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Opaque evaluate guestAst Yh.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Definition Yi6Q {F}(x z:state 64 F)ev:=Y77 x z ev/\Yj z ev 168=Yj x ev 168.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi6R i:i<280 ->i<>168 ->(ev+n2w 168)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi6S(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->Yi6Q x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter QAS.YeXj)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YCC en ev 16 M Fe E ltac:(lia)eq_refl)as(sp&Read).
destruct(YEH en z ev sp v E Read Body)as(G&_&W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yj;apply W;apply Yi6R;lia].
+rewrite G;auto.
+intros a Low;apply W;apply(Yi5X ev Fe a 16 Low);lia.
- pose proof(YO4 en z tag ex(proj1 M)Body)as Eq.
split;[exact(YRf x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.
Lemma Yi6T(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->Yi6Q x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(YbND(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YRf x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(Yi5Z ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in*.
unfold Yj;set(addr:=(ev+n2w 168)%w).
assert(Safe:Ye0(Yi guestFn_charge_gas)en addr).
{ apply(YBO(Yi guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 M)Ev(Yy0[]0 eq_refl) (Ywq[]_ eq_refl)eq_refl).
intros i In;apply Yi6R;cbn in In;intuition lia. }
exact(Yg3(Yi guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
Lemma Yi6U {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yi6Q x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
- refine(conj D(conj B(conj _ _))).
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdFG;lia|apply YdFG;lia].
- unfold Yj;apply High;try(apply(Yi6R ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcM8.
Module QcM9.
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
Import Qbcb QHs Qbu3 QSa QbcI QbcH QbcD QJb QyR QY QT QcLy QcLz QcM6 QcM4 QcM7 Qkh Qan Qap Qcd QYH QpP Qyw QQ QeF Qab QBm Qao QJ Qbu Qah QN QZ Qsq QcM8 QG Qae Qad QcM1.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Definition sender_scan builder(x:S):=rjbL e ev rec x/\Yi6E ev bs pl rows n bo arr tx log msg fence first builder x/\
Yj x ev 168=Yj e ev 168/\Yj x msg 152=Yj e msg 152/\Yi5t e x msg.
Lemma Yi6V builder(x z:S):sender_scan builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yj z ev 168=Yj x ev 168 ->sender_scan builder z.
Proof.
intros(Ix&L&A&B&Link)Iz C W.
pose proof(Yi6G ev bs pl rows n bo arr tx log msg fence first builder x z(proj1(proj1(proj1(proj1 Ix)))) (proj1(proj1(proj1(proj1 Iz))))C L)as Post.
refine(conj Iz(conj Post(conj(eq_trans W A)(conj _ _)))).
destruct(proj1(proj1 L))as(hp&old&fresh&warm&H&_&Limit&_&_&_&Top&Fit&_).
change(w2n hp<=scratchStart)in Limit.
- refine(eq_trans _ B);unfold Yj;apply(proj2(proj2(proj2(proj1 C))));left.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Init;destruct(proj1 C)as(D&Byte&_&Writes).
destruct(proj1(proj1 L))as(hp&old&fresh&warm&H&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
refine(Yi5v x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 L))(proj1(proj1 Post))H D Byte _(Link Init)).
intros q _ U;apply Writes;left;lia.
Qed.
Lemma Yi6W early second p x f args:reached(creation_cut early second)e p x ->YN p f args ->exists site,reached(creation_prefix second)e site x/\YN site f args.
Proof.
destruct early;intros At Here.
- exact(YgQ YLK _ _ _ _ _ _ _ _(reached_root _ _)At Here).
- exists p;exact(conj At Here).
Qed.
Lemma Yi6X builder second early:mapped e ->Yb5 e Yc9 Yc8 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y3Q(creation_cut early second)e(sender_scan builder).
Proof.
intros M Layout Floor Fe Gap.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as(Ix&Live&A&B0&Link).
refine(conj(Yi6M x z e ev rec hp _ Fe Gap Out Ix)
(conj(Yi6H ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)_)).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Yc3 x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi6H ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi5v x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yj.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&R&_).
change(w2n ev+280<=2965299200)in R;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck e en second _ M Layout(Ygbl early second e en f args Visit))as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbx x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem Yi6Y builder(start:S) (second early:bool):panSem.code start=Yh ->reached QG.entry_call start(Yi(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yb5 e Yc9 Yc8 YG ->
(second=false ->forall site args,YN site(strlit "get_account")args ->YcF(creation_prefix second)e(sender_scan builder)site(strlit "get_account")args) ->Yd0(creation_cut early second)e(sender_scan builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(Yi6X builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=sender_scan builder).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B I;apply(Yi6V builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YRf x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]).
assert(CheckCut:Yj9(sender_pair second 2)(effect_function(Yi6O second)5)(creation_cut early second)=true)by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yj9(sender_pair second depth)(effect_function(Yi6O second)5)q=true ->Yd0(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YAp(creation_cut early second)e Q T _(Yo1 _ _ Q T(Yi6O second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi6W early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi6W early second site x _ _ At Here)as(orig&Ro&Co).
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(Yi6V builder x z(conj Ix Len) (YFA start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi6U start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi5m start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhDg in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi6V builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6T ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi6V builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6S ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi6P _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcM9.
Module QcMA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHs Qee QY QT QcM0 QcM3 QcM4 QcM5 QcM9 Qnm Qan QaJ QZ Qap QYH QpP Qsi QQ Qa6 Qab QVS Qai Qao QJ Qbu Qaa QN QkC QG Qam QcM1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi6Z input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi guestFn_op_create)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcF(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Here x p ls rt r z At(Ix&Live)Enter Body Fl.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(Yi3s input ctxt s0 k lower a u e e ev rec Yjk(Yi guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5s start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
split;[exact Iz|].
destruct(Ysb a u e x z Yjk(Yi guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6I start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
destruct Live as(Live&Slot&Msg&Links).
destruct(Yi6F ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic&Tc).
destruct(Yi6D input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(YIW input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first
D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(Y4H x c msg eq_refl(Links H))))).
unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Post|].
refine(Ygj8 bs tx msg fence first c z ev _(conj(Cells 32 ltac:(lia))_)_ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcMA.
Module QCj.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Definition Yi6a {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yjs s ->evaluate(Ygx,s)=(None,t) ->Yg3v QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yai s ->evaluate(Yai,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell).
End QCj.
Module QcMB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import QcLs QPe QbRQ QbYD QbRP QbRO QEs QbRN Qsi Qk7 QaI Qau QaJ Qb0 Qb5 QiK Qad ReachKey QXY Qac.
End QcMB.
Module QnR.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
 
Definition Yi6b(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->forall bs pl rows n bo arr tx log builder msg fence first,Yl3 bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->Yet(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.
Lemma Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->Yet a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Ix.
pose proof(proj1(proj1 Ix))as(hp&old&fresh&warm&_&_&Lim&Fit&Tx&Fence&Msg&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
exact(conj Floor(conj(Yfw input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))Ix)).
Qed.
End QnR.
Module Q8d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ Qsi QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=YgV op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YgV op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Lemma Y9S input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi(Yid op)))e(Yog op)z ->YrM(Yog op)z P) ->reached QG.entry_call start(Yi(Yid op))e ->reached(YdM(Yi(Yid op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->QJ.entry_call x f args p ls rt ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(price_route op Op)e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgcF op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
destruct(YgBk price_site outside_price(YgV op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)_ _ e s _ false(cut_setup op Op)(proj1(price_scan op Op))M(proj1 J)(fun B=>False_ind _(Bool.diff_false_true B))Price eq_refl)as(z&Rz&Rs&_).
refine(Yi5K input ctxt s0 k lower op z s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig(Cb z Rz)Rs _ Tail Low Here En).
intros l ty Enter.
destruct(YgQ Yhd _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgV op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YNA s a _ _ _ l ty Call Enter)).
- destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgV op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3g]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgcF op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_&Ix&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with|-YdR ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yis x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import QY QaU.
Lemma Yi6c input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi(Yid op)))e(Yog op)z ->YrM(Yog op)z P) ->reached QG.entry_call start(Yi(Yid op))e ->reached(YdM(Yi(Yid op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->QJ.entry_call x f args p ls rt ->Yi3X(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(Yi3c _ bs pl rows n bo arr tx log builder msg fence first(Y9S input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yi6d input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P) ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->forall x p ls rt r z,reached(YdM(Yi f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->rjbL e ev rec z/\Yj z ev 112=Yj x ev 112.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQV f W Ne Nw)as Kind.
refine(Yi3Z input ctxt s0 k lower a u e e ev rec Yhd _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6c input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma Yi6e input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P) ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yi6d input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)).
Qed.
Theorem Yi6f(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ s(n2w op)) ->YH ev ->Yaz s ev rec ->Y8 s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P) ->forall site x args p ls rt,reached(YdM(Yi f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgC6 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgBk wcall wcx(YgV op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y87 _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5I op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5H op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y87 _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(YgV op)site)eqn:Mk.
- apply YgBf in Mk;subst site;destruct Here as(_& <-).
exists(ev+n2w 240)%w;exact(Y6O x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgTE op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(price_setup_route op Op)z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi5H op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz price_site YfbR price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(Yi5J op _ z mid x(YgV op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
Op Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word).
exists key;exact(Y6O x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr).
pose proof Px as(_&_& (Ex&_) &_).
exact(YgBe _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr(YnU x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(YgBd s ev rec Sx)).
Qed.
End Q8d.
Module QcMC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ Qsi QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=YgV op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(YgV op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Lemma Y7F input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yid op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
forall z,reached(YdM(Yi f0))e(Yog op)z ->YrM(Yog op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(Yn _ _ _ _ _ _ Rz R)as At.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgV op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3g]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgcF op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNA x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yh)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yh),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi5D input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnU en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(Yis x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QcMC.
Module Qvn.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbK QjX Qau Qb0 Qap.
 
Definition Yi6g(start:state 64 HostMemory.HostMemory)lower(code:N->Prop)
(success:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->Y8(dec_clock x) ->code(w2n op) ->
~(exists z,success a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.
Theorem Yi6h input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi6b start lower ->Ymg start lower ->Yi6g start lower(fun v=>v=244 \/v=250) (YgBV).
Proof.
intros D start U P B AWH.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YWi x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ a(n2w(w2n op))) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6e input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBa input ctxt s0 k lower a u e e ev rec Yhd(Yi f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6f a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
destruct(YgC3 start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e f0 Kind Rl Re Fe=>WWcb e f0 Kind Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
Theorem Yi6i input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi6b start lower ->Ymg start lower ->YgBl start lower ->YgBQ start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun H=>False_ind _(NLop H))P2 Arena). }
destruct(classic(exists z,YgBV a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun _=>Lz)P2 Arena). }
apply(Yg7L start x y u pc Bx Run Ey P2).
exact(Yi6h input ctxt s0 k lower D U P B AWH head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz).
Qed.
End Qvn.
Module QVk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Lemma Yi6j op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->YfV mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YdR mid bs pl rows n bo arr tx log builder msg fence first ->YdGm mid ev val ->Ydeg mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YTv,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(YgcH _ _ _ _(proj1(proj2(YgcP op Op)))Mu R Mark)as(-> & ->).
destruct(Ydes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnU mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yis mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(Ydeh mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YVt mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgcP op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
refine(Yi3d u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi6k input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgV op)(ev+n2w 240)%w ->YrM(YeC op)z P ->reached(YeC op)z(YgcO op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgV op)]YiW ls rt ->reached QG.entry_call start YiW(set_locals ls(dec_clock s))) ->reached(YgcO op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->YNK(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcO,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yis s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(YgcH _ _ _ _(proj1(YgcI 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi3d en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YiW,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnU x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdGn en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdGg en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3b input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi6j op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yis y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YVt y mid ev rv eq_refl Placed)(Ydeh y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Y3f input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->reached QG.entry_call start(Yi(YaA op))e ->reached(YeC op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->QJ.entry_call x f args p ls rt ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(proj1(YgcP op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgcV op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi6k input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgQ Yb0 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgV op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YNA s a _ _ _ l ty Call Enter)).
- destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgV op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3g]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgcV op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_&Ix&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with|-YdR ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yis x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma Yi6l input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->reached QG.entry_call start(Yi(YaA op))e ->reached(YeC op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->QJ.entry_call x f args p ls rt ->Yi3X(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(Yi3c _ bs pl rows n bo arr tx log builder msg fence first(Y3f input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yi6m input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->Ydx Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcF(before_mark Yb0(Yi f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQV f W Ne Nw)as Kind.
refine(Yi3a input ctxt s0 k lower a u e e ev rec Yb0 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6l input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QVk.
Module Qve.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Definition Yi6n(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->forall bs pl rows n bo arr tx log builder msg fence first,Yl3 bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->Yet(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi6o start lower:Yi6n start lower ->Yi6b start lower.
Proof.
intros B head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop.
exact(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Lop))).
Qed.
Definition Yi6p {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start YA s ->evaluate(YA,s)=(None,u) ->lower<=clock u ->reached YA s(Yi guestFn_op_call)e ->reached QG.entry_call start(Yi guestFn_op_call)e ->Yl e=Yl(YaZ s(n2w 241)) ->Yaz s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,f=strlit "is_account_alive" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_call))e(rjbL e ev rec)site f args.
Theorem paid_call input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi6n start lower ->Ymg start lower ->bb_ww_callWS start lower ->bb_ww_callGS start lower ->Yi6p start lower ->YgBt start lower ->YgBp start lower.
Proof.
intros D start U P B AWH WS GS Alive Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgBq a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg7L start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YWi x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgC5 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBa input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>WS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YgBb input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>GS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;exact(Alive a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap site f args Al Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
assert(Op:241=241 \/241=242)by auto.
pose proof(YRh input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
exact(Yi6m input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
End Qve.
Module QcMD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYF Qax QQ QbRP Qao QJ Qk7 QN QAs QEs QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import Qab QU QHu ReachKey QXY QjI Qpg QK6 QbRN Qsi Qah Qac Qap Qad Qaa Qaf.
Import QbF2 Qbe Qada QEk QE0 QbU Qam QaMj QcLt Qxo QbcT QPi Qbt QadY QadZ QbX Qbu QEB.
Example paid_warm_check op:(op=241 \/op=242) ->rrk_check wcall wcx(YfbS op)Yi5F(YgV op)(YKQ op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;reflexivity. Qed.
Theorem Yi6q {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->YcF(YKQ op)s(fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y7p \/body=Yi guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y7p,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YdFd u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(YdFn en t body r B(proj1 Mu)Run)Dom End);[|exact Live].
intros addr Away;assert(Safe:Ye0 body en addr).
{ destruct B as[->| ->].
- apply(YdFm en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YBO(Yi guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 Mu)Ev(Yy0[]0 eq_refl) (Ywq[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(Yg3 body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
Qed.
Lemma Yi6r {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM(YKQ op)s P ->forall site args,YN site(strlit "calculate_delegation_cost")args ->YdGT(YKQ op)s P(YgV op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in*.
assert(Pen:P en)by(exact(YnU x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs&_&L&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YdGg en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.
Theorem Yi6s {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
forall site f args,Yi5E f=true ->YN site f args ->YdFb(YKQ op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold Yi5E in Check;apply orb_true_iff in Check as[Effect|Pure].
+apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;eapply(Yi6q op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs&A&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbV 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YnU x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
Theorem Yi6t {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in(forall site args,YN site(strlit "calculate_delegation_cost")args ->YdGT(YKQ op)s P(YgV op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->P s ->Ya s(YgV op)(ev+n2w 240)%w ->forall mark allow,forallb(YaG mark allow)(functions guestAst)=true ->rrk_check mark allow(YfbS op)Yi5F(YgV op)(YKQ op)=true ->forall site t,reached(YKQ op)s site t ->mark site=true ->P t/\Ya t(YgV op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(YnU x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yi6s op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,YfbS op q=true ->forall x y,reached(YKQ op)s q x ->P x ->Ya x(YgV op)(ev+n2w 240)%w ->evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold YfbS in L;apply orb_true_iff in L as[L|L].
- pose proof(Ydq _(YbV 5)q L x y None(YP _ _(proj1 M)_ _ Rq)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(YnU x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
- assert(Orig:q=YdGs(YgV op))by(destruct q;try discriminate;apply andb_true_iff in L as[_ Eq];now apply bool_decide_spec in Eq).
subst q.
exact(YdGt x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,Yi5F f=true ->YN site' f args ->YdGT(YKQ op)s P(YgV op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold Yi5F in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(YgBc mark allow(YfbS op)Yi5F(YgV op)(YKQ op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(YKQ op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt&Kt).
exact(conj Pt Kt).
Qed.
End QcMD.
Module QcME.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 QbcT QcMD.
Lemma Yi6u op(mid x:S)val ev:
(op=241 \/op=242) ->mapped mid ->YdGm mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(Yi3J g x val ev M(YVt mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaS.
- match goal with Run:evaluate(YTv,g)=(None,u)|-_=>pose proof(YQ _ _ _ _ Run(M:mapped g))as Mu end.
destruct(YgcH _ _ _ _(proj1(proj2(YgcP op Op)))Mu R eq_refl)as(Bad&_).
destruct Op as[->| ->];discriminate Bad.
Qed.
Lemma Yi6v op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM main start P ->reached main start(price_and_warm name(paid_tail op))s ->P s ->reached(price_and_warm name(paid_tail op))s delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*.
- destruct(YgcH _ _ _ _(proj1(YgcI 244(or_introl eq_refl))) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(YiW,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnU x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>pose proof(YdGn en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi6u op mid x rv ev Op(YQ _ _ _ _ Call Ms)(YVt z mid ev rv eq_refl Placed)_ Tail)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yi6w(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ s(n2w op)) ->YH ev ->Yaz s ev rec ->Y8 s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YrM(YeC op)e P ->forall site x args p ls rt,reached(YeC op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgC6 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgTM op Op)as(Cut&Only&Scan&_).
destruct(YgBk wcall wcx(YgV op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y87 _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YrM(YKQ op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Yi6r op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6t op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y87 _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(YgV op)site)eqn:Mk.
- apply YgBf in Mk;subst site;destruct Here as(_& <-).
exists(ev+n2w 240)%w;exact(Y6O x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgTO op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(proj1(YgcP op Op))e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgcV op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(Yi6v op _ e mid x(YgV op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
Op M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word).
exists key;exact(Y6O x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr).
pose proof Px as(_&_& (Ex&_) &_).
exact(YgBe _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr(YnU x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(YgBd s ev rec Sx)).
Qed.
Lemma Yi6x input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->forall site x args p ls rt,reached(YeC op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfzh rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
exact(Yi6w a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba(proj1 Ix)Links W1 W2 J Cb).
Qed.
End QcME.
Module QcMF.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import QbU Qax QbRO QPD Qxo Qao Qam.
Import ListNotations.
Open Scope N_scope.
Definition Yi6y(q:prog 64):=negb(sender_site q) &&match q with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition Yi6z:=Eval vm_compute in grow_bad Yi6y[]20.
Definition Yi70 f:=negb(Ydx Yi6z f) ||bool_decide(f=strlit "ext_code_of") ||bool_decide(f=strlit "calculate_delegation_cost").
Definition Yi71:=excludes_site Yi6y Yi70.
Definition Yi72(item:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst item=strlit "ext_code_of") ||YaG Yi6y Yi70 item.
Example getter_closed:forallb Yi72(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example getter_roots op:(op=241 \/op=242) ->Yi71(YeC op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma Yi73 fs f ps body sh:forallb Yi72 fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->Yi70 f=true ->f=strlit "ext_code_of" \/Yi71 body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold Yi72,YaG in Closed;cbn[fst snd]in Closed;rewrite A in Closed.
apply orb_true_iff in Closed as[Yes|No];[left;now apply bool_decide_spec in Yes|right;exact No].
Qed.
Lemma Yi74 f ps body sh:FLOOKUP Yh f=Some(ps,(body,sh)) ->Yi70 f=true ->f=strlit "ext_code_of" \/Yi71 body=true.
Proof. exact(Yi73(functions guestAst)f ps body sh getter_closed). Qed.
Local Opaque guestAst Yh Yi6z.
Lemma Yi75 {F} (s:state 64 F)f args b ls rt:code s=Yh ->entry_call s f args b ls rt ->Yi70 f=true ->f=strlit "ext_code_of" \/Yi71 b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yi74 f ps body sh D A).
Qed.
Section Origin.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition Yi76(q:prog 64)(u:state 64 F):=exists site x args ls rt,reached root start site x/\YN site(strlit "ext_code_of")args/\
entry_call x(strlit "ext_code_of")args q ls rt/\u=set_locals ls(dec_clock x).
Lemma Yi77 p(s:state 64 F)q u:code s=Yh ->reached root start p s ->child_run p s q u ->Yi71 p=true ->Yi71 q=true \/Yi76 q u.
Proof.
intros C At Step;destruct Step;unfold Yi71;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- assert(A:Yi70 f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto).
destruct(Yi75 _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q as[A _].
destruct(Yi75 _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Lemma Yi78(x:state 64 F)args q ls rt u b:code x=Yh ->entry_call x(strlit "ext_code_of")args q ls rt ->child_run q(set_locals ls(dec_clock x))b u ->Yi71 b=true.
Proof.
intros C(vs&_&L&_)E.
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fc L)as Eq;rewrite Eq in E.
assert(Sh:exists t,Yi guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]t/\Yi71 t=true)by(eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(t&Sh&Safe).
rewrite Sh in E;inversion E;subst;try exact Safe.
match goal with En:entry_call _ _ _ _ _ _|-_=>destruct(Yi75 _ _ _ _ _ _(C:code(set_locals ls(dec_clock x))=Yh)En ltac:(vm_compute;reflexivity))as[Bad|Ok];[discriminate Bad|exact Ok]end.
Qed.
Theorem Yi79 q u:code start=Yh ->Yi71 root=true ->reached root start q u ->Yi6y q=true ->Yi76 q u.
Proof.
intros C Safe R Mark.
assert(J:Yi71 q=true \/Yi76 q u).
{ clear Mark;induction R;[now left|].
destruct IHR as[A|(site&x&args&ls&rt&At&Here&Enter& ->)].
- exact(Yi77 _ _ _ _(YP _ _ C _ _ R)R H A).
- left;exact(Yi78 _ _ _ _ _ _ _(YP _ _ C _ _ At)Enter H). }
destruct J as[J|J];[|exact J].
unfold Yi71 in J;destruct q;cbn[excludes_site]in J;rewrite Mark in J;discriminate J.
Qed.
End Origin.
End QcMF.
Module QcMG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT QcMF QVk QPD Qjh QXZ QeI.
Lemma Yi7A(x:S)args p ls rt:mapped x ->Yi3X x ->YN(Yi guestFn_ext_code_of)(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&_&_&R&I&Addr&Target)
(_& <-) (vs&Av&L&_).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr")]=Some vs)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
match goal with|-Yao ?en _ _ _ _ _ _ _ _ _ _ _ _/\ _=>exact(conj(YRx x en _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl)
(conj(proj1(Yf5 en bs tx key(YdO x en _ _ eq_refl I)
(YCV x en _ _ _ Target eq_refl eq_refl eq_refl)))eq_refl))end.
Qed.
Lemma Yi7B input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeC op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:Yi6y site=true).
{ unfold Yi6y;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi79 _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
refine(Yi7A _ _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))_ Here0 Entry).
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6l input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yi guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _(or_introl eq_refl)Here Enter).
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcMG.
Module QcMH.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD.
End QcMH.
Module Q7V.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Import QcLu QPD Q3h.
Definition Yi7C op:=match paid_tail op with DecCall _ _ _ _ t=>t|_=>panLang.Skip end.
Lemma Yi7D op:(op=241 \/op=242) ->paid_tail op=Ydet(Yi7C op).
Proof. intros[->| ->];reflexivity. Qed.
Example alive_code_path:route_to Yi3e alive_call YV8(YeC 241)=Some(paid_tail 241) /\
YV8(strlit "ext_code_of")=true.
Proof. split;vm_compute;reflexivity. Qed.
Example sender_code_path op:(op=241 \/op=242) ->route_to Yi3e sender_site YgTY(YeC op)=Some(paid_tail op) /\
YgTY(strlit "ext_code_of")=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Lemma Yi7E input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->reached QG.entry_call start(Yi(YaA op))e ->reached(YeC op)e site x ->lower<=clock x ->forallb(YaG mark allow)(functions guestAst)=true ->route_to Yi3e mark allow(YeC op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->mark site=true ->mark(paid_tail op)=false ->exists z,reached(YeC op)e(Yi7C op)z/\reached(Yi7C op)z site x/\
YdR z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No.
destruct(YgcA Yi3e mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi7D op Op)in Edge;unfold Ydet in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yer _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;pose proof(YaU _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7D op Op);split;reflexivity).
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(YaE _ _ _ _ Rest)as Bound.
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi5P input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _
D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as(Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>change(clock x<=clock y)in Bound;pose proof(Yi3P input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YNA s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;apply(Yfp y);[reflexivity|exact Iy]end.
Qed.
Fixpoint alive_path(q:prog 64):bool:=if alive_call q then
match q with|DecCall _ _ f _ t=>YV8 f&&excludes_site alive_call YV8 t|_=>false end
else match q with|Dec _ _ _ t=>alive_path t|Seq p t=>alive_path p&&excludes_site alive_call YV8 t|If _ p t=>alive_path p&&alive_path t|panLang.Skip=>true|_=>false end.
Example paid_alive_path:alive_path(Yi7C 241)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi7F {F} p:alive_path p=true ->forall(s x:state 64 F)site,code s=Yh ->reached p s site x ->alive_call site=true ->Yl x=Yl s.
Proof.
induction p;intros Scan st0 st1 site C At Mk;cbn[alive_path alive_call]in Scan;try discriminate Scan;try solve[match type of Scan with context[if ?b then _ else _]=>destruct b in Scan;discriminate Scan end];destruct(Ya2 _ _ _ _ At)as[(_& <-)|(q&u&Edge&Tail)];try reflexivity;pose proof(Yfi _ _ _ _ C Edge)as Cu;inversion Edge;subst.
- exact(IHp Scan _ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;pose proof(YaU _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
- apply andb_true_iff in Scan;match type of Tail with reached(if ?b then _ else _)_ _ _=>destruct b end;
[exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk)|exact(IHp2(proj2 Scan)_ _ _ Cu Tail Mk)].
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yer _ _ alive_closed _ _ _ _ _ _ C E(proj1 Scan))as Safe;pose proof(YaU _ _ alive_closed _ _ _ _ Cu Safe Tail);congruence end.
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan;pose proof(YaU _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
Qed.
End Q7V.
Module QcMI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT QcMF QVk QPD Qjh QXZ QeI.
Import QcLQ Q7V Q3h QVD.
Lemma Yi7G input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YaA 241=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC 241)e P ->YN site(strlit "is_account_alive")args ->YcF(before_mark Yb0(Yi f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yi47 input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7E input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YV8
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7F _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfp z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YWz 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
End QcMI.
Module QcMJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Import QcLu QPD Q3h.
Import Qae Qdv Qbh QakL QaG QaL QUH Q4s QadZ Qbt QbX Qqv Qbe QE0 Q6i Q7V QbdS QbtI Qcf Q8h Qtw QaZ QbXj QcLP.
Definition Yi7H op:=before_mark Yq9(Yi7C op).
Definition sender_tail op:=match route_to Yq9 sender_site YgTY(Yi7C op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition Yi7I op:=Seq(discard "extend_memory"[Y17])(sender_tail op).
Definition sender_leaf q:=YpH q||arithmetic_read_only(arithmetic_reader 12)q.
Definition Yi7J f:=arithmetic_reader 12 f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "is_account_alive").
Lemma Yi7K op:op=241 \/op=242 ->route_to Yq9 sender_site YgTY(Yi7C op)=Some(Yi7I op) /\
checked_sequence_spine Yq9 YhCA(Yi7C op)=true/\
checked_binding_spine sender_site YgTY(sender_tail op)=true/\
fallthrough_check sender_leaf Yi7J(Yi7H op)=true/\
fallthrough_check sender_leaf(fun _=>false)(before_mark sender_site(sender_tail op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Section Contexts.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>Yi5Q x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yi7L main(s t:state 64 F)allow:YH ev ->mapped s ->P s ->fallthrough_check sender_leaf allow main=true ->
(forall site f args,allow f=true ->YN site f args ->YdFb main s P site f args) ->evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Calls Run.
refine(YdFc main s P(Yi5R ev bs pl rows n bo arr tx log builder msg fence first)sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;exact(Yi5T ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store J E).
- pose proof(Ydq _(YbV 12)q Read x y None(YP _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);destruct J as(V&Ix).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Yis x y _ _ _ _ _ _ _ _ _ _ _ _ Ix Data D B).
Qed.
End Contexts.
End QcMJ.
Module QcMK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Import QcLu QPD Q3h.
Import Qae Qdv Qbh QakL QaG QaL QUH Q4s QadZ Qbt QbX Qqv Qbe QE0 Q6i Q7V QbdS QbtI Qcf Q8h Qtw QaZ QbXj QcLP.
Import QcMJ Qcc Qag QQw.
Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")Ymw(YeC op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End QcMK.
Module QcML.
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
Import Qbe QhN Qxo QPD QbtI Qcf QQo QJb QyR QY QT Qa2 Qot Qkh Qj2 Qcx QZ Qap QbU Qbp Qbt QbK QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb Qbk QeF Qab QbdS Q4s Qao QJ Qbu Qah Qby Qkx QN Qd3 Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import QbNL.
Import ListNotations.
Definition Yi7M op:=before_mark Yq9(YeC op).
Definition Yi7N f:=YgTa f&&negb(bool_decide(f=strlit "extend_memory")).
Lemma Yi7O op:op=241 \/op=242 ->Yj9 YpH(effect_function Yi7N 5)(Yi7M op)=true/\
checked_sequence_spine Yq9 YhCA(YeC op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem Yi7P {F} op(e y o:state 64 F)ev rec r:
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YeC op)e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(Yi7M op,e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Op M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
pose proof(proj1(Yi7O op Op))as Check.
refine(YAp _ e Q T _(Yo1 _ _ Q T Yi7N _ M 5)M YpH _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
destruct(YgQ Yq9 _ _ _ _ _ _ _ _(reached_root(YeC op)e)At Here)as(q0&R0&Call0).
unfold Yi7N,YgTa in B;repeat rewrite andb_true_iff in B;destruct B as((B&Ng) &Ne).
apply Bool.negb_true_iff in Ne;assert(Nex:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold YNy,cc_bnd,YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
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
exact(YfzE _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfyz x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma Yi7Q {F} op(e x o:state 64 F)ev rec site:
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YeC op)e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->reached(YeC op)e site x ->Yq9 site=true ->rjbL o ev rec x.
Proof.
intros Op M Fe Gap Wr Ie At Mk.
destruct(YfJ _ _ _ _ _(sequence_spine_path Yq9 YhCA expansion_closed _(proj2(Yi7O op Op))e x site(proj1 M)At Mk))as(y&Run&Same).
exact(rjbL_data o y x ev rec(eq_sym Same)(Yi7P op e y o ev rec None Op M Fe Gap Wr Ie Run Logic.I)).
Qed.
End QcML.
Module QcMM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Import QcLu QPD Q3h.
Import Qae Qdv Qbh QakL QaG QaL QUH Q4s QadZ Qbt QbX Qqv Qbe QE0 Q6i Q7V QbdS QbtI Qcf Q8h Qtw QaZ QbXj QcLP.
Import QcMJ Qcc Qag QQw.
Import Qh7 Qi2 Qye QcMK QcML.
Example sender_skip_expansion:excludes_site sender_site YgTY(discard "extend_memory"[Y17])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi7R op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:code start=Yh ->reached QG.entry_call start(Yi(YaA op))e ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->reached(YeC op)e(Yi7I op)m ->rjbL o ev rec m ->Yi5Q m ev bs pl rows n bo arr tx log builder msg fence first ->reached(Yi7I op)m site x ->sender_site site=true ->YdR x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi7I in Tail,At.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(Yfi _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaU _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Yc5 m u None(strlit "extend_memory")[Y17]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgQ Yb0 _ _ _ _ _ _(strlit "extend_memory")[Y17]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNA m q _ _ _ ls rt Hq Enter))as Hit.
destruct(Yr0 start en C Hit)as(amount&Arg&Small).
destruct(Ypu en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&_&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Py:Yi5Q y ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(YFg ev bs pl rows n bo arr tx log builder msg fence first m y P);try solve[exact D|exact B|exact Low].
- intros k In;apply Keys;cbn in In|-*;tauto.
- apply Keys;cbn;tauto. }
pose proof(Yi5R ev bs pl rows n bo arr tx log builder msg fence first y u Frame Py)as Pu.
destruct(Yi7K op Op)as(_&_&Spine&_&Check).
destruct(YfJ _ _ _ _ _(Q8h.binding_spine_path sender_site YgTY sender_closed _
Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YQ _ _ _ _ E Mm)as Mu.
destruct(Yi7L ev bs pl rows n bo arr tx log builder msg fence first _ u t _ Fe Mu Pu Check ltac:(intros ? ? ? Bad;discriminate Bad)Run)as(_&It).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yis t x _ _ _ _ _ _ _ _ _ _ _ _ It(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QQw.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMM.
Module Q7o.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Import QcLu QPD Q3h.
Import Qae Qdv Qbh QakL QaG QaL QUH Q4s QadZ Qbt QbX Qqv Qbe QE0 Q6i Q7V QbdS QbtI Qcf Q8h Qtw QaZ QbXj QcLP.
Import QcMJ Qcc Qag QQw.
Import Qh7 Qi2 Qye QcMK QcML QbK QVk QcMM QcMI QcME QVD Qd3.
Example cc_no_alive:excludes_site alive_call YV8(YeC 242)=true.
Proof. vm_compute;reflexivity. Qed.
End Q7o.
Module QcMN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN QcLr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbcS Qbm Qab Qaa Qaf QjI QK6 Qac Qah QcLC QcLB Qam Qpg QAs QbF2 QbcR.
Import Qaj Qad Quu Qai Qan Qa6 QajV QG QbS.
Import SourceSemantics Parameters.
Import extra.
Import QaI QQY QcLE.
Import QRH QZ QaM.
Import QcLF QEs Qk7 QbRQ QAU Qkh.
Import QcLG QpP Qbu QaJ QPe Qb0 Qau Qb5 QiK QbU QbS.
Import QcLs Qrs QPi QcLt QbYD QbRP QbRO QbRN Qsi ReachKey QXY.
Import QbcU Qxo Qx7 Qf1 Qbp Q0I QbcT.
Import QcLu QPD Q3h.
Import Qae Qdv Qbh QakL QaG QaL QUH Q4s QadZ Qbt QbX Qqv Qbe QE0 Q6i Q7V QbdS QbtI Qcf Q8h Qtw QaZ QbXj QcLP.
Import QcMJ Qcc Qag QQw.
Import Qh7 Qi2 Qye QcMK QcML QbK QVk QcMM QcMI QcME QVD Qd3 Q7o QbbQ QbbP Q7E QY QbNh QaF Qyh QPA Qb9P Qjh QXZ.
Definition Yi7S(op:N)(h x:S)ev(bs:word 64)tx:=exists pm addr,Yj h ev 112=panSem.Word pm/\
(if op=?241 then Yj x pm 32=panSem.Word addr
else Yg0K ev(pm+n2w 32)%w/\Yj h pm 32=panSem.Word addr) /\
(w2n addr+20<=w2n bs \/ (w2n Yz<=w2n addr/\w2n addr+20<=dimword 64) \/Y96 true x tx addr).
Lemma sender_runtime op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeC op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->YdR x bs pl rows n bo arr tx log builder msg fence first ->Yi7S op h x ev bs tx ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Cell&Key).
pose proof(binding_spine_path sender_site YgTY sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgZX h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeC op)=Some args).
{ rewrite(YgZd _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YTF]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YTF in Av;cbn[eval]in Av;rewrite(Ybe _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
change(Yj x pm 32=panSem.Word addr)in Cell;unfold Yj in Cell;rewrite Cell in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
change(Yg0K ev(pm+n2w 32)%w/\Yj h pm 32=panSem.Word addr)in Cell;destruct Cell as(Safe&Old).
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
assert(Phase:account_key_phase true x tx addr).
{ destruct Key as[Low|[High|Heap]].
- exact(proj1(Yf5 x bs tx addr(proj2(proj2 Ix))(YdfS x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Heap. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YRx x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(account_key_phase_frame true x en tx addr eq_refl Phase)|].
unfold en.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QcMN.
Module QcMO.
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
Import QaA QaB QkL QbW5 QY QT Q2P Qpg QU QC1 QYF Q5g Qcx QZ Qap QQ QgH QE1 QSw QBm Q2z Qbl Qad0 Qac Qah QwR Qby Qadl Qbm Qbh QTb QaR QN Qaq Qas QaQ QcY QhO QuY Qae Qam Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YYO(s t:S)ev bs tx msg fence first:=Ylw s t ev msg/\YeT s t bs tx msg fence first.
Lemma YHH(s t u:S)ev bs tx msg fence first:YYO s t ev bs tx msg fence first ->YYO t u ev bs tx msg fence first ->YYO s u ev bs tx msg fence first.
Proof.
intros(C&R)(D&T);exact(conj(Yql s t u ev msg C D)(Yqf s t u bs tx msg fence first R T)).
Qed.
Lemma pass_frame(s t:S)ev bs tx msg fence first:Yl t=Yl s ->YYO s t ev bs tx msg fence first.
Proof.
intros E;split.
- split;[unfold Yj|intros a H];now rewrite(f_equal(@memory _ _)E:memory t=memory s).
- intros owns R;exists owns;split;[exact(Yhg s t _ _ _ _ _ _ E R)|auto].
Qed.
Theorem Yi7T(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=Yaa(memory s)ev 168 in
YfV s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yw7 s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YYO s t ev bs tx msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YEA s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yx a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybp).
rewrite<-Addr in Tab,Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdGG s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdCv s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(YdGI s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp key value ret Tables(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(stop&tgt&Hp&Span&_&_&_&New&Regions).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YB;lia].
apply(proj1(Yfk(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(Ycw s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
split.
- split;[exact(Msg 32 ltac:(lia))|intros addr Big;apply High;change(w2n Yz)with scratchStart;pose proof(proj1 EvFr);lia].
- intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yf5f s t bs pl rows n bo arr tx log builder msg fence first O warm_fields(Build_record_table 152 20 24 4)a hp key value ret RO BsR TxR MsgR(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(_&_&_&_&_&_&_&Post&_).
exists O;split;[exact Post|intros q len I;now left].
Qed.
Theorem Yi7U(s t:S)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->YfV s child rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yw7 s(Yaa(memory s)child 168)addr ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YYO s t child bs tx msg fence first.
Proof.
intros Fr Root M Live Addr Rel Run.
set(tab:=Yaa(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycg s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybp s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:YfV en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YnU s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Yaa(memory s)child 168=Yaa(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybp).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
refine(YHH s en t child bs tx msg fence first(pass_frame s en child bs tx msg fence first eq_refl)_).
refine(YHH en fin t child bs tx msg fence first _(pass_frame _ _ _ _ _ _ _ _ FrT)).
exact(Yi7T en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M(YnU s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Rel eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yi7V(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s(strlit "code_address")key ->Yw7 s(Yaa(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->YYO s t ev bs tx msg fence first.
Proof.
intros M Fr Root P Live Word Key E;destruct(Yc5 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6O s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
refine(YHH s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YHH en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
exact(Yi7U en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(YnU s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Addr Key Run).
Qed.
Theorem Yi7W(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->YdGm s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YTv,s)=(None,t) ->YYO s t ev bs tx msg fence first.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;apply pass_frame;reflexivity.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdGo s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
apply(YHH s mid t ev bs tx msg fence first).
{ destruct(Yc5 s mid None _ _ C)as(pc&ls&rt&rv&z&Enter&Body&Frame&_).
destruct Live as(_&_& (Ev&_) &_&a&b&RM&_).
exact(YBT s mid ev bs pl rows n bo arr tx log builder msg fence first RM(Yi5V s z mid ev(Yi5Z ev Fr s z _ _ pc ls rt rv(or_introl eq_refl)M Ev Enter Body)
(YRf z mid ev(f_equal(@Yy _)Frame)(f_equal memaddrs Frame)(f_equal be Frame)))). }
refine(Yi7V mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YQ _ _ _ _ C M)Fr Root Pm _ At E).
unfold Ya;now rewrite L.
Qed.
End QcMO.
Module QcMP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qxo QbcT QbcR Qcf Q8h QHu QY QT Qpg QU QZ Qap QbU QAU Qbt QQw QQ QaMj QXY QE1 QbF1 Qab QcMO QBm QbF2 Qaf QJ Qac Qah Qbm QN QadZ QAs Qam QbX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi7X(s t:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->Ylq s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s name(ev+n2w 240)%w ->evaluate(YdGs name,s)=(None,t) ->YYO s t ev bs tx msg fence first.
Proof.
intros M Fr Root(Live&Ix&Handles)Word E.
pose proof(YdGt s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(Yc5 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6O s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:YfV en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(YnU s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
refine(YHH s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YHH en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
refine(Yi7U en z ev rec root bs pl rows n bo arr tx log builder msg fence first _ rv Fr Root M Pen Addr _ Run).
destruct Live as((hp&fp&top& (Hp&_) &_) &_).
exists hp;split;[exact Hp|right].
destruct Fr as(Floor&Roof&_).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi7Y(u t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:mapped u ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->Ylq u ev rec root bs pl rows n bo arr tx log builder msg fence first ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->YYO u t ev bs tx msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live&Ix&Handles)Enter Run;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y7p \/body=Yi guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y7p,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:Ye0 body en addr).
{ destruct B as[->| ->].
- apply(YdFm en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YBO(Yi guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 Mu)Ev(Yy0[]0 eq_refl) (Ywq[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(Yg3 body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YdFn en t body r B(proj1 Mu)Run)as G.
apply(YBT u t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)).
refine(conj Dom(conj End(conj _ _))).
- intros k In;now rewrite G.
- intros addr Range;apply W;intros i In;apply(Yi5X ev Fr addr i Range);cbn in In;intuition lia.
Qed.
Lemma Yi7Z(x y:S)ev bs tx msg fence first:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->YYO x y ev bs tx msg fence first.
Proof.
intros E D B;split.
- split;[unfold Yj|intros a H];now rewrite(f_equal fst E:memory y=memory x).
- intros owns R;exists owns;split;[|auto].
apply(Yi5W x y bs tx msg fence first owns R D B).
+intros;now rewrite(f_equal snd E:globals y=globals x).
+intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Theorem Yi7a op(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Ylq x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s(YgV op)(ev+n2w 240)%w ->evaluate(YgcQ op,s)=(None,t) ->YYO s t ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo J Js Word Run.
set(P:=fun x=>J x/\YYO s x ev bs tx msg fence first).
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x y E(Jx&H);split;[exact(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Jx)|exact(YHH s x y ev bs tx msg fence first H(pass_frame x y ev bs tx msg fence first E))]. }
cut(P t);[intros H;exact(proj2 H)|].
destruct(YgcR op Op)as(_&Checked&Keeps).
refine(YdGU(YgcQ op)s P(YgV op)(ev+n2w 240)%w Same(YfbS op)YfbT _ _ _ Checked Keeps s t(reached_root _ _) (conj Js(pass_frame s s ev bs tx msg fence first eq_refl))Word Run).
- intros q Q x y At(Px&W)Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(Ydq _(YbV 5)q Read x y None(YP _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YHH s x y ev bs tx msg fence first W(Yi7Z x y ev bs tx msg fence first Data D B))].
+assert(Orig:q=YdGs(YgV op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;split;[exact(YfbQ x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E)|exact(YHH s x y ev bs tx msg fence first W(Yi7X x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E))].
- intros site f args Q Here x body ls rt rv y At(Px&W)Key Enter E.
unfold YfbT in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbV 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YHH s x y ev bs tx msg fence first W(Yi7Z x y ev bs tx msg fence first Data D B))].
+apply bool_decide_spec in Charge;split;[|exact(YHH s x y ev bs tx msg fence first W(Yi7Y x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_introl Charge)Px Enter E))];eapply YdfJ;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;split;[|exact(YHH s x y ev bs tx msg fence first W(Yi7Y x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_intror Cost)Px Enter E))];eapply YdfJ;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem Yi7b op(s x:S)goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ylq s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgV op)(ev+n2w 240)%w ->reached(YKQ op)s goal x ->price_site goal=true ->YYO s x ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(YgcR op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfJ _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(Yi7a op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YHH s t x ev bs tx msg fence first Jt);apply(Yi7Z t x ev bs tx msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QQw.reached_byte_order _ _ _ _ At)].
Qed.
End QcMP.
Module QcMQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcU Qxo QbcT QbcQ QbcS Qx7 QT Qpg QU Qkh QYF QEB Qbc QPi Qax QRg Qan QZ Qap QAU Qf1 QaM QgB Q8w Qbj Quu QRH QcLE Qsi QG6 QQ Qa6 Qab Q7V QcLu Qai Q2z Q8g QbF2 Q8L Qao QJ Qac Qah Qaa QN QG QAs Qam Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Definition scratch_below(s:S)(rec:word 64):=exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n sp<=w2n rec.
Lemma Yi7c(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first:YfV s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->scratch_below s rec.
Proof.
intros(_& (fp&sp&_&G&_&H) &_);exists sp;auto.
Qed.
Lemma Yi7d op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->YfV mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YdR mid bs pl rows n bo arr tx log builder msg fence first ->YdGm mid ev val ->Ydeg mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi5L bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YTv,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(YgcH _ _ _ _(proj1(proj2(YgcP op Op)))Mu R Mark)as(-> & ->).
destruct(Ydes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnU mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yis mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(Ydeh mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YVt mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(YgcP op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
split.
{ apply(Yi7c u ev rec bs pl rows n bo arr tx log builder msg fence first).
exact(YdGq g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnU mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(YVt mid g _ _ eq_refl Placed)Dl(Project 1)Gate). }
refine(Yi5M u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi7e input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgV op)(ev+n2w 240)%w ->YrM(YeC op)z P ->reached(YeC op)z(YgcO op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgV op)]YiW ls rt ->reached QG.entry_call start YiW(set_locals ls(dec_clock s))) ->reached(YgcO op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->scratch_below x rec/\Yi5L bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcO,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yis s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(YgcH _ _ _ _(proj1(YgcI 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
split;[exact(Yi7c s ev rec bs pl rows n bo arr tx log builder msg fence first Live)|].
exact(Yi5M en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(YiW,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnU x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdGn en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdGg en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3b input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi7d op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yis y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YVt y mid ev rv eq_refl Placed)(Ydeh y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi7f input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->reached QG.entry_call start(Yi(YaA op))e ->reached(YeC op)e site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec/\Yi5L bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(proj1(YgcP op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgcV op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi7e input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgQ Yb0 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgV op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YNA s a _ _ _ l ty Call Enter)).
Qed.
End QcMQ.
Module QcMR.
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
Import Qjh Qeb QaA QgJ Qbe QaB Qjt QbXi QkL QbW4 QIx Qba5 QEG QbXp QbW5 Qar QT Q2P QU Qbc QbHO QbHQ QdI Qan Qbg Qaj QMS QgB Quu Qr1 QG6 QQ QbS QcH Qa6 Qaw Qs4 Qn5 QSw Qab Qai QbB QJ Qac Qah Q5O QgG Q0O Qaa QajA QaI QaR QN QG Qaz QaQ Qam QaW QxJ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Import extra.
Theorem Yi7g {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YeT s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YSB s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSB s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfR en tx buf)by(apply(Yxf s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YfgT entry z bs tx msg fence first O(Yhg en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfR entry tx buf)by(exact(Yxf en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbp entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfR u tx buf)by(exact(Yxf z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf5g u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(Yhg z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YSB mid t _ _ _ _ _ _ Imid All D B).
Qed.
Theorem Yi7h input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yao en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->YeW en bs key ->Ya en(strlit "addr")key ->YeT en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YqH en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yi guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi7i input ctxt s0 k ex ef v lower(ev sp:word 64)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->scratchStart<=w2n ev ->Ylw ex ef ev msg/\YeT ex ef bs tx msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run Sp Bound Floor.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfp ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yfp z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yfp u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Hit.
destruct(Yf5 en bs tx target Idx(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl))as(Kp&Kb).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
pose proof(eq_trans Ft1(eq_trans Ft2(YjL _ _ _ _ Tail2)):Yl ef=Yl z2)as Final.
split.
- split.
+destruct(YgRv input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Body ltac:(lia)Sponge target Kp Kb eq_refl Rm)as(_&Cell&_).
destruct(YgWY en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Cell2&_).
exact(eq_trans(proj1(Ygw z2 ef tx msg Final)) (eq_trans Cell2 Cell)).
+intros a H;rewrite(f_equal(@memory _ _)Final:memory ef=memory z2).
rewrite(Ydds en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 a ltac:(change(w2n Yz)with scratchStart;lia)).
exact(Y3i input ctxt s0 k en z v1 a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Rm target Kp eq_refl Sp ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- apply(YuG ex z2 ef bs tx msg fence first Final).
apply(Yqf ex en2 z2 bs tx msg fence first).
+apply(YuG ex z en2 bs tx msg fence first eq_refl).
apply(Yqf ex en z bs tx msg fence first).
*apply(YuG ex ex en bs tx msg fence first eq_refl);intros owns R;exists owns;auto.
*exact(Yi7h input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Rm Sponge target Kp Kb eq_refl).
+exact(Yi7g en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2).
Qed.
End QcMR.
Module QcMS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qbe Qxo QPD Qcf Q8h Qx7 QT Qkh Qax Qh7 QE0 Qap QaL Qf1 Qtw Qye Qbj QQw Qbw QpP Qsi QQ Qi2 Qab QBm QcMM QcMJ Q6i Qaf QJ Qac Qah Qbm QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Section Tail.
Context(o:S)(ev:word 64).
Local Abbreviation P:=(fun x:S=>FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Y77 o x ev).
Lemma Yi7j(s t:S):Yl t=Yl s ->P s ->P t.
Proof.
intros E(V&W);split;[rewrite(f_equal(@globals _ _)E:globals t=globals s);exact V|].
exact(Yi5V o s t ev W(YRf s t ev(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
Qed.
Lemma Yi7k main(s t:S):YH ev ->mapped s ->P s ->fallthrough_check sender_leaf(fun _=>false)main=true ->evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Run.
refine(YdFc main s P Yi7j sender_leaf(fun _=>false)_ ltac:(intros ? ? ? Bad;discriminate Bad)main Check s t(reached_root _ _)I Run).
intros q Pass x y R(V&J)E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;split;[rewrite(proj2(Ybl _ _ _ _ E));exact V|].
exact(Yi5V o x y ev J(Yi5Y ev Fe x y _ _ Store V E)).
- pose proof(Ydq _(YbV 12)q Read x y None(YP _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Yi5V o x y ev J(YRf x y ev Data D B)).
Qed.
End Tail.
Theorem Yi7l op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:code start=Yh ->reached QG.entry_call start(Yi(YaA op))e ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->reached(YeC op)e(Yi7I op)m ->rjbL o ev rec m ->Yi5Q m ev bs pl rows n bo arr tx log builder msg fence first ->reached(Yi7I op)m site x ->sender_site site=true ->Y77 m x ev.
Proof.
intros C Reach Op M Fe Gap At((Sx&_) &Bf&Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold Yi7I in Tail,At.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[discriminate Mk|].
pose proof(Yfi _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaU _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(Yc5 m u None(strlit "extend_memory")[Y17]E)as(b&ls&rt&rv&y&Enter&Body&Frame&_).
pose proof Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in*.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgQ Yb0 _ _ _ _ _ _(strlit "extend_memory")[Y17]Reach Rc(conj eq_refl eq_refl))as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNA m q _ _ _ ls rt Hq Enter))as Hit.
destruct(Yr0 start en C Hit)as(amount&Arg&Small).
destruct(Ypu en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Y:Y77 m y ev).
{ refine(conj D(conj B(conj _ _))).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdFG;lia|apply YdFG;lia]. }
assert(V:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact(proj1 P)).
pose proof(Yi7j m ev y u Frame(conj V Y))as Pu.
destruct(Yi7K op Op)as(_&_&Spine&_&Check).
destruct(YfJ _ _ _ _ _(Q8h.binding_spine_path sender_site YgTY sender_closed _
Spine u x site Cu Rest Mk))as(t&Run&Same).
pose proof(YQ _ _ _ _ E Mm)as Mu.
destruct(Yi7k m ev _ u t Fe Mu Pu Check Run)as(_&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yi5V m t x ev W);apply(YRf t x ev(eq_sym Same)).
+rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+rewrite Byte;exact(QQw.reached_byte_order _ _ _ _ Rest).
Qed.
End QcMS.
Module QcMT.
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
Import Qjh QaA Qbe QkL QbXj QbW5 Qar QT Q2P QU QbHP Qan QbEa Qaj QgB QOL QQ QbS Qa6 Qs4 Qn5 Q5I QWq Qab QBm Qai QJ Qaa QNq QaI QaR QNe QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yi7m input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yf5z en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
Lemma Yi7n input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yao en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->YeW en bs key ->Ya en(strlit "addr")key ->YeT en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YqH en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(Yf5w(Yi guestFn_get_account_optional)en en z key ret
bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M At)
(reached_root _ _)RM RO BsR TxR MsgR Kp Kb Ka(Yi7m input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O D At U P Run Low Sponge P88)Run)as(_&ROz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem Yi7o input ctxt initial k en t ret lower(ev sp:word 64)bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yak bs tx ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->Ya en(strlit "addr")key ->YdR en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n ev ->w2n sp<=w2n ev ->YdR t bs pl rows n bo arr tx log builder msg fence first/\
Ylw en t ev msg/\YeT en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM Sp Floor Bound.
destruct(Yf5 en bs tx key(proj2(proj2 RM))(or_introl(conj Hi Fit)))as(Kp&Kb).
pose proof(YgRw input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Addr(proj1 RM))as(_&Cell&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R&Cache&I).
pose proof(Yfga input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(Yis y);assumption|].
pose proof(Qaa.Yn _ _ _ _ _ _ Visit At)as Hit.
destruct(Yf5 x bs tx key I(or_introl(conj Hi Fit)))as(Kx&Bx).
split.
- split;[exact Cell|].
intros a A;change(memory last a=memory en a).
rewrite(f_equal fst Data:memory last=memory u).
exact(YfaB input ctxt initial k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
Hit R Kx eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)).
- apply(Yqf en y _ bs tx msg fence first).
+apply(Yqf en x y bs tx msg fence first).
*exact(proj2(YBT en x ev bs pl rows n bo arr tx log builder msg fence first(proj1 RM)
(YRf en x ev eq_refl eq_refl eq_refl))).
*exact(Yi7n input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P B ltac:(lia)R Sponge key Kx Bx eq_refl).
+intros owns R0;exists owns;split;[|auto].
lazymatch goal with|-Y7 ?fin _ _ _ _ _ _=>apply(Yi5W y fin bs tx msg fence first owns R0 Dom Byte)end.
*intros k0 _;change(FLOOKUP(globals last)k0=FLOOKUP(globals y)k0);rewrite(f_equal snd Data:globals last=globals u);reflexivity.
*intros a _;exact(f_equal(fun d=>fst d a)Data).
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
Import QcLP Qbe QkL Q3h Qxo QbW5 QbtI Qcf Qar Qx7 QT Qag Qpg Qkh Qax QE0 Qcc Qan QaJ QZ Qap Qf1 QgB QQw Quu Qsi QQ Qa6 Qab QcMT QcMQ Q7V QbdS QBm QcMK QcMJ Q6i Q7o Qai Qaf Qao QJ Qac Qah Qaa QN QG Qam Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")Ymw(YeC op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Definition Yi7p(x:S):=Yi5Q x ev bs pl rows n bo arr tx log builder msg fence first/\
Ylw o x ev msg/\YeT o x bs tx msg fence first.
Lemma Yi7q(x y:S):Yi7p x ->Yi5Q y ev bs pl rows n bo arr tx log builder msg fence first ->Ylw x y ev msg ->YeT x y bs tx msg fence first ->Yi7p y.
Proof.
intros(_&C&R)I C' R';exact(conj I(conj(Yql o x y ev msg C C')(Yqf o x y bs tx msg fence first R R'))).
Qed.
Lemma Yi7r(x y:S):Yi7p x ->Yi5Q y ev bs pl rows n bo arr tx log builder msg fence first ->Y77 x y ev ->Yi7p y.
Proof.
intros J Y W;destruct(YBT x y ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(proj1 J)))W)as(C&R).
exact(Yi7q x y J Y C R).
Qed.
Lemma Yi7s(x y:S):Yi7p x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Yi7p y.
Proof.
intros J E D B;apply(Yi7r x y J);[|exact(YRf x y ev E D B)].
destruct(proj1 J)as(V&I);split;[rewrite(f_equal snd E:globals y=globals x);exact V|].
exact(Yis x y _ _ _ _ _ _ _ _ _ _ _ _ I E D B).
Qed.
Lemma Yi7t(x y:S):Yl y=Yl x ->Yi7p x ->Yi7p y.
Proof.
intros E J;exact(Yi7s x y J(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)).
Qed.
Lemma Yi7u main(s t:S)allow:YH ev ->mapped s ->Yi7p s ->fallthrough_check sender_leaf allow main=true ->
(forall site f args,allow f=true ->YN site f args ->YdFb main s Yi7p site f args) ->evaluate(main,s)=(None,t) ->Yi7p t.
Proof.
intros Fe M I Check Calls Run.
refine(YdFc main s Yi7p Yi7t sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;apply(Yi7r x y J).
+exact(Yi5T ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store(proj1 J)E).
+exact(Yi5Y ev Fe x y _ _ Store(proj1(proj1 J))E).
- pose proof(Ydq _(YbV 12)q Read x y None(YP _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yi7s x y J Data D B).
Qed.
Lemma Yi7v x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->YH ev ->mapped x ->Yi7p x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Yi7p y.
Proof.
intros K Fe M I Enter Run;apply(Yi7r x y I).
- exact(Yi5U ev bs pl rows n bo arr tx log builder msg fence first Fe x y f args p ls rt rv K M(proj1 I)Enter Run).
- exact(Yi5Z ev Fe x y f args p ls rt rv K M(proj1(proj1 I))Enter Run).
Qed.
End Transit.
Theorem Yi7w input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->YfV e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->reached(YeC op)e(Yi7C op)z ->YdR z bs pl rows n bo arr tx log builder msg fence first ->scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yi7C op)z(Yi7I op)m ->Yi7p z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp&Sp&Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))). }
destruct(Yi7K op Op)as(_&Spine&_&Check&_).
destruct(YfJ _ _ _ _ _(QbtI.sequence_spine_path Yq9 YhCA expansion_closed _
Spine z m _(proj1 Mz)Rm eq_refl))as(t&Run&Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Initial:Yi7p z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]]. }
assert(T:Yi7p z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(Yi7u z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V&I).
destruct(YgQ Yq9 _ _ _ _ _ _ _ _ At R Here)as(site&Rx&Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Yi7J in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(YbV 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy&_&By&_).
exact(Yi7s z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yi7v z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yi7v z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YWz op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(Ysb a u e x y Yb0 _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty&Hit).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(F:Yl x=Yl z).
{ destruct Op as[->| ->].
- destruct(YgQ Yq9 _ _ _ _ _ _ _ _(reached_root(Yi7C 241)z)R Here)as(w&Q&H).
apply(Yi7F _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YN]in H;try contradiction;destruct H as[->_];reflexivity.
- pose proof(YaU _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No. }
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp. }
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Yi7o input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order
ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr(Yfp x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy&C&Reg).
refine(Yi7q z ev bs pl rows n bo arr tx log builder msg fence first en y(Yi7t z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Y5M en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy]. }
apply(Yi7s z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QQw.reached_byte_order _ _ _ _ Rm).
Qed.
End QcMU.
Module QcMV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbW4 Q3h Qxo QbcT QbW5 QbcQ QPD Qx7 Qb5 QT Qpg Qkh QPi Qax Qb0 QRg Qan QaJ Qap QAU Qf1 QbK QaM QgB Q8w Qbj QVD Quu Qrs QRH QpP Qsi QQ QbS Qa6 QSw Qab QcMI QcMQ Q7V QcML QbdS QcMR QVk QcME QBm QcMS QcMM QcMJ Q7o QcMU Qai Qaf Qao QJ Qac Qah Qaa QN QG Qd3 Qam QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi7x input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->reached QG.entry_call start(Yi(YaA op))e ->reached(YeC op)e site x ->lower<=clock x ->forallb(YaG mark allow)(functions guestAst)=true ->route_to Yi3e mark allow(YeC op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->mark site=true ->mark(paid_tail op)=false ->w2n rec<=w2n ev ->exists z,reached(YeC op)e(Yi7C op)z/\reached(Yi7C op)z site x/\
scratch_below z rec/\YdR z bs pl rows n bo arr tx log builder msg fence first/\
exists prior,reached(YeC op)e(paid_tail op)prior/\lower<=clock prior/\
YdR prior bs pl rows n bo arr tx log builder msg fence first/\
Ylw prior z ev msg/\YeT prior z bs tx msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No Gap.
destruct(YgcA Yi3e mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi7D op Op)in Edge;unfold Ydet in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yer _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;pose proof(YaU _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7D op Op);split;reflexivity).
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(YaE _ _ _ _ Rest)as Bound.
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi7f input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _
D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as((sp&Sp&BoundSp) &Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>change(clock x<=clock y)in Bound;pose proof(Yi3P input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YNA s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;split;[exists sp;split;[exact(Yde7(set_locals ls(dec_clock s))y sp rv Ms Sp B)|exact BoundSp]|];split;[apply(Yfp y);[reflexivity|exact Iy]|];exists s;split;[exact Price|split;[lia|split;[exact(Yfp(set_locals ls(dec_clock s))s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)|]]];pose proof Fr as(FloorEv&_);destruct(Yi7i input ctxt s0 k _ y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YNA s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B Sp ltac:(lia)FloorEv)as(Cells&Reg);split;[exact Cells|];lazymatch goal with|-YeT _ ?fin _ _ _ _ _=>apply(YuG s y fin bs tx msg fence first eq_refl)end;intros owns Rt;exact(Reg owns(Yhg s(set_locals ls(dec_clock s))_ _ _ _ _ _ eq_refl Rt))end.
Qed.
Lemma Yi7y input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->Yad a ev ->reached(YeC op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->YdR x bs pl rows n bo arr tx log builder msg fence first/\
exists z,reached(YeC op)e(paid_tail op)z/\lower<=clock z/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\
Ylw z x ev msg/\YeT z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7x input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site YgTY
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk
ltac:(rewrite(Yi7D op Op);reflexivity)ltac:(lia))as(z&Rz&Tail&Scratch&Iz&prior&Rp&Tp&Ip&Cp&Reg).
destruct(YgcA Yq9 sender_site YgTY sender_closed _ _(proj1(Yi7K op Op))z x site(YP _ _(proj1 M)_ _ Rz)Tail Mk)as(m&Rm&Rest).
pose proof(Yi7w input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im&C1&R1).
pose proof(Yn _ _ _ _ _ _ Rz Rm)as Am.
assert(Bank:rjbL e ev rec m).
{
refine(Yi7Q op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yy _)En:Yy e=Yy a)as E.
split;[exact(conj(Yep a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yem a e ev E Pb)|exact(proj1(proj1 J))]. }
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBa input ctxt s0 k lower a u e e ev rec Yb0 _ q av D U Saved Site Rd DRun Low Fe Gap Call(fun y b ls rt R Enter=>Yi6x input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)). }
apply orb_true_iff in W as[W|Al].
- exact(Yi6m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+exact(Yi7G input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av
D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+intros y b ls rt r t R;pose proof(YaU _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate No.
}
split.
- exact(Yi7R op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D)
(Yn _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yi7l op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D)
(Yn _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YBT m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2&R2).
exact(conj(Yql prior z x ev msg Cp(Yql z m x ev msg C1 C2))
(Yqf prior z x bs tx msg fence first Reg(Yqf z m x bs tx msg fence first R1 R2))).
Qed.
End QcMV.
Module QcMW.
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
Import Qadr Qbe QaB QY Qpg QU QEB Qbc QZ Qap Qadp QQ Qaw Qxn Qab QcMO QBm QJ Qac Qah Qae QeD Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Theorem Yi7z(s t:St)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp stop u last,Yo s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yo u stop/\
YYO s u ev bs tx msg fence first/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp&fp&top& (Ptr&_) &Ord) &_).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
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
{ apply(YdGX s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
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
exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|]]]].
split.
- assert(Old:forall q,w2n q+8<=w2n hp ->memory u q=memory s q).
{ intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem). }
split.
+split.
*destruct Live as(_&_&_&_&a&b& (h&_&_&_&H&_&_&_&_&_&Msg&Fit&_) &_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|right].
change(w2n stop<=scratchStart)in Limit;pose proof(proj1 Ev);lia.
+intros owns R;exists owns;split;[|auto].
apply(Ytw s u bs tx msg fence first owns hp stop R).
constructor;[exact Ptr|exact S|unfold stop,Yab;apply aligned_align|lia|apply Keys;discriminate|apply Keys;discriminate|exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]].
Qed.
Theorem Yi80(s t:St)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>YfV u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(YiW,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\YYO s z ev bs tx msg fence first) ->YYO s t ev bs tx msg fence first.
Proof.
intros M Ev Root P Live Run Code.
set(Q:=fun x=>P x/\YYO s x ev bs tx msg fence first).
assert(Same:forall x y:St,Yl y=Yl x ->Q x ->Q y).
{ intros x y E(Px&W);split;[|exact(YHH s x y ev bs tx msg fence first W(pass_frame x y ev bs tx msg fence first E))];apply(YnU x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]. }
assert(Read:forall p x y r,mapped x ->Q x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->Q y).
{ intros p x y r Mx(Px&W)Check E. pose proof(Ydq _(YbV 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);split;[exact(YnU x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px)|].
destruct Px as(_&_&_&_&a&b&R&_).
exact(YHH s x y ev bs tx msg fence first W(YBT x y ev bs pl rows n bo arr tx log builder msg fence first R(YRf x y ev G D B))). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGb,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao3 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:Q z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
cut(Q t);[intros H;exact(proj2 H)|].
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGc,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbV 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
destruct(Same z mid eq_refl Pz)as(Pmid&Wmid).
assert(Py:Q y).
{ split;[exact(YnU mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B Pmid)|].
destruct Pmid as(_&_&_&_&a&b0&R&_).
exact(YHH s mid y ev bs tx msg fence first Wmid(YBT mid y ev bs pl rows n bo arr tx log builder msg fence first R(YRf mid y ev Ec D B))). }
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Pg:Q gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YR4 YdGd,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YR4,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YR4 gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YR4 gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YQ _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(Yi7z after fin(strlit "da")YdGf YdGe ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root(proj1 Pa)Decision)as(hp&stop&u&out&_&_&_&_&Wu&Pu&R&RunQ&Eq).
apply(Same out fin Eq);exact(Read YdGe u out _(path_mapped _ _ _ _ Ma R) (conj Pu(YHH s after u ev bs tx msg fence first(proj2 Pa)Wu)) (proj2(proj2 delegation_readers))RunQ).
Qed.
End QcMW.
Module QcMX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcU Qxo QbcT QbW5 QbcQ QbcS QPD Qx7 Qb5 QT Qpg QU Qkh QYF QEB Qbc QPi Qax Qb0 Qan QaJ QZ Qap QAU Qf1 QbK QaM QgB Qbj Qrs QRH QcLE Qsi QG6 QQ QbS Qa6 Qab QcMV QcMQ Q7V QcLu QcMR QcMO QcMW Qai Q2z Q8g QbF2 Qao QJ Qac Qah Qaa QN QG QAs Qam QPe QiK Qau Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi81 op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args:
(op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->YfV mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YdR mid bs pl rows n bo arr tx log builder msg fence first ->YdGm mid ev val ->Ydeg mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->YYO mid x ev bs tx msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS. }
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YTv,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate(M:mapped g))as Mu.
destruct(YgcH _ _ _ _(proj1(proj2(YgcP op Op)))Mu R Mark)as(-> & ->).
apply(YHH mid g u ev bs tx msg fence first(pass_frame mid g ev bs tx msg fence first eq_refl)).
exact(Yi7W g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(YnU mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(YVt mid g _ _ eq_refl Placed)Dl(Project 1)Gate).
Qed.
Lemma Yi82 input ctxt s0 k lower(en y:S)ev rec bs pl rows n bo arr tx log builder msg fence first orig rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YiW en ->lower<=clock y ->mapped en ->YH ev ->w2n rec<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P en ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")orig ->Yd6 en bs tx orig ->evaluate(YiW,en)=(Some(panSem.Return rv),y) ->
(forall b ls rt val z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->P z) ->YYO en y ev bs tx msg fence first.
Proof.
intros D start U Saved Root Low M Fr Gap Floor Order P Live Ix A Key Call Inner.
refine(Yi80 en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv M Fr Fr Live Call _).
intros b ls rt val z Enter Run;split;[exact(Inner b ls rt val z Enter Run)|].
pose proof Enter as(vs&_&Found&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fc Found)as ->.
set(v:=set_locals ls(dec_clock en))in*.
assert(Path:reached YiW en(Yi guestFn_ext_code_of)v).
{ eapply reached_child;[apply reached_root|unfold YiW;econstructor;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ Path Call Run)as Time.
destruct(Yi5M en bs pl rows n bo arr tx log builder msg fence first _ orig _ ls rt M Floor Order Ix A Key Enter)as(Rt&target&Addr&Loc).
destruct(Yi7c en ev rec bs pl rows n bo arr tx log builder msg fence first Live)as(sp&Sp&Bound).
exact(YHH en v z ev bs tx msg fence first(pass_frame en v ev bs tx msg fence first eq_refl)
(Yi7i input ctxt s0 k v z val lower ev sp bs pl rows n bo arr tx log builder msg fence first target D(Yn _ _ _ _ _ _ Root Path)U Saved ltac:(lia)Floor Rt Order Addr Loc Run Sp ltac:(lia) (proj1 Fr))).
Qed.
Lemma Yi83 input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yak bs tx ->let P:=fun u=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgV op)(ev+n2w 240)%w ->YrM(YeC op)z P ->reached(YeC op)z(YgcO op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(YgV op)]YiW ls rt ->reached QG.entry_call start YiW(set_locals ls(dec_clock s))) ->reached(YgcO op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")[Var Local(strlit "code_address")] ->w2n rec<=w2n ev ->YYO s x ev bs tx msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Gap.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgcO,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yis s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(YgcH _ _ _ _(proj1(YgcI 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_&Bad);discriminate Bad.
- match goal with R:evaluate(YiW,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnU x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(YaE _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdGn en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdGg en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3b input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;pose proof(Yi82 input ctxt s0 k lower en y ev rec bs pl rows n bo arr tx log builder msg fence first orig rv D U Saved(Real _ _ Enter)ltac:(lia)Ms Fr Gap Floor Order(Same s en eq_refl Live)Ien Aen(or_introl Range)Call Inner)as Pass;refine(YHH s en x ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)
(YHH en y x ev bs tx msg fence first Pass(YHH y mid x ev bs tx msg fence first(pass_frame y mid ev bs tx msg fence first eq_refl)_)));refine(Yi81 op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site[Var Local(strlit "code_address")]Op(YQ _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yis y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YVt y mid ev rv eq_refl Placed)(Ydeh y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi84 input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->Yad a ev ->reached(YeC op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->YdR x bs pl rows n bo arr tx log builder msg fence first/\
exists z,reached(YeC op)e(YgcO op)z/\lower<=clock z/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\
Ylw z x ev msg/\YeT z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(Yi7y input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
assert(Call:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7D op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Yi7D op Op);reflexivity).
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(proj1(YgcP op Op))e mid _(proj1 M)Path Mark)as(s&Price&Tail).
destruct(YgcV op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live&Is&_) &Orig).
exists s;split;[exact Price|split;[pose proof(YaE _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YHH s mid x ev bs tx msg fence first _ Pass).
refine(Yi83 input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _
D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(YgQ Yb0 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(YgV op)]Rd Price(conj eq_refl eq_refl))as(q&R&H).
exact(Yn _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YNA s q _ _ _ l ty H Enter))).
Qed.
End QcMX.
Module Q7W.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhN QbcU Qxo QbcR QPD QbRQ Qb5 QT Qpg QU QPi Qax Qb0 QaJ Qap QAU QaF Qf1 QbK QgB Qbj Qrs QQ QP7 Qfq QbRP QcMO QcMP QBm QcMX Qai QbF2 QpY Qao QJ Qac Qah Qaa QN QG QeU QAs Qam QPe QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi85(s t:S)key f args ev cost:YrO f=Some cost ->mapped s ->YH ev ->YF s ev ->YxF s t key f args ->Y77 s t ev.
Proof.
intros Price M Fr Ev Bind.
destruct Bind as(vs&p&ls&sh&val&z&Args&Look&Run& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Frame:globals z=globals s/\forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory z a=memory s a).
{ unfold YrO in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YCC en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YEH en z ev sp val Ev Read Run)as(Gl&_&Mem).
split;[exact Gl|intros a A;apply Mem;exact(Yi5X ev Fr a 16 A ltac:(lia))].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwL en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
split;[exact Gl|intros a A;apply Mem;destruct A;[left;lia|right;lia]]. }
destruct Frame as(G&Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
refine(conj Dom(conj End(conj _ Keep))).
intros k In;change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);now rewrite G.
Qed.
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaG m ax)(functions guestAst)=true.
 
Lemma Yi86 ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:S)q bound,nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->Ylq s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\
Ylq z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\
YYO s z ev bs tx msg fence first/\
(scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
split;[apply pass_frame;reflexivity|cbn[scanned_to];exact Prev].
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(YrO _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yh)by exact C.
pose proof(YaU m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:YxF s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YQ _ _ _ _ B M)as Mu;pose proof(YgBj s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;pose proof(YZZ s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;pose proof(proj1 Ps)as(_&_&Stack&_);pose proof(YdFk key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdFj key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z&Path&Last&Mz&Pz&PassZ&Kz);exists z;split;[exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];split;[|cbn[scanned_to];rewrite Price;exact Kz];exact(YHH s(set_var k val(set_locals(locals s)z0))z ev bs tx msg fence first(YBT s _ ev bs pl rows n0 bo arr tx log builder msg fence first(proj1(proj1(proj2 Ps)))
(Yi85 s _ k f args ev cost Price M Fe(proj1 Stack)Bind))PassZ)end end.
Qed.
End PriceReach.
Theorem Yi87 op(e x:S)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YH ev ->let J:=fun u=>Ylq u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(YeC op)e goal x ->price_site goal=true ->YYO e x ev bs tx msg fence first.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YgTM op Op)as(Cut&_&Sc&_).
destruct(YgcU op Op)as(Scan&Check).
destruct(Yi86 price_site outside_price(YgV op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&PassZ&Kz).
apply(YHH e z x ev bs tx msg fence first PassZ).
exact(Yi7b op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz(Kz Sc)Rs Mk).
Qed.
Lemma Yi88 input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->Yad a ev ->reached(YeC op)e site x ->sender_site site=true ->YN site(strlit "get_account")args ->YdR x bs pl rows n bo arr tx log builder msg fence first/\
YYO a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor&Order&Ix&Handles).
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(Yi84 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)as(Result&mid&Path&Time&Im&Pass).
split;[exact Result|].
apply(YHH a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YHH e mid x ev bs tx msg fence first(Yi87 op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
Qed.
End Q7W.
Module QtY.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD QcMH QcMI QcMN Q7o Qxo Qf1 QaF QgB QVS QZd QbW5 Qee QY Qgl Q7W QcMO QkL.
Import Qku.
 
Definition Yi89(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->Yom(dec_clock x).
Lemma Yi8A start lower:Yi89 start lower ->Yi6n start lower.
Proof.
intros Core head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op
bs pl rows n bo arr tx log builder msg fence first(ev&rec&r&t&Fr&Lo&Gap&Stack&RM&Rows&Links).
exact(Yic(dec_clock x)bs pl rows n bo arr tx log builder msg fence first RM(Core head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op)).
Qed.
 
Lemma Yi8B(s:state 64 HostMemory.HostMemory)ev rec msg bs pl rows n bo arr tx log builder other fence first:Yl3 bs pl rows n bo arr tx log builder other fence first s ->Yaz s ev rec ->Ybg s ev msg ->YbW s msg 152/\YbW s msg 160.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&_& (hp&Rows) &_)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
exact(YB6 s hp ev a b msg Rows L).
Qed.
Definition Yi8C(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yao a bs pl rows n bo arr tx log builder msg fence first/\
Ybg a ev msg/\YcB bs tx msg fence first x ev.
Import Qvn.
Theorem Yi8D input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi89 start lower ->Ymg start lower ->Yi8C start lower ->Yi6g start lower(fun v=>v=242) (fun a z _=>YgBm a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror E242)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8B a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Yic(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycm a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgC4 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YRh input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBa input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6x input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3s input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YKy 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycm a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6m input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
Theorem Yi8E input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi89 start lower ->Ymg start lower ->Yi8C start lower ->YgBp start lower ->YgBl start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,YgBm a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(Yg7L start x y u pc Bx Run Ey P2).
exact(Yi8D input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz).
Qed.
Theorem Yi8F input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi89 start lower ->Ymg start lower ->Yi8C start lower ->Yi6g start lower(fun v=>v=241) (fun a z _=>YgBq a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi8B a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Yic(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycm a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YKV(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgC5 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YRh input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBa input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6x input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3s input ctxt s0 k lower a u e e ev rec Yb0 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi88 input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5k 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHH x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YKy 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycm a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5i _(Yi7B input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi7G input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6m input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
Theorem selected_call input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi89 start lower ->Ymg start lower ->Yi8C start lower ->YgBt start lower ->YgBp start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgBq a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg7L start x y u pc Bx Run Ey P2).
exact(Yi8F input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz).
Qed.
End QtY.
Module QcMY.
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
Import QbI Qo3 QT Qax Qap QbU QFy Qbp QbNM QCF QYH QpP Qyw QQ QjI Qaw Qab Qao QJ Qbu QN QbRO Qad.
Open Scope N_scope.
Definition creation_setup f:=Ydx Yh4 f||bool_decide(f=strlit "get_account").
Definition Yi8G(q:prog 64):=match q with|panLang.Call _ f _|DecCall _ _ f _ _=>creation_setup f&&negb(bool_decide(f=strlit "extend_memory")) &&negb(bool_decide(f=strlit "get_account"))
|_=>false end.
Definition Yi8H:=Eval vm_compute in grow_bad Yi8G[]20.
Definition creation_prefix(double:bool):=before_mark Yjk(Yi(if double then guestFn_op_create2 else guestFn_op_create)).
Local Opaque Yh guestAst evaluate Yi8H.
End QcMY.
Module Qt7.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD QcMH QcMI QcMN Q7o Qxo Qf1 QaF QgB QVS QZd QbW5 Qee QY Qgl Q7W QcMO QkL.
Import Qku.
 
Import QtY QcMY Qkd QbEX QbEZ QYH Qb0 QjX QrR QQ.
Definition Yfj(d:bool):=Yi(if d then guestFn_op_create2 else guestFn_op_create).
Definition creation_writers(d:bool) {F}(e:state 64 F)ev rec:=
(d=false ->forall site args,YN site(strlit "get_account")args ->YcF(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\
(forall site f args,(if d then Yfa4 f else YfZu f)=true ->f<>strlit "alloc" ->YN site f args ->YcF(creation_prefix d)e(rjbL e ev rec)site f args) /\
(forall en,reached(Yfj d)e YbF en ->YfzZ e ev rec en) /\
(forall u2 last2 exn,reached(Yfj d)e YcT u2 ->qbb e ev rec u2 ->evaluate(YcT,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End Qt7.
Module QcMZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHs QTl Q8h Qkd Qax QbU Qbp Qcl Qbk Qao QJ Qac QN Qt7 QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Definition Yi8I(q:prog 64):=match q with|Seq(If _(Raise _ _)panLang.Skip) (Dec k _ _ _) =>bool_decide(k=strlit "call_data")
|_=>false end.
Definition Yi8J f:=bool_decide(f=strlit "generic_create").
Definition Yi8K(q:prog 64):=match q with|DecCall _ _ f _ _|panLang.Call _ f _=>Yi8J f|_=>false end.
Definition Yi8L:=Eval vm_compute in grow_bad Yi8K[]20.
Definition Yi8M f:=negb(Ydx Yi8L f).
Example generic_origin_tables:forallb(YqQ Yi8I Yi8J)(functions guestAst)=true/\
forallb(YaG(YhY Yi8I(fun _=>false))(fun _=>true))(functions guestAst)=true/\
forallb(YaG Yi8K Yi8M)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example generic_op_shape d:excludes_site(YhY Yi8I(fun _=>false))(fun _=>true)(Yfj d)=true/\
Yi8I(Yfj d)=false/\
checked_binding_spine Yi8K Yi8M(Yfj d)=true/\
before_mark Yi8K(Yfj d)=QHs.creation_prefix d.
Proof. destruct d;vm_compute;repeat split;reflexivity. Qed.
Lemma YXS d(e en:S):code e=Yh ->reached(Yfj d)e YbF en ->exists pre,evaluate(QHs.creation_prefix d,e)=(None,pre) /\Yl en=Yl pre.
Proof.
intros C R.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Yf2 Yi8I(fun _=>false)Yi8J D Par(Yfj d)e en YbF C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi8K q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi8K Yi8M Closed _ Spine e x q C At Mark)as Path.
destruct(Yz0 _ _ _ _ _ Path)as(pre&Run&Frame).
rewrite Cut in Run;exists pre;split;[exact Run|exact(eq_sym Frame)].
Qed.
End QcMZ.
Module QcMa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHs QTl Q8h Qkd Qax QbU Qbp Qcl Qbk Qao QJ Qac QN Qt7 QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import QcMZ Q0m QYH QaN Qb0w QbcE QbcF QbcD QU Qae Qad Qab QQ.
Import ListNotations.
Lemma Yi8N target(u:S)p s:caller_path Yi8K target u p s ->Yjk target=true ->caller_path Yjk target u p s.
Proof.
intros P On.
assert(Off:forall q,Yi8K q=false ->Yjk q=false)by(intros q;destruct q;cbn;auto).
induction P as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- apply at_mark;exact On.
- eapply after_dec;[exact(Off _ Mk)|exact Ev|exact Sh|exact IH].
- eapply after_seq;[exact(Off _ Mk)|exact Ev|exact IH].
- eapply after_bind;first[exact(Off _ Mk)|eassumption|reflexivity].
Qed.
Lemma Yi8O d(e en:S):mapped e ->reached(Yfj d)e YbF en ->exists u prior ca,caller_path Yjk(YCd d)u(creation_body d)e/\
evaluate(creation_cut true d,e)=(None,prior) /\Yo prior ca/\
(w2n ca<=w2n Yz ->w2n ca+24<=w2n(Yab ca(n2w 24))) /\
Ya en(strlit "contract_address")ca.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct generic_origin_tables as(D&Par&Closed).
destruct(generic_op_shape d)as(Safe&Off&Spine&Cut).
destruct(Yf2 Yi8I(fun _=>false)Yi8J D Par(Yfj d)e en YbF C Safe Off R eq_refl)as(q&x&At&Edge& [Bad|(f&args&ls&rt&N&Here&Enter& ->)]).
{ discriminate Bad. }
assert(Mark:Yi8K q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact N. }
pose proof(binding_spine_path Yi8K Yi8M Closed _ Spine e x q C At Mark)as Path.
assert(First:first_mark Yi8K(Yfj d)=Some(YCd d))by(destruct d;vm_compute;reflexivity).
pose proof(Yeh2 _ _ _ _ _ Path)as Fst;rewrite First in Fst;injection Fst as<-.
destruct Here as[Ef Ea];subst f args.
pose proof(Yi8N _ _ _ _ Path eq_refl)as P.
destruct(Ygbq e x d M P)as(y&z&ca&To&Hp&_&_&Room&Limit&_&LocalKey&_).
destruct(Yz0 _ _ _ _ _ To)as(prior&E&Frame).
rewrite Ygbr in E.
exists x,prior,ca;refine(conj P(conj E(conj _(conj Room _)))).
- unfold Yo;rewrite(f_equal globals Frame:globals prior=globals y);exact Hp.
- exact(Ygbn x d ls rt ca(proj1(path_mapped _ _ _ _ M At))LocalKey Enter).
Qed.
End QcMa.
Module QcMb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHs Q0m Qbci Qbck QbcD Qjn Qsq Qan Qcd QYH QaN Qmj QRV Qd6 QQ Qbk Qfq QaR QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Import alignment.
Import QJ QcMa QcMZ Qhe QU QaI Qkd Qt7 Qb6 Qac.
Theorem Yi8P(h en:S)second bs pl rows n bo arr tx log builder msg fence first:mapped h ->Scratch h ->reached(Yfj second)h YbF en ->w2n YG<=w2n bs ->
(forall early prior,evaluate(creation_cut early second,h)=(None,prior) ->Yao prior bs pl rows n bo arr tx log builder msg fence first) ->exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca.
Proof.
intros M ScratchH At Floor Tables.
destruct(Yi8O second h en M At)as(u&prior&ca&Path&Cut&Hp&Room&Arg).
destruct(YXS second h en(proj1 M)At)as(pre&Exec&Entry).
pose proof(Tables false pre Exec)as Now.
pose proof(Tables true prior Cut)as(hp&old&fresh&warm&L).
pose proof(Yc3 prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_&Al&Limit&BT&Th&Fm&Msg&Top&FH&_).
specialize(Room Limit).
destruct(YgdI h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' &_&B' &_).
pose proof Now as(endp&os&fs&ws&Pend&_&Cap&_&_&_&_&_&Bs&Ts&_).
pose proof(Yc3 pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YIi prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C))
(Ytc prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(YqZ prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yab ca(n2w 24))old fresh warm L New(Ylx ca _)ltac:(lia)
(eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.
destruct(YgdN prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yab ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)as(Bot&Region).
exists ca;split;[exact Arg|].
exact(Yca pre en bs tx msg fence first ca(Ya4 pre en _ _ _ _ _ Entry)
(conj Al(conj Bot Region))).
Qed.
End QcMb.
Module QcMc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZc QbbS QbbV QbbR Q8h Q6h Qkd Qb3D QZ Qap Qbp QaN Qbk QBm Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Local Abbreviation cut_body:=(before_mark gc_m1 YbF).
Example Yi8Q:checked_binding_spine account_mark YgZg cut_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8R(en x:S)site args:code en=Yh ->reached cut_body en site x ->YN site(strlit "get_account")args ->caller_path account_mark sender_site x YbF en/\args=sender_args.
Proof.
intros C At Here.
assert(Mark:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgZg YXn _ Yi8Q en x site C At Mark)as Path.
change(caller_path account_mark site x(before_mark gc_m1 YbF)en)in Path.
rewrite YgZr in Path|-*.
cbn[before_mark gc_m1 YfZw sender_read size_guard]in Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfS4 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfS4 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3D.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfS4 _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfS4 _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
assert(Ends:forall q z,caller_path account_mark site x q z ->account_mark q=true ->site=q/\x=z).
{ intros q z H On;inversion H;subst;try congruence;split;reflexivity. }
destruct(Ends _ _ Last eq_refl)as(-> & ->).
split.
- eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
- exact(eq_sym(proj2 Here)).
Qed.
Lemma Yi8S(s t:S)ev:YH ev ->YIF s t ev ->Y77 s t ev.
Proof.
intros(Lo&Hi&_) (G&D&B&W).
refine(conj D(conj B(conj _ _))).
- intros k In;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcMc.
Module QcMd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbW QZc QbbS QbbV QbbR QbdW Qkg Q6h Qkd Qax Qb3D QbU QaN QQ Qbk Qab QJ Qac QN QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import ListNotations.
Definition Yi8T(p:prog 64):bool:=match p with Seq(panLang.Call _ f[Var Local k])_=>bool_decide(f=strlit "warm_address") &&bool_decide(k=strlit "contract_address")
|_=>false end.
Definition Yi8U:=Eval vm_compute in grow_bad Yi8T[]20.
Definition Yi8V f:=negb(Ydx Yi8U f).
Example warming_closed:forallb(YaG Yi8T Yi8V)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warming_spine:checked_sequence_spine Yi8T Yi8V YbF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8W(s w:S)k sh f args b:caller_path Yi8T YgO w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path Yi8T YgO w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;eassumption]. Qed.
Lemma warming_origin(en w:S):mapped en ->reached YbF en YgO w ->exists x p ls rt rv z,caller_path account_mark sender_site x YbF en/\
QJ.entry_call x(strlit "get_account")sender_args p ls rt/\
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\Yl w=Yl z/\
FLOOKUP(locals w)(strlit "sender_address")=FLOOKUP(locals x)(strlit "sender_address").
Proof.
intros M At.
pose proof(sequence_spine_path Yi8T Yi8V warming_closed YbF warming_spine en w YgO(proj1 M)At eq_refl)as Path.
rewrite YgZr in Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfS4 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfS4 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3D.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfS4 _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfS4 _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
assert(AtX:caller_path account_mark sender_site x YbF en).
{ rewrite YgZr;unfold x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
}
rewrite sender_binding in Last.
destruct(Yi8W _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Next).
exists x,p,ls,rt,rv,z;refine(conj AtX(conj Enter(conj Run _))).
rewrite YgZv in Next.
destruct(Yi8W _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Tail).
assert(Cx:code x=Yh)by exact(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ AtX))).
assert(Cz:code z=Yh).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_&_&_&_&_&_&Code&_).
rewrite Code;exact Cx. }
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
pose proof(YgZw post t _ _ _ _ Cz E Call)as Frame.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3D.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3D.YSE _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgZz _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-;split;[exact Frame|].
unfold post;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QcMd.
Module QcMe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbI QZc Qbfb Qee Qb6 Qkg QY QT Qkd QcM3 QcMc QcMd QcLm Qan QaJ QZ QbD Qap QaF QgB Quu QQ QbS Qa6 Qab QBm QZd QVS Q6i Qai QJ Qac Qaa QN QG Qa5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QS1 Qjn QbdW QcM1 Qhe QcLn Qlx.
Definition warm_sender(h:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first sp,YH ev/\YF h ev/\Ybh h/\
YdR h bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first h ev/\
w2n YG<=w2n bs/\Yak bs tx/\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\
Yj h ev 168=Yj h msg 152.
Definition Y5Y(h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,YH ev/\YF h ev/\Ybh h/\
YdR h bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first h ev/\
w2n YG<=w2n bs/\Yak bs tx/\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\
Yj h ev 168=Yj h msg 152.
Definition Y9E(s:S)ev bs tx msg fence first ca:=exists pl rows n bo arr log builder,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152/\YjQ s msg 152/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yak bs tx/\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender.
Theorem Yi8X input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->Y5Y h ev bs tx msg fence first ->reached YbF h YgO w ->Yi50 w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjQ h msg 152 ->Y9E w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkQ h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8S h x ev Fr Clear)as Outer.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylu bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGz true x tx addr).
{ destruct(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 x bs tx addr(proj2(proj2 Ix))(Yi5h x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfp x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ylu bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya4 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi6D input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfp z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi51 w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjQ w msg 152).
{ apply(Y4H z w msg Frame);apply Linked;apply(Y4H x c msg eq_refl).
refine(Yi5v h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Ys7 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8T Yi8V warming_closed YbF warming_spine h w YgO(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YelY(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yca z w bs tx msg fence first ca(Ya4 z w _ _ _ _ _ Frame)
(Yca c z bs tx msg fence first ca Move(Yca x c bs tx msg fence first ca(Ya4 x c _ _ _ _ _ eq_refl)
(YR6 h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YKR c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|split].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ylu bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya4 z w _ _ _ _ _ Frame X(Move X R)). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIW input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Theorem Yi8Y input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->Y5Y h ev bs tx msg fence first ->reached YbF h YgO w ->Yi50 w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjQ h msg 152 ->Yi53 w ev).
Proof.
intros D start U P Site Rd Run Low M Sender Reach.
destruct(Yi8X input ctxt s0 k lower a u h w ev bs tx msg fence first
D U P Site Rd Run Low M Sender Reach)as(Row&Reads).
split;[exact Row|].
intros ca K C Tr.
destruct(Reads ca K C Tr)as(pl&rows&n&bo&arr&log&builder&Facts).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca;exact Facts.
Qed.
End QcMe.
Module QcMf.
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
Import Qbe QhN QbcC QHs QJb QyR QT Qot QcM6 QbEX Qkh Qan Qcx QZ Qap QbU Qcd QYH Qqv QpP Qyw QQ QjI Qfb Qbk QeF Qab Qao QJ Qbu Qah Qby Qkx QN QG Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi8Z(start e:S)ev rec(second:bool):panSem.code start=Yh ->reached QG.entry_call start(Yi(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yb5 e Yc9 Yc8 YG ->
(second=false ->forall site args,YN site(strlit "get_account")args ->YcF(creation_prefix second)e(rjbL e ev rec)site(strlit "get_account")args) ->Yd0(creation_prefix second)e(rjbL e ev rec)(creation_prefix second).
Proof.
intros Cs Root M Fe Gap Layout Writers.
pose proof(Yi6N e ev rec second M Layout Fe Gap)as Pair.
set(o:=e).
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
enough(Scan:forall n q,Yj9(pair_store second n)(effect_function(Ygbh second)5)q=true ->Yd0(creation_prefix second)e Q q)by exact(Scan _ _(Ygbi second)).
intros n;induction n using lt_wf_ind.
intros stmt Check.
refine(YAp(creation_prefix second)e Q T _(Yo1 _ _ Q T(Ygbh second)_ M 5)M(pair_store second n)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Ygbh in B;rewrite !orb_true_iff in B;destruct B as[[Core|Cr]|[Ex|Ga]].
4:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
exact(Writers Off site args Here x p ls rt r0 z At Ix Enter Body Fl). }
3:{ apply bool_decide_spec in Ex;subst f.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFA start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl). }
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfZt in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
apply andb_true_iff in Core as[B Disabled];apply Bool.negb_true_iff in Disabled.
unfold YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
6:congruence.
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- intros q Sp.
destruct(YpH q)eqn:L.
+intros x r0 z At Ix Body Fl;destruct q;try discriminate L.
exact(Yfyz x z o ev rec _ _ r0 L Fe Gap Ix Body Fl).
+destruct(Ygbj _ _ _ Sp L)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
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
Import Qjh QbI QZc Qbfb Qee QT Qkd QcLR QcMc QbD Qap Qbp QaF QgB QQ Qab QBm QZd QVS Q6i QXZ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Definition Yi8a(h:S):=exists ev bs pl rows n bo arr tx log builder msg fence first,YH ev/\YF h ev/\Ybh h/\
YdR h bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first h ev.
Lemma sender_runtime(h:S):mapped h ->Yi8a h ->YTy(before_mark gc_m1 YbF)h(strlit "get_account")Y6g.
Proof.
intros M(ev&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Fr&Ev&Emp&Idx&Target)site args x p ls rt Here Route Enter.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8R h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkQ h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8S h x ev Fr Clear)as Outer.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylu bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGz true x tx addr).
{ destruct(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 x bs tx addr(proj2(proj2 Ix))(Yi5h x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YRx x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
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
Import QHs QT QcM0 Qkd QcMA QU Qhe QbcD QcMb QkC QcMe QY Qac QcMZ QcMf QcM4 QcMg QcM9 Qan QaJ Qap Qcd QYH QpP QQ Qa6 QVS Qai QJ Qbu Qah Qaa QN QG Qt7 QcM1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi8b input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yd0(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(Yfj d)e YbF en ->Yi8a en/\
(Yj e ev 168=Yj e msg 152 ->Y5Y en ev bs tx msg fence first) /\
Yi5t e en msg/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8Z start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi3s input ctxt s0 k lower a u e e ev rec Yjk(Yi guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5s start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YXS d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6Y e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi6Z input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yy HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi6F ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y4H pre en msg Frame(Links H))|]. refine(Yi8P e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(YeX en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcMh.
Module QcMi.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbw QbC Qax QN QT Q1S Qbj.
Import words.
Import QbdS Qbp Qcf QbRO QbU Qaa Qa4 Qf1 Qk7 Qbk Qah.
Local Opaque evaluate Yh guestAst.
Import Qkd.
Section Cut.
Variables(stop target:prog 64->bool) (allowed:funname->bool).
 
Fixpoint enclosing_cut(p:prog 64):option(prog 64):=if stop p then Some p else if target p then None else
match p with|Seq a b=>if excludes_site target allowed a then enclosing_cut b else None|Dec _ _ _ b=>enclosing_cut b|DecCall _ _ f _ b=>if allowed f then enclosing_cut b else None|_=>None end.
Hypothesis closed:forallb(YaG target allowed)(functions guestAst)=true.
Lemma Yi8c {F} p:forall cut,enclosing_cut p=Some cut ->forall(s t:state 64 F)goal,code s=Yh ->reached p s goal t ->target goal=true ->exists u,reached p s cut u/\reached cut u goal t.
Proof.
induction p;intros cut Q st last goal C Reach Mark;cbn[enclosing_cut]in Q;destruct(stop _)eqn:Off in Q.
all:try solve[injection Q as<-;exists st;exact(conj(reached_root _ _)Reach)].
all:destruct(target _)eqn:No in Q;try discriminate Q.
all:destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|];pose proof(Yfi _ _ _ _ C Edge)as Cu.
- inversion Edge;subst.
destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(excludes_site _ _ _)eqn:L in Q;[|discriminate Q].
inversion Edge;subst.
+pose proof(YaU target allowed closed _ _ _ _ Cu L Tail);congruence.
+destruct(IHp2 _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
- destruct(allowed _)eqn:A in Q;[|discriminate Q].
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer target allowed closed _ _ _ _ _ _ C E A)as Bad end.
pose proof(YaU target allowed closed _ _ _ _ Cu Bad Tail);congruence.
+destruct(IHp _ Q _ _ _ Cu Tail Mark)as(v&R&T).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|exact T].
Qed.
End Cut.
Import string.
Import ListNotations.
Definition Yi8d(p:prog 64):bool:=match p with|Seq(panLang.Call _ f _)(Seq(panLang.Store _ _)_)=>bool_decide(f=strlit "increment_nonce")
|Dec k One _ _=>bool_decide(k=strlit "reservoir")
|_=>false end.
Definition Yi8e:=Eval vm_compute in grow_bad Yi8d[]20.
Definition Yi8f f:=negb(Ydx Yi8e f).
Example nonce_safe_closed:forallb(YaG Yi8d Yi8f)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_common_cut:enclosing_cut gc_m2 Yi8d Yi8f YbF=Some gc_t2.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8g {F}(en u:state 64 F)branch:code en=Yh ->reached YbF en branch u ->
(branch=gc_col \/branch=YcT) ->exists v,reached YbF en gc_t2 v/\reached gc_t2 v branch u.
Proof.
intros C At Arms.
refine(Yi8c gc_m2 Yi8d Yi8f nonce_safe_closed _ _ nonce_common_cut en u branch C At _).
destruct Arms as[->| ->];reflexivity.
Qed.
Import QB9 QbE Qaf.
Local Definition Yi8h(p:prog 64):=match p with|Seq a b=>excludes_site Yi8d Yi8f a&&excludes_site Yi8d Yi8f b|Dec _ _ _ b=>excludes_site Yi8d Yi8f b|panLang.Skip=>true|_=>false end.
Local Lemma Yi8i {F}(s t:state 64 F)p q:Yi8h p=true ->code s=Yh ->reached p s q t ->Yi8d q=true ->t=s.
Proof.
intros Check C At Mark.
destruct(Ya2 _ _ _ _ At)as[[_ E]|(a&u&Edge&Within)];[symmetry;exact E|].
pose proof(Yfi _ _ _ _ C Edge)as Cu.
destruct p;try discriminate Check;cbn[Yi8h]in Check;inversion Edge;subst;try apply andb_true_iff in Check as[H1 H2];exfalso;match goal with H:excludes_site _ _ ?p=true,R:reached ?p _ _ _|- _=>pose proof(YaU Yi8d Yi8f nonce_safe_closed _ _ _ _ Cu H R);congruence end.
Qed.
Local Lemma Yi8j {F} g a b(s y:state 64 F)p:child_run(If g a b)s p y ->y=s/\(p=a \/p=b).
Proof.
intro Edge;inversion Edge;subst;split;[reflexivity|].
match goal with|- (if ?cond then _ else _)=_ \/_=>destruct cond;auto end.
Qed.
Lemma Yi8k(en u:state 64 HostMemory.HostMemory)branch:code en=Yh ->reached YbF en branch u ->
(branch=gc_col \/branch=YcT) ->reached YbF en gc_t2 u.
Proof.
intros C At Arms.
destruct(Yi8g en u branch C At Arms)as(v&R&Tail).
assert(Mark:Yi8d branch=true)by(destruct Arms as[->| ->];reflexivity).
pose proof(YP _ _ C _ _ R)as Cv.
enough(u=v)by(now subst u).
rewrite(proj2 gc_cut2)in Tail.
destruct(Ya2 _ _ _ _ Tail)as[[_ Eq]|(q&x&Edge&Within)];[symmetry;exact Eq|].
pose proof(Yfi _ _ _ _ Cv Edge)as Cx.
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)].
- destruct(Ya2 _ _ _ _ Within)as[[_ Eq]|(p&y&Choose&More)];[symmetry;exact Eq|].
destruct(Yi8j _ _ _ _ _ _ Choose)as(-> & [->| ->]).
+exact(Yi8i _ _ gc_col _ eq_refl Cv More Mark).
+exact(Yi8i _ _ panLang.Skip _ eq_refl Cv More Mark).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval v gc_c2)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(False_rect _(Yghb v x Run))|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exact(Yi8i _ _ YcT _ eq_refl Cv Within Mark).
Qed.
Import QcMd QbdW.
Definition Yi8l:=Eval vm_compute in grow_bad gc_m2[]20.
Definition Yi8m f:=negb(Ydx Yi8l f).
Example collision_safe_closed:forallb(YaG gc_m2 Yi8m)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example before_collision:enclosing_cut Yi8T gc_m2 Yi8m YbF=Some YgO.
Proof. vm_compute;reflexivity. Qed.
Example collision_spine:checked_sequence_spine gc_m2 Yi8m YgO=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi8n(en u:state 64 HostMemory.HostMemory)branch:code en=Yh ->reached YbF en branch u ->
(branch=gc_col \/branch=YcT) ->exists w,reached YbF en YgO w/\caller_path gc_m2 gc_t2 u YgO w.
Proof.
intros C At Arms.
pose proof(Yi8k en u branch C At Arms)as Hit.
destruct(Yi8c Yi8T gc_m2 Yi8m collision_safe_closed _ _ before_collision
en u gc_t2 C Hit eq_refl)as(w&Enter&Path).
exists w;exact(conj Enter(sequence_spine_path gc_m2 Yi8m collision_safe_closed _ collision_spine
w u gc_t2(YP _ _ C _ _ Enter)Path eq_refl)).
Qed.
End QcMi.
Module QcMj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHs QTl Q8h Qkd Qax QbU Qbp Qcl Qbk Qao QJ Qac QN Qt7 QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import QcMZ QcMi Q0m QEr QYH Qam Qaf Qaa Qbw Qbj.
Example handler_nonce_cut d:enclosing_cut Yi8K Yi8d Yi8f(Yfj d)=Some(YCd d).
Proof. destruct d;vm_compute;reflexivity. Qed.
Example after_start_clear:excludes_site Yi8d Yi8f QEr.after_started=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi8o d(e t:S):code e=Yh ->reached(Yfj d)e YcT t ->exists en,reached(Yfj d)e YbF en/\reached YbF en YcT t.
Proof.
intros C At.
destruct(Yi8c Yi8K Yi8d Yi8f nonce_safe_closed _ _(handler_nonce_cut d)e t YcT C At eq_refl)as(x&Enter&Path).
pose proof(YP _ _ C _ _ Enter)as Cx.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(b&y&Edge&Within)];[discriminate Bad|].
pose proof(Yfi _ _ _ _ Cx Edge)as Cy.
pose proof(reached_child _ _ _ _ _ _ Enter Edge)as R.
unfold YCd in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx YfZs Lookup)as Body;subst b end.
eexists;exact(conj R Within).
- exfalso;pose proof(YaU Yi8d Yi8f nonce_safe_closed _ _ _ _ Cy after_start_clear Within)as Bad.
discriminate Bad.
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
Import QSa Qee Qb6 QY QcLy Qsq Qan QZ Qap QaF QgB QakO Quu Qmj Qd6 QBm Q6i Qac QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Qbc5.
Lemma Yi8p(x z:S)bs pl rows n bo arr tx log builder msg fence first hp stop rec:window_output x z hp stop bs rec ->YdR x bs pl rows n bo arr tx log builder msg fence first ->YdR z bs pl rows n bo arr tx log builder msg fence first/\
Yb8 x z bs tx msg fence first.
Proof.
intros Out(RM&Cache&Idx).
destruct RM as(h&old&fresh&warm&L).
pose proof(Yc3 x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(window_low _ _ _ _ _ _ Out a(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(unfold YgbM;cbn[List.map List.In];tauto))as BG.
pose proof(G(strlit "ts")ltac:(unfold YgbM;cbn[List.map List.In];tauto))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(YqZ x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(YdgN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(YZM x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
exact Pass.
Qed.
End QcMk.
Module QcMl.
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
Import QbH Qbc4 Qbc5 Qcs QT Qa2 Qav QRg Qan Qdk Qaj QdA QfX QQ Qcz Qab Qai Qg2 Qaf Qao QJ Qcn QJe QN QG Qb3P Qae Qad.
Import Qbc6 QcLf QbcA Qbbv Qb9I Qb9N QnQ QaI QbNM QFy QrR QjX QkC Qaa Qac Qap Qsi QU QbS Qgl Qbu QQK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
Import QcMk QgB Qbc1 Qbby Qb6 Qee QaR QaA Quu QnS QaF QkL QBm.
Import Qb9L Qbc5 QY QZ Qaq.
Theorem Yi8q input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye6 s bs 72 20 key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Yj t msg 32=Yj s msg 32/\
YF t ev/\YdR t bs pl rows n bo arr tx log builder msg fence first/\
YeT s t bs tx msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(f_equal(fun z=>Yj z msg 32)Eq)|].
split;[unfold YF;rewrite(f_equal globals Eq:globals t=globals s);exact Act|].
split;[exact(Yfp s t _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)|].
intros X R;exists X;exact(conj(Ya4 s t _ _ _ _ _ Eq X R)(fun _ _ H=>H)). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycm s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf62 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YnK s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgbE x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfp s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4m input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yw1 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Yw1;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgbV input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi8p a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(Yfp y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
{ assert(E:Yj y msg 32=Yj x msg 32).
{ unfold Yj;refine(Yf5y x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark
fence(w2n first-w2n fence)_(or_intror(conj eq_refl eq_refl))_).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Yj in*;rewrite(f_equal memory Et:memory t=memory b),
(window_low _ _ _ _ _ _ Out(msg+n2w 32)%w),
(f_equal memory Ea:memory a=memory y),E,(f_equal memory Ex:memory x=memory s);[reflexivity| |];rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
- unfold YF;rewrite(f_equal globals Et:globals t=globals b).
rewrite(window_globals _ _ _ _ _ _ Out _(or_introl eq_refl)),Ka by(unfold Yw1;cbn[List.map List.In];tauto).
rewrite(f_equal globals Ex:globals x=globals s);exact Act.
- split;[exact(Yfp b t _ _ _ _ _ _ _ _ _ _ _ _ Et Ib)|].
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yij x bs tx msg fence first O X R(Ya4 s x _ _ _ _ _ Ex X Old))as Joined.
assert(Y:Y7 y bs tx msg fence first Both).
{ refine(proj1(YgbA x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined _ _ _)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
exists Both;split;[|intros;now right].
exact(Ya4 b t _ _ _ _ _ Et Both(Pass Both(Ya4 y a _ _ _ _ _ Ea Both Y))).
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
Import Qjh Qeb QbI QaB QT QU Qnm Qap QS1 QbEa QFy Qbp Qaj QbNM QVD QrR QpP QQ QbS Qbk Qaj8 QML Qc5 Qab Qai Qaf Qao QOQ QJ Qgl Qac Qbm QgG QnS Qaa QaI QN QkC Qqq QnQ QG QaQ Qam Qaid Qaj7.
Import QcLQ QVS Qsi Q9f QjX QaJ SiteTracker QhC QaU Qbu.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLR QcLg QcLh Qbbv Qfb Qfc QbS Qgl Qaa QnS Qan QaI QU QrR.
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Import QcMl QcM3 QgB Qhe Qee QbZc QkL Qb6 QS1 QaF Quu Qa6.
Import QY.
Theorem Yi8r input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yak bs tx ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Yj z msg 32=Yj en msg 32/\
YF z ev/\YdR z bs pl rows n bo arr tx log builder msg fence first/\
YeT en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yca en e bs tx msg fence first target(Ya4 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6D input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfp en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfp mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YUH mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(Ys7 e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YKR e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Yi8q input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YnK mid x _ _ _ _ eq_refl Bk)Ixx)as(MsgKeep&ActL&IL&Move).
split.
{ unfold Yj;rewrite(f_equal memory Frame:memory z=memory last).
exact(eq_trans MsgKeep(Cells 32 ltac:(lia))). }
split;[unfold YF;rewrite(f_equal globals Frame:globals z=globals last);exact ActL|].
split;[exact(Yfp last z _ _ _ _ _ _ _ _ _ _ _ _ Frame IL)|].
intros X R.
pose proof(Pass X(Ya4 en e _ _ _ _ _ eq_refl X R))as Rm.
destruct(Move X(Ya4 mid x _ _ _ _ _ eq_refl X Rm))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 last z _ _ _ _ _ Frame Y Ry)Keep).
Qed.
Theorem Yi8s input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yak bs tx ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->YdR en bs pl rows n bo arr tx log builder msg fence first ->YF z ev/\YdR z bs pl rows n bo arr tx log builder msg fence first/\
YeT en z bs tx msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
exact(proj2(Yi8r input ctxt s0 k en z ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix)).
Qed.
End QcMm.
Module QcMn.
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
Import QbbZ QU7 QT QcLv Qkd QcLi QcLj QcLR QcLw QcLn QcLm QaJ Qbp QQ QbS Qab Qai Qj0 QJ Qjq Qaa QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QB9 QZc QMK QNP QaF QyZ Qao Qeq QU Qac.
Definition nonce_part(hit:bool):=if hit then gc_col else before_mark Ysu YcT.
 
Lemma Yi8t(s x:S)ev hit q args:mapped s ->YF s ev ->lreach(nonce_part hit)s q x ->YN q(strlit "increment_nonce")args ->gas_step s x ev/\YZz s x/\args=sender_args.
Proof.
intros M A R Here.
assert(Head:forall tail u,lreach(Seq YZW tail)u q x ->hasc(strlit "increment_nonce")tail=false ->u=x/\args=sender_args).
{ intros tail u Path Clear.
destruct(YeD _ _ _ _ _ Path)as[[->_]|[N|(z&_&Z)]].
- contradiction.
- destruct(YFC _ _ _ _ _ _ N)as(-> & ->);exact(conj eq_refl(eq_sym(proj2 Here))).
- exfalso;exact(YgF _ _ _ _ _ _ Z Here Clear). }
destruct hit.
- change(lreach(Seq YZW(nonce_tail true))s q x)in R.
pose proof(Head _ _ R ltac:(vm_compute;reflexivity))as(-> & ->);repeat split;intros;reflexivity.
- set(slot:=match YcT with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcT with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
set(tail:=before_mark Ysu(nonce_tail false)).
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq YZW tail)))s q x)in R.
destruct(YlZ _ _ _ _ _ _ _ R)as[[->_]|(v&_&_&Path)];[contradiction|].
destruct(YeD _ _ _ _ _ Path)as[[->_]|[N|(u&Write&Z)]].
+contradiction.
+exfalso;exact(YgF _ _ _ _ _ _ N Here ltac:(vm_compute;reflexivity)).
+pose proof(Head _ _ Z ltac:(vm_compute;reflexivity))as(-> & ->).
assert(G:Ygaj ev store)by(apply Ygam;vm_compute;reflexivity).
destruct(G(set_var(strlit "reservoir")v s)x None M A(or_introl eq_refl)Write)as(Step&Loc).
split;[exact Step|split;[|reflexivity]].
intros k I;rewrite(Loc eq_refl k I);unfold set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
Qed.
End QcMn.
Module QcMo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbI QZc Qbfb Qee Qb6 Qkg QY QT Qkd QcM3 QcMc QcMd QcLm Qan QaJ QZ QbD Qap QaF QgB Quu QQ QbS Qa6 Qab QBm QZd QVS Q6i Qai QJ Qac Qaa QN QG Qa5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QS1 Qjn QbdW QcM1 Qhe QcLn Qlx.
Import QcMn SiteTracker Qsi QMK QNP QcLS QcLR Qao QhC QaI QbM3 QaD Qaz.
Definition Yi8u(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,YH ev/\YF s ev/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "sender_address")addr/\Ycv bs tx msg fence first s addr.
Lemma nonce_read(s:S)hit:mapped s ->Yi8u s ->YTy(nonce_part hit)s(strlit "increment_nonce")Yi4C ->YTy(nonce_part hit)s(strlit "increment_nonce")Yi4D.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0)Edits site args x p ls rt Here Route Enter.
destruct(Yi8t s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Edits site _ x p ls rt Here Route Enter)as Edit.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct Edit as[Edit|Indexed];[left|now right].
split;[|exact Edit].
assert(Outer:Y77 s x ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBT s x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first s x(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A))))as Read.
pose proof(Ylu bs tx msg fence first s x addr Pass Key0)as Key.
assert(Phase:YGz true x tx addr).
{ destruct(Ywn bs tx msg fence first x addr Key(proj2(proj2 Read)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 x bs tx addr(proj2(proj2 Read))(Yi5h x bs pl rows n bo arr tx log builder msg fence first addr Read Low))).
- left;left;exact(conj(proj1(proj2(proj2 Read)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj(proj1(Yfp x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Read))
(conj(readable_frame true x c tx addr eq_refl Phase)Addr)).
Qed.
End QcMo.
Module QcMp.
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
Import QcLP QbI QMK QU7 Qhe QNP Qb6 QT QU QcLe QcLn QZ QaF Quu QQ QBm Q6i Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QcMm QcMo Qee Qa6 Qan QgB Qap.
Definition Yi8v(s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,w2n YG<=w2n bs/\YdR s bs pl rows n bo arr tx log builder msg fence first/\
Ycb s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\
Yak bs tx/\YH ev/\YF s ev/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender.
Lemma Yi8w input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi8v s ->QJ.entry_call s(strlit "account_deployable")QU7.YnY b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi8u(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8s input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created)
(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yfp z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)(conj _ _)))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylu bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.
Lemma Yi8x(s t:S)ev:Yi8v s ->YF s ev ->gas_step s t ev ->YZz s t ->Yi8v t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Y77 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBT s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YR6 s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _ _))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ylu bs tx msg fence first s t sender Pass Key).
Qed.
End QcMp.
Module QcMq.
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
Import QcLP QbI QMK QU7 Qhe QNP Qb6 QT QU QcLe QcLn QZ QaF Quu QQ QBm Q6i Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QcMp Qee Qa6 Qan QgB Qap.
Lemma Yi8y input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi8v s ->QJ.entry_call s(strlit "is_account_alive")QU7.YnY b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi8v(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4l input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfp z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yca z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _ _)))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y5M en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylu bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya4 z q _ _ _ _ _ eq_refl X(Pass X(Ya4 s en _ _ _ _ _ eq_refl X R))).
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
Import QMK QU7 QNP QcLn QaF QQ Qbk Qj0 Qao Qjq QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Import QbbZ QcMi Qkd QJ Qaa Qbp Q6h Qb3D Qkg QaN.
Definition Yi8z ev(p:prog 64):=forall(s u:S),mapped s ->YF s ev ->caller_path gc_m2 gc_t2 u p s ->exists x,reached p s YGc x/\gas_step s x ev/\YZz s x/\
caller_path gc_m2 gc_t2 u YGc x.
Lemma nonce_decl ev k sh e q:~Ygag k ->Yi8z ev q ->Yi8z ev(Dec k sh e q).
Proof.
intros Ne Q s u M Act Route.
destruct(YfS4 _ _ _ _ _ _ _ _ Route eq_refl)as(v&E&Shape&Rest).
destruct(Q(set_var k v s)u M Act Rest)as(x&At&G&L&A).
exists x;split.
- eapply Yn;[eapply reached_child;[apply reached_root|apply dec_run;[exact E|exact Shape]]|exact At].
- split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma Yi90 ev p q:Ygaj ev p ->gc_m2(Seq p q)=false ->Yi8z ev q ->Yi8z ev(Seq p q).
Proof.
intros Gas Off Q s u M Act Route.
destruct(Qb3D.path_seq _ _ _ _ _ _ Route Off)as(z&Run&Rest).
destruct(Gas s z None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Az:YF z ev)by(unfold YF;rewrite(proj1 G);exact Act).
destruct(Q z u(YQ _ _ _ _ Run M)Az Rest)as(x&At&H&L&A).
exists x;split.
- exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Run))At).
- exact(conj(Ygai _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))A)).
Qed.
Theorem Yi91 ev:Yi8z ev YTd.
Proof.
apply nonce_decl;[unfold Ygag;intros[H|H];discriminate H|].
apply Yi90.
- apply gas_if,Ygan;[apply Ygal;unfold Ygag;intros[H|H];discriminate H|apply Ygak].
- reflexivity.
- apply nonce_decl;[unfold Ygag;intros[H|H];discriminate H|].
apply nonce_decl;[unfold Ygag;intros[H|H];discriminate H|].
apply Yi90;[apply Ygam;vm_compute;reflexivity|reflexivity|].
change(Yi8z ev YGc).
intros s u M A R;exists s;split;[apply reached_root|split;[repeat split;intros;reflexivity|]].
split;[unfold YZz;intros;reflexivity|exact R].
Qed.
Import QcMq QcMo QcMp QaJ QG QbS Qai Qab.
Lemma Ye62(s w:S)k sh f args b:caller_path gc_m2 gc_t2 w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
shape_of v=sh/\shape_of v=rt/\
caller_path gc_m2 gc_t2 w b(set_var k v(set_locals(locals s)mid)).
Proof.
intros Path;inversion Path;subst;do 5 eexists;repeat split;first[eassumption|reflexivity].
Qed.
Theorem Yi92 input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbF en branch t ->(branch=gc_col \/branch=YcT) ->
(forall w s,reached YbF en YgO w ->evaluate(YtS,w)=(None,s) ->Yi8v s) ->Yi8u t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8n en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgaC,YgaG in E,Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye62 _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi8y input ctxt s0 k lower s z b ls rt v D U P(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi91 ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi8x q x ev Post Active Gas Names)as X.
unfold YGc in PathX,Reach.
destruct(Ye62 _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&_&_&End).
pose proof(Qb3D.YSE _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
exact(Yi8w input ctxt s0 k lower x last p l ty val D U P(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)).
Qed.
End QcMr.
Module QcMs.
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
Import QbI QU7 Qhe Qb6 QY QT QU Qkd QcLj QcLR QcLl QcLm Qlx Qan Qcx Qap Qbp QaF QgB Quu Qsi QQ Qab QVS Qbl Qj0 QJ Qac Qby Qjq QN SiteTracker Qaz.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qa6 Qee QcLn QcMp QFy.
Lemma Yi93(s t:S)ev:mapped s ->Yi53 s ev ->evaluate(YtS,s)=(None,t) ->Yi8v t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read)Run.
destruct(Y7b s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi4y s t ev(Yaa(memory s)ev 168)ca M K Ev(conj(Ycg s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(Ylu bs tx msg fence first s t sender Move Read))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin),
(YWB en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YWB en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcMs.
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
Import SourceSemantics Parameters.
Import QHs Qcf Qpi QjF QT QU QbEZ Qkd QWN QyZ Qb0 Qap QbK QEr QRl QYH QjX QrR QpP QaN QQ Qbk Qab QJ Qbu Qac Qaa QN QG QR9 Qau Q9f.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem Yi94 {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yd0(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) ->
(forall en,reached(Yi guestFn_op_create)e YbF en ->Yhyr e ev rec en) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_create,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/
(exists u2 last2,reached(Yi guestFn_op_create)e YcT u2/\qbb e ev rec u2/\
evaluate(YcT,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgK _ _ _ _ YfZr _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(Yfa0 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypi e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhyt en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yg6 e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMK post w' e ev rec QEr.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ysz QEr.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(Yg6 e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfzP u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QEr.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
Theorem Yi95 {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yd0(creation_prefix false)e(rjbL e ev rec)(creation_prefix false) ->
(forall en,reached(Yi guestFn_op_create)e YbF en ->Yhyr e ev rec en) ->Yaz e ev rec ->Yad e ev ->Y8 e ->
(forall u2 last2 exn,reached(Yi guestFn_op_create)e YcT u2 ->qbb e ev rec u2 ->evaluate(YcT,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yi guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDJ _ _ _ YfZr _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(Yfa0 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypi e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(Yhyu en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(Yg6 e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(Yg6 e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhyt en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yg6 e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMK post w' e ev rec QEr.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ysz QEr.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(Yg6 e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfzP u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2q _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
Theorem Yi96 {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yd0(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) ->
(forall en,reached(Yi guestFn_op_create2)e YbF en ->Yhyr e ev rec en) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_create2,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/
(exists u2 last2,reached(Yi guestFn_op_create2)e YcT u2/\qbb e ev rec u2/\
evaluate(YcT,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgK _ _ _ _ create2_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(Yfa6 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypi e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhyt en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yg6 e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMK post w' e ev rec QEr.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ysz QEr.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(Yg6 e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfzP u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QEr.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
Theorem Yi97 {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create2)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yd0(creation_prefix true)e(rjbL e ev rec)(creation_prefix true) ->
(forall en,reached(Yi guestFn_op_create2)e YbF en ->Yhyr e ev rec en) ->Yaz e ev rec ->Yad e ev ->Y8 e ->
(forall u2 last2 exn,reached(Yi guestFn_op_create2)e YcT u2 ->qbb e ev rec u2 ->evaluate(YcT,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yi guestFn_op_create2,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Prefix WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDJ _ _ _ create2_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Prefix e _ t(reached_root _ _)Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix e None pre(reached_root _ _)Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(Yfa6 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypi e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(Yhyu en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(Yg6 e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(Yg6 e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yhyt en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yg6 e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMK post w' e ev rec QEr.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ysz QEr.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(Yg6 e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfzP u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2q _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QcMt.
Module QcMu.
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
Import BBCall QtP Qqm QHs Qpi QT QU Qkd QbEY QcMt QbRL Qj2 Qb0 QaJ Qap Qf1 QbK Qaj QjX QrR QpP QQ Qbk Qab QJ Qbu Qac Qah Qil Qaa QN QG Qd3 Qt7 Qau.
Import Q9f.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Definition pair_ready(d:bool) {F}(e:state 64 F)ev rec:=Yd0(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
(forall en,reached(Yfj d)e YbF en ->Yhyr e ev rec en) /\
(forall u2 last2 exn,reached(Yfj d)e YcT u2 ->qbb e ev rec u2 ->evaluate(YcT,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Theorem Yi98 {F}(start s t:state 64 F)ev rec:panSem.code start=Yh ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yi guestFn_op_create)e ->reached QG.entry_call start(Yi guestFn_op_create)e ->Yl e=Yl(YaZ s(n2w 240)) ->pair_ready false e ev rec) ->evaluate(YA,s)=(None,t) ->
(YdA s t ev rec/\Yad t ev) \/(exists z,Y5P s z 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiN YA s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ s(n2w 240))=Yh)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YgBT s t ev rec(n2w 240)(fun z=>Y5P s z 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaZ s(n2w 240)) ->Yy h=Yy s/\mapped h/\Yaz h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yep s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold Y8,YaK in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yy h=Yy s ->Yl z=Yl t' ->qbb h ev rec t' ->YdA s z ev rec/\YiQ z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy F)HEnd).
pose proof(Yep t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yfa1 _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(YaA 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi94 start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yfa2 _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(YaA 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi95 start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
Theorem Yi99 {F}(start s t:state 64 F)ev rec:panSem.code start=Yh ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yi guestFn_op_create2)e ->reached QG.entry_call start(Yi guestFn_op_create2)e ->Yl e=Yl(YaZ s(n2w 245)) ->pair_ready true e ev rec) ->evaluate(YA,s)=(None,t) ->
(YdA s t ev rec/\Yad t ev) \/(exists z,Y5P s z 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiN YA s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ s(n2w 245))=Yh)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YgBT s t ev rec(n2w 245)(fun z=>Y5P s z 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaZ s(n2w 245)) ->Yy h=Yy s/\mapped h/\Yaz h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yep s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold Y8,YaK in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yy h=Yy s ->Yl z=Yl t' ->qbb h ev rec t' ->YdA s z ev rec/\YiQ z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy F)HEnd).
pose proof(Yep t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yfa1 _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(YaA 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi96 start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&_&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[exact Rest|exact SF2]]]]].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yfa2 _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(YaA 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi97 start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
 
 
End QcMu.
Module QcMv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaA QaB QY QT QU QaH QQ Qaw Qa9 Qac Qah QJ Ql7 Qoy QcD QaI Qaq Qas QaQ Qae Qbq QaW.
Import QN.
Import QzI QFy Qg2 Qdk Qa2 Qfb QbM3 Q9f QkY.
Import Parameters.
Open Scope N_scope.
Local Abbreviation mark_created:=(Yi guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdZ 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:mark_created=Seq created_mark marked_return.
Proof. reflexivity. Qed.
End QcMv.
Module QcMw.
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
Import QdC Qcf QjF QT Qkd Q9f QcLR QcLU QEJ QcLS QyZ QaJ Qap Qbp Qaj QCF QjX QrR Qsi QQ Qfb Qab Qai Qao QJ QhC Qaa QN SiteTracker QG QR9 Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QU QcMv QcLb QkY QbM3 QaI Qaz QaD QbI QbNM QkC QFy Qg2 Qa2.
End QcMw.
Module QcMx.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK Q9f.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD QcMH QcMI QcMN Q7o Qxo Qf1 QaF QgB QVS QZd QbW5 Qee QY Qgl Q7W QcMO QkL.
Import Qku.
 
Import QtY QcMY Qkd QbEX QbEZ QYH Qb0 QjX QrR QQ.
Import Qt7 QHs QcMf QcMu QbEM Qkc Qag Qav Qcd Qan.
Definition Yi9A(d:bool) {F}(e:state 64 F)ev rec:=
(d=false ->forall site args,YN site(strlit "get_account")args ->YcF(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\
(forall en,reached(Yfj d)e YbF en ->Yhyr e ev rec en) /\
(forall u2 last2 exn,reached(Yfj d)e YcT u2 ->qbb e ev rec u2 ->evaluate(YcT,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
Definition pair_entries {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start YA s ->evaluate(YA,s)=(None,u) ->lower<=clock u ->Yaz s ev rec ->YH ev ->w2n rec+104<=w2n ev ->
(reached YA s(Yi guestFn_op_create)e ->reached QG.entry_call start(Yi guestFn_op_create)e ->Yl e=Yl(YaZ s(n2w 240)) ->Yi9A false e ev rec) /\
(reached YA s(Yi guestFn_op_create2)e ->reached QG.entry_call start(Yi guestFn_op_create2)e ->Yl e=Yl(YaZ s(n2w 245)) ->Yi9A true e ev rec).
End QcMx.
Module QcMy.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK Q9f.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD QcMH QcMI QcMN Q7o Qxo Qf1 QaF QgB QVS QZd QbW5 QY Qgl Q7W QcMO QkL.
Import Qku.
 
Import QtY QcMY Qkd QbEX QbEZ QYH Qb0 QjX QrR QQ.
Import Qt7 QHs QcMf QcMu QbEM Qkc Qag Qav Qcd Qan.
Import QcMx Qah QcM0 Qd3 Quu Qau QbK QcW Qqm Qee.
Definition Yi9B(d:bool) {F}(e:state 64 F)ev rec:=
(forall en,reached(Yfj d)e YbF en ->Yhyr e ev rec en) /\
(forall u2 last2 exn,reached(Yfj d)e YcT u2 ->qbb e ev rec u2 ->evaluate(YcT,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End QcMy.
Module QcMz.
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
Import Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK Q9f.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD QcMH QcMI QcMN Q7o Qxo Qf1 QaF QgB QVS QZd QbW5 QY Qgl Q7W QcMO QkL.
Import Qku.
 
Import QtY QcMY Qkd QbEX QbEZ QYH Qb0 QjX QrR QQ.
Import Qt7 QHs QcMf QcMu QbEM Qkc Qag Qav Qcd Qan.
Import QcMx Qah QcM0 Qd3 Quu Qau QbK QcW Qqm Qee.
Import QcMy Qaa QcLR QhC QcLQ QcLi QcLj QcLS QcLW.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QcMz.
Module QcN0.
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
Import QcLc QcLW Qey QbRU Qi8 Qfr QtP QbRV QkF QcLd Qb2 Qvp QU Qjd Qca Qdp QaM Qex Qet Qch Qjv Qai Qjj Qej Qer QdF QJ Qv5 Qia Qct QN Qwm QwX QG QvN QmX QlA Qam QbPO QCj QcMB QbU Qao QT Qac QqY QbRR Qqm QVD QpP Qbu QaJ QEs QbRM Qaj QjI Qk7 QQ Qab Quz QbRX QcE3 QcG3 Q0u QZK Q9f.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Qwo QbEN QO7 Qfq Qh8 Qrs QaI Qb5 QiK QaK Qbx Qa1 Qba FrameIterationWork Qdb QaE Qat QbZ QAa QcW BBCopy Qak Qje Qb0 Qap.
Import ListNotations.
Import QnR Q8d QPi QbRW QcM Qpg.
Import QcMC.
Import QbRS BBCall Qbp Qx7 Qvn Q0I QVk.
Import Qve QcME Qsi QcMG QPD QcMH QcMI QcMN Q7o Qxo Qf1 QaF QgB QVS QZd QbW5 QY Qgl Q7W QcMO QkL.
Import Qku.
 
Import QtY QcMY Qkd QbEX QbEZ QYH Qb0 QjX QrR QQ.
Import Qt7 QHs QcMf QcMu QbEM Qkc Qag Qav Qcd Qan.
Import QcMx Qah QcM0 Qd3 Quu Qau QbK QcW Qqm Qee.
Import QcMy Qaa QcLR QhC QcLQ QcLi QcLj QcLS QcLW.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcMz QcMw QyZ QkY.
End QcN0.
Module QcN1.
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
Import QcLc.
Import Qey BBCall Qfr BBCopy QtP Qqm QkF Qee QcLd Qb2 Qdb Qvp Qkd QcLi Q9f QcLj QcLR QcMh QcLS QcMu QcMw QcMg QcLW QcLm Qjd Qav Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qbp Qaj QaM QgB QcE3 Q0u QbEM Qcd Qet Quu QpP Qbx Qch Qa1 QQ QaK Qa6 Qje Qjv Qab QVS Qai QaE Qjj Qej Qer QdF QJ Qac Qah Qv5 Qia Qct Qaa QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX QlA QCj Qvn Qve QtY Qt7 QcMy QcN0 QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9C ev(en:RunState):=YTy(before_mark gc_m1 YbF)en(strlit "get_account")Y6g/\
(forall s,reached YbF en gc_col s ->YTy gc_col s(strlit "increment_nonce")Yi4D) /\
(forall s,reached YbF en YgO s ->let root:=before_mark gc_m2 YgO in
Yi50 s ev/\
YTy root s(strlit "is_account_alive")Y6g/\
YTy root s(strlit "account_deployable")deploy_seed).
Definition inputs92(d:bool) (e:RunState)ev rec:=
(forall en,reached(Yfj d)e YbF en ->Yi9C ev en) /\
(forall u2,reached(Yfj d)e YcT u2 ->tail_sites e ev rec u2).
Lemma Yi9D input ctxt s0 k lower(a u e:RunState)ev rec d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached YA a(Yfj d)e ->inputs92 d e ev rec ->Yi9B d e ev rec.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
split.
2:{ intros u2 last2 exn At I Run.
exact(Yi4P input ctxt s0 k lower a u u2 last2 e ev rec exn
D U P Site(Yn _ _ _ _ _ _ Rd At)Body Low Fr Gap(T u2 At)I Run). }
intros en At.
destruct(G en At)as(Get&Inc&Others).
pose proof(Yn _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site R))as Me.
split;[|split].
- intros site f args Name Here;unfold YZc in Name;apply bool_decide_spec in Name;subst f.
exact(Yi48 input ctxt s0 k lower a u en e ev rec gc_m1 YbF site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YPs in Name;apply bool_decide_spec in Name;subst f.
exact(Yi4F input ctxt s0 k lower a u s e ev rec gc_col site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YND in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(Yi52 s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(Yi4s input ctxt s0 k lower a u s e ev rec gc_m2 YgO site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(Yi4q input ctxt s0 k lower a u s e ev rec gc_m2 YgO site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcN1.
Module QcN2.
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
Import QcLc.
Import Qey BBCall Qfr BBCopy QtP Qqm QkF Qee QcLd Qb2 Qdb Qvp Qkd QcLi Q9f QcLj QcLR QcMh QcLS QcMu QcMw QcMg QcLW QcLm Qjd Qav Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qbp Qaj QaM QgB QcE3 Q0u QbEM Qcd Qet Quu QpP Qbx Qch Qa1 QQ QaK Qa6 Qje Qjv Qab QVS Qai QaE Qjj Qej Qer QdF QJ Qac Qah Qv5 Qia Qct Qaa QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX QlA QCj Qvn Qve QtY Qt7 QcMy QcN0 QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcN1 QcMe QY QcM1 QcLn QcLx Qlx Qhe QU.
End QcN2.
Module QcN3.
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
Import QcLc.
Import Qey BBCall Qfr BBCopy QtP Qqm QkF Qee QcLd Qb2 Qdb Qvp Qkd QcLi Q9f QcLj QcLR QcMh QcLS QcMu QcMw QcMg QcLW QcLm Qjd Qav Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qbp Qaj QaM QgB QcE3 Q0u QbEM Qcd Qet Quu QpP Qbx Qch Qa1 QQ QaK Qa6 Qje Qjv Qab QVS Qai QaE Qjj Qej Qer QdF QJ Qac Qah Qv5 Qia Qct Qaa QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX QlA QCj Qvn Qve QtY Qt7 QcMy QcN0 QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcN1 QcMe QY QcM1 QcLn QcLx Qlx Qhe QU.
Import QcN2 Qh8 QbRW QcM Qbii Qcx Qb5 QaF Qi8.
 
Lemma Yi9E(s:RunState)ev rec msg bs pl rows n bo arr tx log builder other fence first:Yl3 bs pl rows n bo arr tx log builder other fence first s ->Yaz s ev rec ->Yj s ev 168=Yj s msg 152 ->YjQ s msg 152.
Proof.
intros(e&r&a&b&Fr&Lo&Gap&Stack&Mem)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YF in E,E2;rewrite E2 in E;injection E as<-.
destruct(Ygro s bs pl rows n bo arr tx log builder other fence first ev a b Mem)as(_&_&A&_).
destruct Mem as(_&_&Link&_).
intros hp P;destruct(A hp P)as(q&H&R).
exists q;split;[|exact R].
rewrite<-L,<-H,!Ybp,Link;reflexivity.
Qed.
End QcN3.
Module QcN4.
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
Import QcLc.
Import Qey BBCall Qfr BBCopy QtP Qqm QkF Qee QcLd Qb2 Qdb Qvp Qkd QcLi Q9f QcLj QcLR QcMh QcLS QcMu QcMw QcMg QcLW QcLm Qjd Qav Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qbp Qaj QaM QgB QcE3 Q0u QbEM Qcd Qet Quu QpP Qbx Qch Qa1 QQ QaK Qa6 Qje Qjv Qab QVS Qai QaE Qjj Qej Qer QdF QJ Qac Qah Qv5 Qia Qct Qaa QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX QlA QCj Qvn Qve QtY Qt7 QcMy QcN0 QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QcN1 QcMe QY QcM1 QcLn QcLx Qlx Qhe QU.
Import QcN2 Qh8 QbRW QcM Qbii Qcx Qb5 QaF Qi8.
Import QcN3 QcMn QcMo QcMr QcMj QcMs QyZ QkY.
Definition Yi9F(d:bool)(e:RunState):=
(forall en,reached(Yfj d)e YbF en ->forall s,reached YbF en gc_col s ->YTy gc_col s(strlit "increment_nonce")Yi4C) /\
(forall u2,reached(Yfj d)e YcT u2 ->YTy(before_mark Ysu YcT)u2(strlit "increment_nonce")Yi4C/\
forall w last ex,tail_active u2 ->reached YcT u2 YhV w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4e w).
End QcN4.
Module QcN5.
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
Import Qcf QjF QT Qkd Q9f QcLR QcLU QEJ QcLS QyZ QaJ Qap Qbp Qaj QCF QjX QrR Qsi QQ Qfb Qab Qai Qao QJ QhC Qaa QN SiteTracker QG QR9 Qam.
Import QaN Qac QaB QcLW QgG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ysu YcT).
Lemma Yi9G input ctxt s0 k lower(a u h last o:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YcT h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YTy prefix h(strlit "increment_nonce")Yi4D ->qbb o ev rec h ->evaluate(YcT,h)=(Some(panSem.Return v),last) ->exists w mid,reached YcT h YhV w/\qbb o ev rec w/\
evaluate(YhV,w)=(None,mid) /\Yl last=Yl mid.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
assert(W:Yhyn o ev rec prefix h YS4).
{ intros site f args Name Here;unfold YS4,YPs in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4O input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi4J input ctxt s0 k lower a u h o ev rec Ysu YcT site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(YgK _ _ _ _ sc_cut _ _ _ _ _(reached_root YcT h)Run)as(w&lst&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhyo h pre o ev rec _ None YS4 tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(Ypi o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(YaD YhV _ _ _ _ eq_refl Bind)as(m&Sc&Ret).
exists w,m;exact(conj(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(conj Iw(conj Sc(eq_trans Exit(YjL _ _ _ _ Ret))))).
Qed.
End QcN5.
Module QvK.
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
Import QcLc QcLW.
Import Qh8 QbRW Qey Qi8 BBCall Qfr BBCopy QtP Qqm QkF Qee QcLd Qb2 Qdb Qvp QY Qkd QcLx QcMh QcM1 QcMj QcMr QcMo QcMs QcMu QcMw QcMg QcLn QcMe QcLm Qjd Qav Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qaj QaM QcM Qwo QgB QcE3 Q0u QbEM QbEN Qcd Qet Quu QpP Qbx Qch Qa1 QQ QaK Qje Qjv Qab Qai QaE Qjj Qej Qer QdF QJ Qac Qah Qv5 Qia Qct Qaa QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX QlA QCj Qvn Qve QtY Qt7 QcN1 QcN3 QcN4 QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9H(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->Yi9F d e.
Import Qvn.
Theorem Yi9I input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->Yi9H start lower ->Yi6g start lower(fun v=>v=240 \/v=245) (Y5P).
Proof.
intros D start U P AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9E a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Ready:forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->reached QG.entry_call start(Yfj d)e ->Yl e=Yl a ->pair_ready d e ev rec).
{ intros d e Op Handler Root Ea.
assert(ScratchE:Yb5 e Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi8b input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
split;[exact Prefix|].
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(Yfj d)e YbF en ->reached YbF en YgO w ->Yi50 w ev/\Yi53 w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi8Y input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y4H a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(Yfj d)e YbF en ->reached YbF en branch t ->
(branch=gc_col \/branch=YcT) ->Yi8u t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi92 input ctxt s0 k lower a u en t branch D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi93 w s ev(path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
apply(Yi9D input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler).
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(Yn _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi58 w ev Mw Seed)|]].
exact(Yi5g input ctxt s0 k lower a u w ev D U P Site(Yn _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi8o d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h YcT AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4j input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ AtH R))Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
destruct Eop as[E|E].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi98 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>Ready false e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(Yi99 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>Ready true e E Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;apply NLz;rewrite E;exact Bad].
Qed.
Theorem Yi9J input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->Yi9H start lower ->YgC2 start lower ->YgBt start lower.
Proof.
intros D start U P AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 P2 Arena.
destruct(classic(w2n op=240 \/w2n op=245))as[Eop|Nop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun H=>False_ind _(Nop H))P2 Arena). }
destruct(classic(exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41(fun _=>Lz)P2 Arena). }
apply(Yg7L start x y u pc Bx Run Ey P2).
exact(Yi9I input ctxt s0 k lower D U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Eop NLz).
Qed.
End QvK.
Module QR2.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN Qbw QbC Qax QN QT Q1S Qbj.
Import string.
Import QBp Qkd QyZ QjF QfY QRv.
Import ListNotations.
Definition start_mark(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "start_child")|_=>false end.
Definition Yi9K f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";
"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";
"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";
"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Example start_excluded:forallb(YaG start_mark Yi9K)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst evaluate.
Inductive start_spine:prog 64->Prop:=
|start_here:start_spine YU1|start_dec k sh e b:start_spine b ->start_spine(Dec k sh e b)
|start_seq a b:Ysu(Seq a b)=false ->excludes_site start_mark Yi9K a=true ->start_spine b ->start_spine(Seq a b)
|start_bind k sh f args b:Yi9K f=true ->start_spine b ->start_spine(DecCall k sh f args b).
Example start_spine_checked:start_spine YcT.
Proof.
repeat first[apply start_here|apply start_dec|apply start_seq;[reflexivity|vm_compute;reflexivity|]|apply start_bind;[vm_compute;reflexivity|]].
Qed.
Lemma Yi9L {F} s f args b ls rt w:code s=Yh ->QJ.entry_call s f args b ls rt ->Yi9K f=true ->reached b(set_locals ls(dec_clock s))YhV(w:state 64 F) ->False.
Proof.
intros C Ent A R.
pose proof(Yer start_mark Yi9K start_excluded _ _ _ _ _ _ C Ent A)as No.
pose proof(YaU start_mark Yi9K start_excluded b(set_locals ls(dec_clock s))_ _ C No R)as Bad.
change(true=false)in Bad;discriminate Bad.
Qed.
Lemma Yi9M {F} p(s w:state 64 F):start_spine p ->code s=Yh ->reached p s YhV w ->caller_path Ysu YU1 w p s.
Proof.
intros Sp;revert s;induction Sp;intros s C Reach;destruct(Ya2 _ _ _ _ Reach)as[(Bad&_)|(q&u&Edge&Tail)];try discriminate Bad;pose proof(Yfi _ _ _ _ C Edge)as Cu.
- unfold YU1 in Edge;inversion Edge;subst.
+destruct(Ya2 _ _ _ _ Tail)as[(_& ->)|(b&v&Enter&Next)];[apply at_mark;reflexivity|].
unfold YhV in Enter;inversion Enter;subst;exfalso.
eapply Yi9L;[exact C|eassumption|vm_compute;reflexivity|exact Next].
+destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(b&v&Enter&Next)];[discriminate Bad|inversion Enter].
- inversion Edge;subst;eapply after_dec;[reflexivity|eassumption|reflexivity|eapply IHSp;eassumption].
- inversion Edge;subst.
+pose proof(YaU start_mark Yi9K start_excluded _ _ _ _ Cu H0 Tail)as Bad.
change(true=false)in Bad;discriminate Bad.
+eapply after_seq;[exact H|eassumption|eapply IHSp;eassumption].
- inversion Edge;subst.
+exfalso;eapply Yi9L;[exact C|eassumption|exact H|exact Tail].
+eapply after_bind;first[reflexivity|eassumption|eapply IHSp;eassumption].
Qed.
Example begin_excluded:forallb(YaG Ysu Yi9K)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example begin_spine:checked_spine Ysu Yi9K YcT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi9N {F}(s w t:state 64 F):code s=Yh ->reached YcT s YhV w ->reached YcT s YU1 t ->w=t.
Proof.
intros C At Other.
exact(YccK Ysu Yi9K begin_excluded YcT s w t YU1 begin_spine C
eq_refl(cut_path_reaches _ _ _ _ _(Yi9M _ _ _ start_spine_checked C At))Other).
Qed.
Lemma Yi9O {F}(s w last:state 64 F)ex:code s=Yh ->reached YcT s YhV w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->exists t,evaluate(YcT,s)=(Some(Exception(strlit "EvmErr")ex),t).
Proof.
intros C At Run.
assert(B:evaluate(YU1,w)=(Some(Exception(strlit "EvmErr")ex),last)).
{ unfold YU1;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run;reflexivity. }
destruct(YjU _ _ _ _ _(Yi9M _ _ _ start_spine_checked C At)_ _ B)as(t&Done&_).
now exists t.
Qed.
End QR2.
Module QQg.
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
Import QMK Qhe QBp QNP QB9 Qee QU Qkd Qan QZ Qap QaF Qvc QCF QQ QBm QJ QN QdC Qae Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Definition Yi9P(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca sender,YH ev/\YF s ev/\
Ybv s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca.
Lemma Yi9Q(s t:S)ev:Yi9P s ev ->gas_step s t ev ->YZz s t ->Yi9P t ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Y77 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBT s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ylu bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(YR6 s t bs tx msg fence first ca Pass Created))))))))).
- unfold YF;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Yse s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
Lemma Yi9R(s t:S)ev r:mapped s ->YF s ev ->Yqp r ->evaluate(YcT,s)=(r,t) ->exists u last,reached YcT s(YMS false)u/\gas_step s u ev/\YZz s u/\
evaluate(YMS false,u)=(r,last).
Proof.
intros M A F Run.
set(slot:=match YcT with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcT with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YMS false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YMS false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached YcT s(Seq store(YMS false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:Ygaj ev store)by(apply Ygam;vm_compute;reflexivity).
assert(L:YZz s x).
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
End QQg.
Module QQa.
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
Import QbYj Qhe QXT Qbed Qyf Qbf3 QbYX QbeT Qee QCu Qb6 QeH QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qab Qai QJ Qac Qah Qaa QN QdC QG Qaq Qbo Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi9S input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_modify_state_commit)en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->Ybv t bs pl rows n bo arr tx log builder msg fence first/\
Yb8 en t bs tx msg fence first/\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YWs input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:YoB tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgUE en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&Msg).
pose proof(YgUc en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as Step.
exact(conj(conj New(conj Index(conj Floor All)))(conj(fun X H=>proj1(proj2 Step X H))Msg)).
- destruct(Ygi5 en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&Keep&High&Msg).
exact(conj(conj New(conj Index(conj Floor All)))(conj Keep Msg)).
Qed.
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Theorem Yi9T input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall a,YB msg 176 a ->memory t a=memory s a) /\
Tables t/\Yb8 s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Yb8 s z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory s a)).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Yb8 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0x input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- split;[|intros a C;rewrite(Words a C),(f_equal memory E:memory g=memory s);reflexivity].
exact(YeO s g z _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(Yghg s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yxy z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi9S input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final&Keep&Wlast).
split.
{ intros a C;rewrite(f_equal memory End:memory t=memory last),(Wlast a C).
rewrite(table_older_words _ _ _ _ Frame a);[exact(Wz a C)|].
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yo in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
unfold YB in C;lia. }
split;[exact(Yel last t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy End)(f_equal memaddrs End)(f_equal be End)Final)|].
refine(YeO s z t _ _ _ _ _ Rz _).
refine(YeO z u t _ _ _ _ _(fun X H=>proj1(Yxy z u _ _ _ _ _ hp top Frame X H))_).
exact(YeO u last t _ _ _ _ _ Keep(Ya4 last t _ _ _ _ _ End)).
Qed.
Theorem Yi9U input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Yb8 s t bs tx msg fence first.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
exact(proj2(Yi9T input ctxt initial k d s t ca lower bs pl rows n bo arr tx log builder msg fence first ret
D Root Rd U P M I Addr K J Floor Call Time)).
Qed.
End QQa.
Module QcN6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhe QQG QBp QRw QO1 QB9 QY QU Qkd QcLc QR2 QyZ Qb0 Qan Qap Qbg QaF QQ Qab QJ Qaa Qm3 QN QdC Qbf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi9V(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex:mapped s ->reached YcT s YhV w ->reached YcT s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(Some(Exception(strlit "EvmErr")ex),stop) ->YH ev ->Yaz s ev rec ->YZe s a ->Ybv a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Ycb a bs tx msg fence first ca ->Yi4e w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New.
assert(Flow:Yqp(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yghu a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiK x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9N s w site(proj1 M)Sc Site)as ->.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
refine(conj(YgiO a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To _))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(Yca a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yi0 a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End QcN6.
Module QcN7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhe QQG QBp QRw QO1 QB9 QY QU Qkd QcLc QR2 QyZ Qb0 Qan Qap Qbg QaF QQ Qab QJ Qaa Qm3 QN QdC Qbf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qb6 Qee.
Definition Yi9W(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca sender sp fp,Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca/\
Yj s m 16=panSem.Word sender/\Ycv bs tx msg fence first s sender/\
Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\
w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).
Definition Yi9X(s w:S):=Yi9W w/\exists a,reached YcT s(nonce_tail false)a/\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr").
Theorem Yi9Y(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:mapped s ->reached YcT s YhV w ->reached YcT s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(Some(panSem.Return v),stop) ->YH ev ->Yaz s ev rec ->YZe s a ->Ybv a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Ycb a bs tx msg fence first ca ->Ycv bs tx msg fence first a sender ->Yi9X s w.
Proof.
intros M Sc Path Run Fr Stack Keys Tables J Floor Ca Sender New Read.
assert(Flow:Yqp(Some(panSem.Return v)))by(left;now exists v).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yghu a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiK x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9N s w site(proj1 M)Sc Site)as ->.
split.
2:{ exists a;split;[exact Path|rewrite Gl,FLOOKUP_UPDATE;reflexivity]. }
assert(Keep:Yb8 a site bs tx msg fence first).
{ intros owns R.
refine(Yi0 a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
refine(conj(YgiO a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(Yca a site _ _ _ _ _ _ Keep New)_)))))).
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
Import Qhe Qyf QBp QB9 Qee Qb6 QeH QU Qkd QQg QIo QcLc QEJ QQa QcN6 QR2 QyZ Qb0 QaJ Qaj QQ QbS Qab Qai QJ Qaa QN QkC QG.
Import ListNotations.
Theorem Yi9Z input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d YcT s ->evaluate(YA,d)=(None,u) ->lower<=clock u ->Yi9P s ev ->Yaz s ev rec ->reached YcT s YhV w ->evaluate(YcT,s)=(Some(panSem.Return v),last) ->Yi9X s w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
assert(Flow:Yqp(Some(panSem.Return v)))by(left;now exists v).
destruct(Yi9R s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi9Q s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yghd x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YnG x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9U input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YnG fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yca en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(Yi9Y s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(YeX s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(Yi49 en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yca fin after _ _ _ _ _ _(Ya4 fin after _ _ _ _ _ Out)
(Yca en fin _ _ _ _ _ _ Keep R)).
Qed.
End QcN7.
Module QcN8.
Import Base.
Import words.
Import panSem.
Import QaA QY QjS QZ QaH Qb9 Qbh QaI QTW Qaq Qas QaQ Qae QlH QaW QeQ Qcp.
Import Qbc5 Qea Qbs.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yi9a {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop rec:Yao s bs pl rows n bo arr tx log builder msg fence first ->window_output s t hp stop bs rec ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec).
Proof.
intros Tables[Ptr Stop Al(Span&Limit)G Domain Byte Keep High]Floor Rows.
assert(Owned:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&Before&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ apply(YhK s t tx Floor);intros spec Member;exact(RecordCell _(transaction_field_fits spec Member)). }
intros spec Member;destruct(Rows spec Member)as(cap&row&H&Slot&Linked).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
spec(Yx row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Ya8 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(YqF t hp stop row Span).
apply(Yeq s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Low Wide b len Seg)as(Min&Len&Top).
specialize(Apart _ _ b len Owned Seg).
unfold YV in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YB in Cell;apply Keep;lia.
Qed.
End QcN8.
Module QcN9.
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
Import QbH Qbc4 Qbc5 Qcs QT Qa2 Qav QRg Qan Qdk Qaj QdA QfX QQ Qcz Qab Qai Qg2 Qaf Qao QJ Qcn QJe QN QG Qb3P Qae Qad.
Import Qbc6 QcLf QbcA Qbbv Qb9I Qb9N QnQ QaI QbNM QFy QrR QjX QkC Qaa Qac Qap Qsi QU QbS Qgl Qbu QQK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
Import QcMk QgB Qbc1 Qbby Qb6 Qee QaR QaA Quu QnS QaF QkL QBm.
Import Qbee Qbef QdC Qah QcN8.
Theorem Yi9b input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye6 s bs 72 20 key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->Ybv t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Look Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(Yel s t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycm s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf62 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YnK s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yel s x _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Ex)(f_equal memaddrs Ex)(f_equal be Ex)Ix)as Ixx.
destruct(Ygi7 x y bs pl rows n bo arr tx log builder msg fence first key r
Mx Ixx Kx(fun hp row=>Ygi8 x bs 72 20 key hp row Bx)Mark)as(Iy&_).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4m input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yw1 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Yw1;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgbV input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yel y a _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)Iy)as(Layout&Ind&Fields&Links).
pose proof(Yi9a a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Layout Out Fields Links)as(Tf&Tl).
pose proof(YgbE x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfp s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Look))as Ly.
destruct(Yi8p a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out(Yfp y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Ly))as((Rb&_&Ib) &_).
exact(Yel b t bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Et)(f_equal memaddrs Et)(f_equal be Et)(conj Rb(conj Ib(conj Tf Tl)))).
Qed.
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
Import Qjh Qeb QbI QaB QT QU Qnm Qap QS1 QbEa QFy Qbp Qaj QbNM QVD QrR QpP QQ QbS Qbk Qaj8 QML Qc5 Qab Qai Qaf Qao QOQ QJ Qgl Qac Qbm QgG QnS Qaa QaI QN QkC Qqq QnQ QG QaQ Qam Qaid Qaj7.
Import QcLQ QVS Qsi Q9f QjX QaJ SiteTracker QhC QaU Qbu.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLR QcLg QcLh Qbbv Qfb Qfc QbS Qgl Qaa QnS Qan QaI QU QrR QcN9 QXT QdC Qah.
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Import QcMl QcM3 QgB Qhe Qee QbZc QkL Qb6 QS1 QaF Quu Qa6.
Theorem Yi9c input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yak bs tx ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Ybv z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix Tables.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yca en e bs tx msg fence first target(Ya4 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6D input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfp en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfp mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YUH mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(Ys7 e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YKR e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(YZd input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yel en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)eq_refl CeKey Sponge Get ltac:(lia))as(Mid&_).
pose proof(Yi9b input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key(YnK mid x _ _ _ _ eq_refl Bk)Ixx(Yel mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Mid))as Final.
exact(Yel last z _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)Final).
Qed.
End QcNA.
Module QcNB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbI QZc Qbfb Qee Qb6 Qkg QY QT Qkd QcM3 QcMc QcMd QcLm Qan QaJ QZ QbD Qap QaF QgB Quu QQ QbS Qa6 Qab QBm QZd QVS Q6i Qai QJ Qac Qaa QN QG Qa5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QS1 Qjn QbdW QcM1 Qhe QcLn Qlx.
Import QcMn SiteTracker Qsi QMK QNP QcLS QcLR Qao QhC QaI QbM3 QaD Qaz.
Import Qvc Qbo QdC QCu Qad Qah Qae.
Definition Yi9d(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr ev,YH ev/\YF s ev/\
Ybv s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "sender_address")addr/\Ycv bs tx msg fence first s addr/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.
Lemma Yi9e(s:S)hit:mapped s ->Yi9d s ->YTy(nonce_part hit)s(strlit "increment_nonce")Yi4C.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&ev&Fr&Act&Ix&Sender&Key0&J&Floor)site args x p ls rt Here Route Enter.
destruct(Yi8t s x ev hit site args M Act Route Here)as((G&D&B&W) &Names& ->).
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
assert(KeyAt:Ya x(strlit "sender_address")addr)by(unfold Ya;rewrite Names by(right;reflexivity);exact Sender).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
set(c:=set_locals ls(dec_clock x)).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
assert(F:table_heap_frame s c hp hp).
{ constructor.
- exact Ptr.
- change(Yo x hp);unfold Yo;rewrite G;exact Ptr.
- exact Align.
- split;[apply N.le_refl|exact Lim].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))G).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))G).
- exact D.
- exact B.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia).
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia. }
destruct Ix as(R&Reads&Fields&Links).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
refine(conj(Yse s c bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links F)
(conj Addr(conj _(conj _ Floor)))).
- destruct Key0 as[Sep|Created];[now left|right].
exact(Yca s c _ _ _ _ _ _(fun X H=>proj1(Yxy s c _ _ _ _ _ hp hp F X H))Created).
- change(FLOOKUP(globals x)(strlit "journal")=Some(ValWord log));rewrite G;exact J.
Qed.
End QcNB.
Module QcNC.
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
Import QcLP QbI QMK QU7 Qhe QNP Qb6 QT QU QcLe QcLn QZ QaF Quu QQ QBm Q6i Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QcMm QcMo Qee Qa6 Qan QgB Qap.
Import QcNA QcNB QdC Qvc Qbo Qae Qad.
Definition Yi9f(d s:S):=exists bs pl rows n bo arr tx log builder msg fence first ca sender ev sp,w2n YG<=w2n bs/\YdR s bs pl rows n bo arr tx log builder msg fence first/\
Ycb s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\
Yak bs tx/\YH ev/\YF s ev/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).
Lemma Yi9g input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9f d s ->QJ.entry_call s(strlit "account_deployable")QU7.YnY b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->Yi9d(set_var(strlit "deployable")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8s input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created)
(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9c input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created)
(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ev.
refine(conj Fr(conj Az(conj(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)Floor)))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylu bs tx msg fence first s q sender _ Key).
intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 z q _ _ _ _ _ eq_refl Y Ry)Keep).
Qed.
Lemma Yi9h(d s t:S)ev:Yi9f d s ->YF s ev ->gas_step s t ev ->YZz s t ->Yi9f d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Y77 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBT s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YR6 s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ylu bs tx msg fence first s t sender Pass Key).
+pose proof(proj1 I)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct I as(R&Reads&Fields&Links).
refine(Yse s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
End QcNC.
Module QcND.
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
Import Qbe QEG Qhe Qb6 QbhJ QZl QT QU Qan Qaj QgB Quu QQ QbS Qbk Qab Qai QJ Qac Qaa QN QG Qaz QcLP.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import alignment.
Import Qbef QdC QcNC Qah QU7 QcLe QcLP SiteTracker QbI Qee QaF Quu Qap Qa6.
Theorem Yi9i input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ycb en bs tx msg fence first key ->Ya en(strlit "addr")key ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Ybv z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka Tables.
assert(C0:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yl z=Yl last)by(rewrite<-Out;reflexivity).
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
pose proof(Yn _ _ _ _ _ _ At0 At)as Site.
pose proof(Yfp en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca en x bs tx msg fence first key(Ya4 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(Ylf x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
destruct(Ygi9 input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first key
D Site U P ltac:(lia) (Yel en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)Floor Arg Tx Bl B)as(Post&_).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
exact(Yel last z _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Ez)(f_equal memaddrs Ez)(f_equal be Ez)
(Yel y last _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte Post)).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi9j input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9f d s ->QJ.entry_call s(strlit "is_account_alive")QU7.YnY b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi9f d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4l input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Yca en z bs tx msg fence first ca Pass(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfp z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yca z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y5M en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylu bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya4 z q _ _ _ _ _ eq_refl X(Pass X(Ya4 s en _ _ _ _ _ eq_refl X R))).
- refine(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yi9i input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
End QcND.
Module QcNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QMK QU7 QNP QcLn QaF QQ Qbk Qj0 Qao Qjq QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Import QbbZ QcMi Qkd QJ Qaa Qbp Q6h Qb3D Qkg QaN QcMq QcMo QcMp QaJ QG QbS Qai Qab QcMr QcND QcNC QcNB Qyf QeH.
Theorem Yi9k input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbF en branch t ->(branch=gc_col \/branch=YcT) ->
(forall w s,reached YbF en YgO w ->evaluate(YtS,w)=(None,s) ->Yi9f a s) ->Yi9d t.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8n en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgaC,YgaG in E,Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye62 _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi9j input ctxt s0 k lower a s z b ls rt v D U P(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi91 ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9h a q x ev Post Active Gas Names)as X.
unfold YGc in PathX,Reach.
destruct(Ye62 _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3D.YSE _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(Yi9g input ctxt s0 k lower a x last p l ty val D U P(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcNE.
Module QvM.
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
Import QcLc QcLW.
Import Qey Qfr BBCopy QtP QkF Qee Qb2 Qdb Qvp QkY QY Qkd QcNB QcMw QyZ Qjd Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qaj QgB Qet Qbx Qch Qa1 QQ QaK Qje Qjv Qab Qai QaE Qjj Qej Qer QdF QJ Qac Qv5 Qia Qct Qaa QN Qwm QwX QAa QG Qat QvN QmX QlA QCj QtY Qt7 QvK.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9l(d:bool)(e:RunState):=
(forall en,reached(Yfj d)e YbF en ->forall s,reached YbF en gc_col s ->Yi9d s) /\
(forall u2,reached(Yfj d)e YcT u2 ->Yi9d u2/\
forall w last ex,tail_active u2 ->reached YcT u2 YhV w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4e w).
Definition Yi9m(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->Yi9l d e.
Lemma Yi9n start lower:mapped start ->Yi9m start lower ->Yi9H start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(Yi9e s true(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(Yi9e h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
End QvM.
Module QvO.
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
Import QcLc QcLW.
Import Qey Qfr BBCopy QtP QkF QU7 Qee Qb2 Qdb Qvp QkY QY Qkd QcNC QcNE QcNB QcMj QcMw QyZ Qjd Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qaj QgB Qet Qbx Qch Qa1 QQ QaK Qje Qjv Qab Qai QaE Qjj Qej Qer QdF QJ Qac Qv5 Qia Qct Qaa QN Qwm QwX QAa QG Qat QvN QmX QlA QCj QtY Qt7 QvM.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition Yi9o(a:RunState)(d:bool)(e:RunState):=
(forall en,reached(Yfj d)e YbF en ->forall w s,reached YbF en YgO w ->evaluate(YtS,w)=(None,s) ->Yi9f a s) /\
(forall u2,reached(Yfj d)e YcT u2 ->forall w last ex,tail_active u2 ->reached YcT u2 YhV w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4e w).
Definition Yi9p(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->Yi9o a d e.
Lemma Yi9q input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yi9p start lower ->Yi9m start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(Yfj d)e YbF en ->reached YbF en branch t ->(branch=gc_col \/branch=YcT) ->Yi9d t).
{ intros en branch t V R Arms.
exact(Yi9k input ctxt s0 k lower a u en t branch D U P Site(Yn _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi8o d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
End QvO.
Module QcNF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QU7 Qhe QY QjS QT QU QcLl Qlx QZ Qap QgB Quu QQ Qbl Qac Qah Qb9 QzI Qoy Qbh QaI QN Qaq QdC Qas QnQ QaQ Qae Qea Qbq QlH QaW QeQ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma Yi9r {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s tx ->(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->Yj s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj s msg 32/\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
Yb1 t tx/\(forall spec,List.In spec tx_rows ->Yf1 t tx spec).
Proof.
intros Tables Order Links Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yj s msg 152=Word(Yx r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoX s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykr s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(Yfk _ _)Away base len Own));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yj;apply(W _ _ _ L Le End(proj1(Yfk _ _)Away _ _ Own)).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YLl s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(YhK s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->Yf1 s tx spec ->Yf1 t tx spec).
{ intros spec Member(cap&q&P&Slot&Row).
unfold Yo in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(YqF t hp stop q(proj1 Span)).
apply(Yeq s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybn s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yx r<>Yx q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yx(old++fresh))(map Yx siblings)(Yx r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfk _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
intros spec I;exact(Keep spec I(Links spec I)).
Qed.
Theorem Yi9s {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Yj s msg 152 ->YjQ s msg 152 ->Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YtS,s)=(None,t) ->Ybv t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Tables Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4y s t ev(Yx r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yx r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YhF s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
destruct(Yel s en _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Entry)(f_equal memaddrs Entry)(f_equal be Entry)Tables)as(_&_&TF&Links).
destruct(Yi9r en fin bs pl rows n bo arr tx log builder msg fence first(Yx r)ca(n2w 1)rv
Rm TF Links SlotE Me Tab Key V SetCall)as(_&_&Tfin&Lfin).
destruct(Y7b s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run)as(_&_&It&_).
destruct(Yfp t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)as(Rf&_&Read).
exact(Yel fin t bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Exit)(f_equal memaddrs Exit)(f_equal be Exit)(conj Rf(conj Read(conj Tfin Lfin)))).
Qed.
End QcNF.
Module QcNG.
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
Import QbI QU7 Qhe Qb6 QY QT QU Qkd QcLj QcLR QcLl QcLm Qlx Qan Qcx Qap Qbp QaF QgB Quu Qsi QQ Qab QVS Qbl Qj0 QJ Qac Qby Qjq QN SiteTracker Qaz.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qa6 Qee QcLn QcMp QFy QcNF QcNC QdC.
Definition Yi9t(a s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152/\YjQ s msg 152/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yak bs tx/\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Lemma Yi9u(a s t:S)ev:mapped s ->Yi9t a s ev ->evaluate(YtS,s)=(None,t) ->Yi9f a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y7b s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi4y s t ev(Yaa(memory s)ev 168)ca M K Ev(conj(Ycg s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender,ev,sp.
pose proof(Yi9s s t ev bs pl rows n bo arr tx log builder msg fence first ca
M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(conj(Ylu bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin),
(YWB en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YWB en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
End QcNG.
Module QvH.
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
Import QcLc QcLW.
Import Qey Qfr BBCopy QtP QkF QU7 Qee Qb2 Qdb Qvp QkY QY Qkd QcNC QcNE QcNB QcMj QcMw QyZ Qjd Qb0 QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qaj QgB Qet Qbx Qch Qa1 QQ QaK Qje Qjv Qab Qai QaE Qjj Qej Qer QdF QJ Qac Qv5 Qia Qct Qaa QN Qwm QwX QAa QG Qat QvN QmX QlA QCj QtY Qt7 QvM.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QvO QcNG.
Definition Yi9v(a:RunState)(d:bool)(e:RunState):=
(forall en,reached(Yfj d)e YbF en ->forall w,reached YbF en YgO w ->exists child,Yi9t a w child) /\
(forall u2,reached(Yfj d)e YcT u2 ->forall w last ex,tail_active u2 ->reached YcT u2 YhV w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4e w).
Definition Yi9w(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->Yi9v a d e.
Lemma Yi9x start lower:mapped start ->Yi9w start lower ->Yi9p start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child&Ready).
exact(Yi9u a w s child(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V R))Ready Warm).
Qed.
End QvH.
Module Q6I.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbI QZc Qbfb Qee Qb6 Qkg QY QT Qkd QcM3 QcMc QcMd QcLm Qan QaJ QZ QbD Qap QaF QgB Quu QQ QbS Qa6 Qab QBm QZd QVS Q6i Qai QJ Qac Qaa QN QG Qa5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QU QS1 Qjn QbdW QcM1 Qhe QcLn Qlx QcNG QL9 QXT QdC Qvc Qbo Qae Qah.
Definition YJF(a h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,YH ev/\YF h ev/\Ybh h/\
YdR h bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first h ev/\
w2n YG<=w2n bs/\Yak bs tx/\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n ev/\
Yj h ev 168=Yj h msg 152/\
Ybv h bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Theorem Yi9y input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YJF a h ev bs tx msg fence first ->reached YbF h YgO w ->Yi50 w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjQ h msg 152 ->Yi9t a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkQ h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8S h x ev Fr Clear)as Outer.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylu bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGz true x tx addr).
{ destruct(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Yf5 x bs tx addr(proj2(proj2 Ix))(Yi5h x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfp x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ylu bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya4 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi6D input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfp z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi51 w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjQ w msg 152).
{ apply(Y4H z w msg Frame);apply Linked;apply(Y4H x c msg eq_refl).
refine(Yi5v h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Ys7 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8T Yi8V warming_closed YbF warming_spine h w YgO(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YelY(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yca z w bs tx msg fence first ca(Ya4 z w _ _ _ _ _ Frame)
(Yca c z bs tx msg fence first ca Move(Yca x c bs tx msg fence first ca(Ya4 x c _ _ _ _ _ eq_refl)
(YR6 h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YKR c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ylu bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya4 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yo x hp);unfold Yo;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Yse h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yel z w _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi3t input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YZd input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIW input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
End Q6I.
Module QcNH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHs QT QcM0 Qkd QcMA QU Qhe QbcD QcMb QkC QcMe QY Qac QcMZ QcMf QcM4 QcMg QcM9 Qan QaJ Qap Qcd QYH QpP QQ Qa6 QVS Qai QJ Qbu Qah Qaa QN QG Qt7 QcM1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Q6I Qea QlH QaW QgB.
Lemma Yi9z input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(Yfj d)e YbF en ->Yb1 en tx/\
forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yd0(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(Yfj d)e YbF en ->Yi8a en/\
(Yj e ev 168=Yj e msg 152 ->YJF a en ev bs tx msg fence first) /\
Yi5t e en msg/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(Yi8Z start e ev rec d C Root M Fr Gap Scratch _).
intros ->site args Here.
refine(Yi3s input ctxt s0 k lower a u e e ev rec Yjk(Yi guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5s start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(YXS d e en(proj1 M)At)as(pre&Run&Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(Yi6Y e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior(reached_root _ _)Seed RunCut Logic.I).
intros ->site args Here.
exact(Yi6Z input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
pose proof(Scan false pre Run)as Post.
destruct Post as(I&Live&Slot&Msg&Links).
pose proof(rjbL_data e pre en ev rec(f_equal(@Yy HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev&_&Emp&_).
pose proof(Yi6F ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+split.
2:{ split;[exact(fun H=>Y4H pre en msg Frame(Links H))|]. refine(Yi8P e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))). }
intros Link.
destruct(YeX en ev rec(proj1(proj1 J)))as(sp&Sp&LoSp&Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F&L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal). }
change(Yj(Yl en)ev 168=Yj(Yl en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End QcNH.
Module QcNI.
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
Import Qbcb QHs Qbu3 QSa QbcI QbcH QbcD QJb QyR QY QT QcLy QcLz QcM6 QcM4 QcM7 Qkh Qan Qap Qcd QYH QpP Qyw QQ QeF Qab QBm Qao QJ Qbu Qah QN QZ Qsq QcM8 QG Qae Qad QcM1.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcM9 QcN8 Qbc5 QdC Qdv Qvc Qbo Q6i.
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Definition YiA0 builder(x:S):=rjbL e ev rec x/\(Yi6E ev bs pl rows n bo arr tx log msg fence first builder x/\
Yj x ev 168=Yj e ev 168/\Yj x msg 152=Yj e msg 152/\Yi5t e x msg) /\
Ybv x bs pl rows n bo arr tx log builder msg fence first.
Lemma YiA1 builder(x z:S):YiA0 builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yj z ev 168=Yj x ev 168 ->YiA0 builder z.
Proof.
intros(Ix&L&R&Reads&Fields&Links)Iz C W.
pose proof(Yi6V e ev rec bs pl rows n bo arr tx log msg fence first builder x z(conj Ix L)Iz C W)as Post.
refine(conj Iz(conj(proj2 Post)_)).
pose proof R as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct C as((D&B&G&Keep) &_).
refine(Yse x z bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr| |exact Align|lia| | |exact D|exact B|].
- unfold Yo;rewrite G by(unfold Yl2;cbn[List.map List.In];tauto);exact Ptr.
- apply G;unfold Yl2;cbn[List.map List.In];tauto.
- apply G;unfold Yl2;cbn[List.map List.In];tauto.
- intros a Lo;apply Keep;left;change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Lemma YiA2 builder second early:mapped e ->Yb5 e Yc9 Yc8 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y3Q(creation_cut early second)e(YiA0 builder).
Proof.
intros M Layout Floor Fe Gap.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as(Ix& (Live&A&B0&Link) &R&Reads&Fields&Links).
assert(Window:window_output x z hp(Yab hp size)bs(n2w scratchStart)).
{ destruct Out as[Old New Al Span Glob Dom Byte Keep High].
constructor;try assumption.
- intros name In;apply Glob;unfold YgbM in In;cbn[List.map List.In]in In.
repeat destruct In as[<-|In];try discriminate;contradiction.
- intros q Lo End;apply Keep;lia.
}
destruct(Yi9a x z bs pl rows n bo arr tx log builder msg fence first hp _ _ R Window Fields Links)as(Tf&Tl).
pose proof(Yi6H ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Final.
refine(conj(Yi6M x z e ev rec hp _ Fe Gap Out Ix)
(conj(conj Final _) (conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj Tf Tl))))).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Yc3 x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi6H ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi5v x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yj.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&Roof&_).
change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck e en second _ M Layout(Ygbl early second e en f args Visit))as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbx x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem YiA3 builder(start:S) (second early:bool):panSem.code start=Yh ->reached QG.entry_call start(Yi(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yb5 e Yc9 Yc8 YG ->
(second=false ->forall site args,YN site(strlit "get_account")args ->YcF(creation_prefix second)e(YiA0 builder)site(strlit "get_account")args) ->Yd0(creation_cut early second)e(YiA0 builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(YiA2 builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=YiA0 builder).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B I;apply(YiA1 builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YRf x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]).
assert(CheckCut:Yj9(sender_pair second 2)(effect_function(Yi6O second)5)(creation_cut early second)=true)by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yj9(sender_pair second depth)(effect_function(Yi6O second)5)q=true ->Yd0(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YAp(creation_cut early second)e Q T _(Yo1 _ _ Q T(Yi6O second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi6W e early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi6W e early second site x _ _ At Here)as(orig&Ro&Co).
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(YiA1 builder x z(conj Ix Len) (YFA start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi6U start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi5m start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhDg in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(YiA1 builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6T ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(YiA1 builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6S ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi6P _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcNI.
Module QcNJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHs Qee QY QT QcM0 QcM3 QcM4 QcM5 QcM9 Qnm Qan QaJ QZ Qap QYH QpP Qsi QQ Qa6 Qab QVS Qai Qao QJ Qbu Qaa QN QkC QG Qam QcM1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcMA QcNI QdC QXT QL9.
Lemma YiA4 input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi guestFn_op_create)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcF(creation_prefix false)e(YiA0 e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(Ix&Live&Tables)Enter Body Fl.
pose proof(Yi6Z input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args
D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At(conj Ix Live)Enter Body Fl)as(Iz&Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ysb a u e x z Yjk(Yi guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6I start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yel x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(Yi3t input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(YZd input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Created Floor Body Time)).
Qed.
End QcNJ.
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
Import QHs QT QcM0 Qkd QcMA QU Qhe QbcD QcMb QkC QcMe QY Qac QcMZ QcMf QcM4 QcMg QcM9 Qan QaJ Qap Qcd QYH QpP QQ Qa6 QVS Qai QJ Qbu Qah Qaa QN QG Qt7 QcM1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Q6I Qea QlH QaW QgB QcNI QcNJ QdC.
Lemma YiA5 input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yb1 e tx ->
(forall spec,List.In spec tx_rows ->Yf1 e tx spec) ->forall en,reached(Yfj d)e YbF en ->Yb1 en tx/\
forall spec,List.In spec tx_rows ->Yf1 en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
destruct(YXS d e en(proj1 M)At)as(pre&Run&Frame).
pose proof(proj1(proj2 Seed))as(Ix&_).
assert(Initial:YiA0 e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))). }
assert(Post:YiA0 e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(YiA3 e ev rec bs pl rows n bo arr tx log msg fence first builder start d false
C Root M Floor Fr Gap Scratch _ e None pre(reached_root _ _)Initial Run Logic.I).
intros ->site args Here.
exact(YiA4 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here). }
exact(proj2(proj2(Yel pre en bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End QcNK.
Module QcNL.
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
Import QbI QkL QbbZ QU7 Qhe Qyf QNP Qee Qb6 QeH QT QU Qkd QQg QcMm QcND QcNA QcNC QcMi QcMr Qb3D QaJ Quu QQ QbS Qbk Qab Qai QJ Qaa QN QdC QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Opaque evaluate Yh dispatcher guestAst.
Import extra.
Import ListNotations.
Lemma YiA6 input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi9f d s ->QJ.entry_call s(strlit "account_deployable")QU7.YnY b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->exists child,Yi9P(set_var(strlit "deployable")val(set_locals(locals s)z))child.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8s input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created)
(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9c input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yca s en bs tx msg fence first ca Enter Created)
(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:QkL.YeT s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya4 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YR6 s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ylu bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Theorem YiA7 input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbF en branch t ->(branch=gc_col \/branch=YcT) ->
(forall w s,reached YbF en YgO w ->evaluate(YtS,w)=(None,s) ->Yi9f a s) ->exists child,Yi9P t child.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8n en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgaC,YgaG in E,Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye62 _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(Yi9j input ctxt s0 k lower a s z b ls rt v D U P(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi91 ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(Yi9h a q x ev Post Active Gas Names)as X.
unfold YGc in PathX,Reach.
destruct(Ye62 _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3D.YSE _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiA6 input ctxt s0 k lower a x last p l ty val D U P(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcNL.
Module QcNM.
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
Import Qhe Qyf QBp QB9 Qee Qb6 QeH QU Qkd QQg QIo QcLc QEJ QQa QcN6 QR2 QyZ Qb0 QaJ Qaj QQ QbS Qab Qai QJ Qaa QN QkC QG.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem YiA8 input ctxt s0 k lower(d u s w last:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d YcT s ->evaluate(YA,d)=(None,u) ->lower<=clock u ->Yi9P s ev ->Yaz s ev rec ->reached YcT s YhV w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4e w.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Fault.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
destruct(Yi9O s w last ex(proj1 M)Sc Fault)as(t&Run).
assert(Flow:Yqp(Some(Exception(strlit "EvmErr")ex)))by(right;now exists ex).
destruct(Yi9R s t ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(Yi9Q s x ev I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yghd x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YnG x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9U input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YnG fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yca en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(Yi9V s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender ex
M Sc Pa Tail Fr Stack _ Ta _ Floor _ _ Ka).
- destruct(YeX s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(Yi49 en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
Qed.
End QcNM.
Module Qu9.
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
Import QcLc QcLW.
Import Qh8 QbRW Qey Qi8 BBCall Qfr BBCopy QtP Qqm QkF Qee QcLd Qb2 Qdb Qvp QY Qkd QcLx QcMh QcM1 QcMj QcMr QcMo QcMs QcMu QcMw QcMg QcLn QcMe QcLm Qjd Qav Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qaj QaM QcM Qwo QgB QcE3 Q0u QbEM QbEN Qcd Qet Quu QpP Qbx Qch Qa1 QQ QaK Qje Qjv Qab Qai QaE Qjj Qej Qer QdF QJ Qac Qah Qv5 Qia Qct Qaa QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX QlA QCj Qvn Qve QtY Qt7 QcN1 QcN3 QcN4 QbRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QvH QcNH Q6I QcNG Qea QlH QaW QkY QyZ Qcw QbK QaF QcNK QdC QcNC QU7 QcNL QcNM QcMj Qkd.
Definition YiA9(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
~(exists z,Y5P a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
Yb1 a tx/\
(forall spec,List.In spec tx_rows ->Yf1 a tx spec).
Lemma YiAA input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YiA9 start lower ->Yi9w start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop NLz ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9E a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
pose proof(Ymp start x Yb7 lower M Base U P eq_refl(Yn _ _ _ _ _ _ At(Yck head x Past))Tx)as Arena.
assert(Pb:Yad a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YF x ev)in Act;unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb5 e Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yel a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YiA5 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9z input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(Yfj d)e YbF en ->forall w,reached YbF en YgO w ->Yi9t a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi9y input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y4H a e msg Ea Init))). }
split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex(child&r&Stack)Sc Fault.
destruct(Yi8o d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbF en YgO b ->evaluate(YtS,b)=(None,s) ->Yi9f a s).
{ intros b s R RunW;exact(Yi9u a b s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ AtG R))
(Ready en AtG b R)RunW). }
destruct(YiA7 input ctxt s0 k lower a u en h YcT D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact(YiA8 input ctxt s0 k lower a u h w last actual r ex D U P Site(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
Qed.
End Qu9.
Module QkQ.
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
Import QcLc QcLW.
Import Qh8 QbRW Qey Qi8 BBCall Qfr BBCopy QtP Qqm QkF Qee QcLd Qb2 Qdb Qvp QY Qkd QcLx QcMh QcM1 QcMj QcMr QcMo QcMs QcMu QcMw QcMg QcLn QcMe QcLm Qjd Qav Qb0 Qan QaJ QcW FrameIterationWork Qba Qap QbZ Qak Qaj QaM QcM Qwo QgB QcE3 Q0u QbEM QbEN Qcd Qet Quu QpP Qbx Qch Qa1 QQ QaK Qje Qjv Qab Qai QaE Qjj Qej Qer QdF QJ Qac Qah Qv5 Qia Qct Qaa QN QZK Qwm QcG3 QwX QAa QG Qat QvN QmX QlA QCj Qvn Qve QtY Qt7 QcN1 QcN3 QcN4 QbRX.
Import QcN7 QcNE QcNB Qu9 QvK QvM QvO QvH.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QvH QcNH Q6I QcNG Qea QlH QaW QkY QyZ Qcw QbK QaF QcNK QdC QcNC QU7 QcNL QcNM QcMj Qkd.
Definition YiAB(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->Yi9F d e.
Definition YiAC(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->Yi9l d e.
Lemma YiAD start lower:mapped start ->YiAC start lower ->YiAB start lower.
Proof.
intros M S98 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S98 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T);split.
- intros en V s Hit.
exact(Yi9e s true(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V Hit))(G en V s Hit)).
- intros h V;destruct(T h V)as(I&Rest).
exact(conj(Yi9e h false(path_mapped _ _ _ _ Me V)I)Rest).
Qed.
Definition YiAE(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->Yi9o a d e.
Lemma YiAF input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YiAE start lower ->YiAC start lower.
Proof.
intros D start M U P S99 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S99 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Get:forall en branch t,reached(Yfj d)e YbF en ->reached YbF en branch t ->(branch=gc_col \/branch=YcT) ->Yi9d t).
{ intros en branch t V R Arms.
exact(Yi9k input ctxt s0 k lower a u en t branch D U P Site(Yn _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms(G en V)). }
split.
- intros en V s Hit;exact(Get en _ _ V Hit(or_introl eq_refl)).
- intros h V;split;[|exact(T h V)].
destruct(Yi8o d e h(proj1 Me)V)as(en&AtG&Hit).
exact(Get en _ _ AtG Hit(or_intror eq_refl)).
Qed.
Definition YiAG(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
forall d e,w2n op=(if d:bool then 245 else 240) ->reached YA a(Yfj d)e ->Yl e=Yl a ->Yi9v a d e/\
forall h,reached(Yfj d)e YcT h ->tail_active h ->forall w last v,reached YcT h YhV w ->evaluate(YcT,h)=(Some(panSem.Return v),last) ->Yi9X h w.
Lemma YiAH start lower:mapped start ->YiAG start lower ->YiAE start lower.
Proof.
intros M S100 head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
destruct(S100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(Sites d e Op Handler Ea)as((G&T) &_).
split;[|exact T].
intros en V w s R Warm.
destruct(G en V w R)as(child&Ready).
exact(Yi9u a w s child(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V R))Ready Warm).
Qed.
Definition YzY(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,YdR a bs pl rows n bo arr tx log builder msg fence first/\
YcB bs tx msg fence first x ev/\
Yj a ev 168=Yj a msg 152/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) /\
Yb1 a tx/\
(forall spec,List.In spec tx_rows ->Yf1 a tx spec).
Lemma YiAI input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YzY start lower ->YiAG start lower.
Proof.
intros D start M U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YHY bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9E a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(YpC bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
refine(conj Ix(conj Target(conj Link _))).
intros d e Op Handler Ea.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
pose proof(Ymp start x Yb7 lower M Base U P eq_refl(Yn _ _ _ _ _ _ At(Yck head x Past))Tx)as Arena.
assert(Pb:Yad a ev).
{ destruct Bx as(child&r&tail&root&stack&Stack&_&_&_&_&Placed&_).
pose proof(proj1(proj1 Stack))as Ev;pose proof(proj1(proj1 Ex))as Act.
change(YF x ev)in Act;unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;exact Placed. }
assert(ScratchE:Yb5 e Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yel a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YiA5 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9z input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(Yfj d)e YbF en ->forall w,reached YbF en YgO w ->Yi9t a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi9y input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y4H a e msg Ea Init))). }
assert(Both:forall h,reached(Yfj d)e YcT h ->tail_active h ->forall w last v(failed:bool),reached YcT h YhV w ->
(if failed then evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")v),last)else
evaluate(YcT,h)=(Some(panSem.Return v),last)) ->if failed then Yi4e w else Yi9X h w).
{ intros h V(child&r&Stack)w last ex failed Sc Fault.
destruct(Yi8o d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbF en YgO b ->evaluate(YtS,b)=(None,s) ->Yi9f a s).
{ intros b s R RunW;exact(Yi9u a b s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ AtG R))
(Ready en AtG b R)RunW). }
destruct(YiA7 input ctxt s0 k lower a u en h YcT D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
destruct failed.
- exact(YiA8 input ctxt s0 k lower a u h w last actual r ex D U P Site(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
- exact(Yi9Z input ctxt s0 k lower a u h w last actual r ex D U P Site(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault). }
split.
- split;[intros en V w R;exists ev;exact(Ready en V w R)|].
intros h V w last ex Act Sc Fault;exact(Both h V Act w last ex true Sc Fault).
- intros h V Act w last v Sc Done;exact(Both h V Act w last v false Sc Done).
Qed.
Lemma YiAJ start lower:YzY start lower ->YiA9 start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop _.
exact(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop).
Qed.
End QkQ.
Module QcNN.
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
Import BBCall QtP Qqm QHs Qpi QT QU QbEY QcMt QbRL Qj2 Qb0 QaJ Qap Qf1 QbK Qaj QjX QrR QpP QQ Qbk Qab QJ Qbu Qac Qah Qil Qaa QN QG Qd3 Qt7 Qau.
Import Q9f QcMu Qkd.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Definition YiAK {F}(s z:state 64 F)ev rec op:=exists h value t u last,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\
evaluate(Yi(YaA op),h)=(Some(panSem.Return value),t) /\
Yl z=Yl t/\reached(Yi(YaA op))h YcT u/\
qbb s ev rec u/\
evaluate(YcT,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\Yl t=Yl last.
Theorem YiAL {F}(start s t:state 64 F)ev rec:panSem.code start=Yh ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 240)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yi guestFn_op_create)e ->reached QG.entry_call start(Yi guestFn_op_create)e ->Yl e=Yl(YaZ s(n2w 240)) ->pair_ready false e ev rec) ->evaluate(YA,s)=(None,t) ->
(YdA s t ev rec/\Yad t ev) \/(exists z,YiAK s z ev rec 240/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiN YA s s t(n2w 240)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w 240))(strlit "op")(n2w 240)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ s(n2w 240))=Yh)by exact(proj1 M).
assert(Op:240=240 \/240=245)by(left;reflexivity).
apply(YgBT s t ev rec(n2w 240)(fun z=>YiAK s z ev rec 240)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaZ s(n2w 240)) ->Yy h=Yy s/\mapped h/\Yaz h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yep s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold Y8,YaK in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yy h=Yy s ->Yl z=Yl t' ->qbb h ev rec t' ->YdA s z ev rec/\YiQ z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy F)HEnd).
pose proof(Yep t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yfa1 _ s _ z 240 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(YaA 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi94 start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yfa2 _ s _ z 240 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(YaA 240)with guestFn_op_create in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi95 start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
Theorem YiAM {F}(start s t:state 64 F)ev rec:panSem.code start=Yh ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 245)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yi guestFn_op_create2)e ->reached QG.entry_call start(Yi guestFn_op_create2)e ->Yl e=Yl(YaZ s(n2w 245)) ->pair_ready true e ev rec) ->evaluate(YA,s)=(None,t) ->
(YdA s t ev rec/\Yad t ev) \/(exists z,YiAK s z ev rec 245/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW Call.
pose proof(YiN YA s s t(n2w 245)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w 245))(strlit "op")(n2w 245)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaZ s(n2w 245))=Yh)by exact(proj1 M).
assert(Op:245=240 \/245=245)by(right;reflexivity).
apply(YgBT s t ev rec(n2w 245)(fun z=>YiAK s z ev rec 245)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaZ s(n2w 245)) ->Yy h=Yy s/\mapped h/\Yaz h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy F)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yep s h ev rec MGh Sx)|split;[exact(Yem s h ev MGh Bf)|]]]].
unfold Y8,YaK in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
assert(Done:forall h t',Yy h=Yy s ->Yl z=Yl t' ->qbb h ev rec t' ->YdA s z ev rec/\YiQ z ev rec).
{ intros h t' MGh HEnd(Bw&Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy F)HEnd).
pose proof(Yep t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yem t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yfa1 _ s _ z 245 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(YaA 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
destruct(Yi96 start h t' ev rec value Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah HRun)as[Q|(u2&last2&At2&Q2&Rest&SF2)].
+left;exact(Done h t' MGh HEnd Q).
+right;exists rv;split;[reflexivity|].
exists h,value,t',u2,last2;split;[exact AtH|split;[exact En|split;[exact HRun|split;[exact HEnd|split;[exact At2|split;[|exact(conj Rest SF2)]]]]]].
destruct Q2 as((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros a A;rewrite(Obs a A),(f_equal fst MGh:memory h=memory s);reflexivity.
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yfa2 _ s _ z 245 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(YaA 245)with guestFn_op_create2 in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(WW h AtH AtG En)as(Prefix&WG&CX).
left;exact(Done h t' MGh HEnd(Yi97 start h t' ev rec exn Cs AtG Mh Fe Gap Prefix WG Sh Bh Ah CX HRun)).
Qed.
 
End QcNN.
Module Qta.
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
Import QkF Qc0R Qc0Q QbrE QbrD Qdb QT QU Qe5 QaJ Q4N Qap QbV QaF Qf1 QbK QQ Qbk QaE Qao QJ Qac Qa9Q Qil QN QGf Qat Qgx Qau QDm QaV QY QbS Qc0M.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QSf QkF QbrD QbVu QbvB Qbvd QY Qh5 QfQ QbV QaF QbEP QbO QwS QbDP QXS QeN Qa8 Qi1 Qc0M Qc17 QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Import QDm Qkf Qb0 QAw QZ Qgq.
Import Qaa Qab Qc0B Qc0S QcZ.
Local Opaque Yh guestAst.
 
Definition YUX(start d s t:S)ev rec tail lower:=Yd1 s t ev rec/\YfFv(memory t)ev rec tail=true/\
YhOp start d t ev lower/\
exists child fresh kind m,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\
kind<>n2w 0/\YiM t fresh ev rec kind m/\Yad t child.
Theorem YiAN(start s d t:S)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start YA d ->Yl d=Yl s ->clock t<=clock(snd(evaluate(YA,d))) ->clock t<=clock s ->YbS start s ->
(forall ev rec tail root stack,YaM s ev rec tail ->Yaz s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->YUX start d s t ev rec tail lower) ->YbS start t.
Proof.
intros M Base U P Cut Site Eq End T Bank Pub.
pose proof Bank as(ev&rec&tail&root&stack&Live&N&Spill&Launch&Banks&Pl&_).
destruct(proj1 Live)as(E&R&_).
assert(C:YaM s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Pub ev rec tail root stack C Live N Pl)as(Obs&Parked&Sw&child&fresh&kind&m&Et&Ct&Fr&Sep&Below&NZ&Link&Buf).
destruct(YVs start s t root stack ev rec tail N Spill Launch T Obs)as(Sp&La).
destruct(YaN _ _ _ N)as((_&Gap&_) &_).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfFy s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eaddr;rewrite Eaddr,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Diff:~YF t ev).
{ unfold YF in*;intro A;rewrite Et in A;injection A as<-;lia. }
destruct(Sw Diff fresh Ct)as(Cap&Origin&Ready).
pose proof(Origin t eq_refl End)as New.
refine(YhOC start s t ev rec tail child fresh Bank _ C Obs Et Ct Buf _).
- exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YhPt start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep)
(conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+destruct Link as(_&Prev&Kind&_).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+cbn[parked_banks];rewrite Parked,Old;reflexivity.
- intros old top A B;right;exists kind,m;split;[exact NZ|split;[exact Link|]].
refine(YhOj d t ev fresh lower old top(proj1(path_mapped _ _ _ _ M Site))_ Cap _ B).
+intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6W start st p lower M Base U P Alc(Yn _ _ _ _ _ _ Site Sub)Low).
+rewrite(f_equal(@globals _ _)Eq:globals d=globals s);exact A.
Qed.
End Qta.
Module QcNO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QTF Qmd Qag Qax QaJ QZ Qco QbL QcG Qfl QfE Qc9 Qao QJ QaS QaR QN Qks.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Example generic_floor_checked:YjY[]YA=true/\Yhm YA=true/\
excludes_site Yl1 Ymb YA=true/\
List.forallb(YaG YgSo writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiAO {F}(d s:state 64 F)bs tx msg fence first owns(addr:word 64):code d=Yh ->Y7 d bs tx msg fence first owns ->reached YA d Ybo s ->w2n bs<=w2n addr ->YaJ(w2n addr+8)(globals d) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
YaJ(w2n addr+8)(globals s).
Proof.
intros Code(hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&Top&Fit&Bs&_)Site Above Alloc.
destruct generic_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached YA d q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
split.
- rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)YA d Ybo s Code ltac:(vm_compute;reflexivity)Site));exact Bs.
- refine(Ynf YA d _ Code NoReset YgSo Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
End QcNO.
Module QcNP.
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
Import QY QT Qd2 QaJ QZ QbD Qap QaF QbGJ QQ QbFL Qj4 QJ Qah QcNO Qby Qaa QaR QN QG Qks Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition quiet_path {F}(d s:state 64 F):=exists f h,
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
reached YA d(Yi f)h/\ reached(Yi f)h Ybo s.
Definition YiAP {F}(d s t:state 64 F):=forall bs tx msg fence first owns,Y7 d bs tx msg fence first owns ->Yj t msg 32=Yj s msg 32.
Definition quiet_words {F}(d s t:state 64 F):=forall bs tx msg fence first owns,Y7 d bs tx msg fence first owns ->forall addr,w2n bs<=w2n addr ->YaJ(w2n addr+8)(globals d) ->memory t addr=memory s addr.
Lemma YiAQ {F}(d s t:state 64 F):quiet_words d s t ->YiAP d s t.
Proof.
intros Keep bs tx msg fence first owns R.
pose proof R as(hp&_&_&_&Ptr&_&Max&BT&TF&FM&Top&Fit&_).
apply(Keep bs tx msg fence first owns R).
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists hp;split;[exact Ptr|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma quiet_start_words input ctxt s0 k(d s entry final t:S)child cr cm out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code d=Yh ->reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->reached Ybo s(Yi guestFn_frame_start)entry ->mapped entry ->Ybh entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->YiC entry cm ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->Yy t=Yy final ->
(forall a,w2n a<scratchStart ->memory entry a=memory s a) ->FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->quiet_words d s t.
Proof.
intros D DispatchCode Site(f&h&Kind&AtH&Inner)Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp
bs tx msg fence first owns Rt addr Above Alloc.
destruct(YiAO d s bs tx msg fence first owns addr DispatchCode Rt(Yn _ _ _ _ _ _ AtH Inner)Above Alloc)as(Name&hp&Heap&Bound&High).
change(w2n Yz)with scratchStart in High.
pose proof(Yfej input ctxt s0 k f h entry child bs hp addr D(Yn _ _ _ _ _ _ Site AtH)Kind(Yn _ _ _ _ _ _ Inner Start)Act Fr(eq_trans Bs Name) (eq_trans Hp Heap)High Above Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:YeF child cr addr).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:YiC entry(Yaa(memory entry)child 112)).
{ change(YiC entry(theWord(Yj entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final),
(Yfbz entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QPy QbeK QI1 QbeH QbeG QbfZ QNr QbfT QbfS QY QT QjA QZ Qap Qbg QaF Qaj QbG QQ Qab Qai QJ QaV Qac QoD Qaa QN QdC QG Qks.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiAR(en:S)msg:=exists bs pl rows n bo arr tx log builder fence first,sourceBase<=w2n bs/\Ybv en bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
YYw en en bs tx msg fence first.
Lemma YiAS input ctxt s0 k lower(en entry final:S)child cr cm out msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo en ->lower<=clock(snd(evaluate(Ybo,en))) ->YiAR en msg ->reached Ybo en(Yi guestFn_frame_start)entry ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yyw entry child cr cm ->transfer_arguments en entry cm ->
(forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->Yj final msg 32=Yj en msg 32.
Proof.
intros D start U P Root Time(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&T&J&Rows)At Run Ev Cur Fr Lo Gap Ptr Mode Args Keys Older.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
assert(Ready:Yxr en bs pl rows n bo arr tx log builder msg fence first final).
2:{ exact(proj1(proj2(proj2 Ready))32(or_introl eq_refl)). }
refine(YghE en bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(YgkG en bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root eq_refl Di Bi
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(YghH en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move(YghK en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgX(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0f input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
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
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qbd9 Qc0D Qc0E QQF QbfQ QbfT QbfS QY QT Qk5 Qa2 QU Qgq Qh5 Qb0 QZ QbD Qap QjW Qbg QaF QV7 QtM QQ QbS QiZ Qgp Qx9 Qo1 Qab Qai Qbl Qpa Qj4 QJ Qac Qah Qby QEb Qkl Qaa QN QG Qxv Qks Qae QQ1 Qau QPy Qc0F QDm Qc0M Qaj Qcx QiW QcZ QaiM QbG Qc0x Qc0r Qd3 Qbsx Qgw QbK Qce Qmv QcNP QaJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcNQ Qc1c.
Lemma generic_publication_packet input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->(Ymd s \/YAb s) ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(YAb s ->YhQe s t) /\
((forall root,YAb s ->YiAR s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiM t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Ymd s ->forall d:S,code d=Yh ->reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->quiet_words d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:Ybh s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yjo ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhOI s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhOL Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr&OldLink).
rewrite Cur in Cr;injection Cr as<-.
assert(Lready:YiM ready cr ev rec(n2w 1)msg)by(change(YiM(Yl ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(YhBH Ybo s ready endcall cr ev rec(n2w 1)msg mark mark2 rv
After Mr CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&_&_&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeJ en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(PaidReady:YAb s ->Yyw entry child cr msg).
{ intro LiveRows.
split.
+apply NNPP;intro Miss.
refine(Ygk0 s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss LiveRows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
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
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
refine(YiAS input ctxt s0 k lower s entry final child cr msg out root
D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr(PaidReady LiveRows)_ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(YiC entry msg \/Yyw entry child cr msg) /\YF final child/\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yd1 entry final child cr/\
Yj final child 112=Yj entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiC entry msg).
{ exact(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgeP input ctxt s0 k entry final child cr msg out D(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_introl Q)(conj Ef(conj CurF(conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygk4 input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_intror Q)(conj Ef(conj CurF(conj Watch Pointer)))). }
destruct Observed as(Mode&Ef&CurF&Watch&Pointer).
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y4Y child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold YiM;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->Yj t msg i=Yj site msg i).
{ intros i I;rewrite<-(Fields i ltac:(lia));unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite Yq by lia;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D(Yn _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path
LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry(Registered _(or_intror(or_introl eq_refl))) (Registered _(or_introl eq_refl))).
exact(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men)HighCell(Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply Yq;pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by(pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by lia;lia. }
destruct(YdbP en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(YiV opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold YmO in I;apply Above;rewrite Yq by lia;lia. }
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yem final t child Final _).
destruct Mode as[Qt0|Paid].
+refine(YhPP input ctxt s0 k entry final child cr out D Hit Men(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
*assert(Kept:forall i,List.In i[8;16;232] ->Yj entry child i=Yj opened child i).
{ intros i I;apply Above;rewrite Yq by(cbn in I;intuition lia);lia. }
destruct Placed as(b&h&n&f&top0&W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
*change(YiC entry(theWord(Yj entry child 112)));rewrite Ptr;exact Qt0.
+assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(proj2(proj2(YhPZ input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
Lemma generic_publication_records input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->(Ymd s \/YAb s) ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(forall root,YAb s ->YiAR s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiM t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Ymd s ->forall d:S,code d=Yh ->reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->quiet_words d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.
Lemma YiAT input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->(Ymd s \/YAb s) ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiM t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Ymd s ->forall d:S,code d=Yh ->reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->YiAP d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
destruct(proj2(generic_publication_records input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run))as(child&cr&msg&A&C&F&G&H&L&T&Keep&Rest).
exists child,cr,msg;split;[exact A|split;[exact C|split;[exact F|split;[exact G|split;[exact H|split;[exact L|split;[exact T|]]]]]]].
split;[|exact Rest].
intros Q d Code At Path;exact(YiAQ d s t(Keep Q d Code At Path)).
Qed.
End QcNR.
Module QcNS.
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
Import Qbd9 Qc0D Qc0E QQF QbfQ QbfT QbfS QY QT Qk5 Qa2 QU Qgq Qh5 Qb0 QZ QbD Qap QjW Qbg QaF QV7 QtM QQ QbS QiZ Qgp Qx9 Qo1 Qab Qai Qbl Qpa Qj4 QJ Qac Qah Qby QEb Qkl Qaa QN QG Qxv Qks Qae QQ1 Qau Qc0F QDm Qc0M Qaj Qcx QiW QcZ QaiM QbG Qc0x Qc0r Qd3 Qbsx Qgw QbK Qce Qmv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qta QcNR Qc0O Qc0R Qc0N Qc0S Qbw3 Qbvk QTF QaJ Qbvn Qzh QbO.
Import ListNotations.
Theorem YiAU input ctxt s0 k lower(d s t u:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d Ybo s ->nested_frames root stack((ev,rec)::tail) ->Yaz s ev rec ->Yad s ev ->Yiw s ev ->Yd1 d s ev rec ->
(Ymd s \/YAb s) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->lower<=clock t ->Yy u=Yy t ->YUX start d d u ev rec tail lower.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Ywe input ctxt s0 k lower s D U P Root(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
{ rewrite(f_equal fst Eq:memory u=memory t).
destruct Mode as[Qt|Rows].
- exact(YhGp input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap St Qt Run).
- exact(YhHK input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Rows U P Time Run). }
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- intros a A;rewrite Keep;[exact(Obs a A)| |].
+destruct A as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia].
+intros i I E;subst a;destruct A as([(j&Small&J)|Hi] &_).
*apply(f_equal w2n)in J;rewrite !Off in J by(cbn in I;intuition lia);lia.
*rewrite Off in Hi by(cbn in I;intuition lia);cbn in I;intuition lia.
- split.
+refine(YhGs s u ev rec tail root stack N St Fits _).
intros i I;apply Keep;[rewrite Off by(cbn in I;intuition lia);lia|].
intros j J H;apply(f_equal w2n)in H;rewrite !Off in H by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
+split.
*intros Diff r Cur.
rewrite(f_equal snd Eq:globals u=globals t)in Cur.
destruct(YhOb input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run r Cur)as(Origin&Ready&_).
split;[exact(YhOl d t u ev r lower Eq(YhOk input ctxt s0 k lower d s t ev rec D Root At Ms Ga Fr Gap St Mode U P Time Run Pl r Cur))|].
split;[exact(YhOo start d u t r _ _ _ At Run(f_equal fst Eq)Origin)|].
intros child A;refine(YhOZ t u child r Eq(Ready child _)).
unfold YF in A;now rewrite(f_equal snd Eq:globals u=globals t)in A.
*destruct(YiAT input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)as(child&cr&msg&Act&C&Fc&G&L&Link&_&_&_&B).
exists child,cr,(n2w 1),msg.
unfold YF,YiM,Yj;rewrite(f_equal snd Eq:globals u=globals t),(f_equal fst Eq:memory u=memory t).
assert(NZ:(n2w 1:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link(Yem t u child Eq B)))))))).
Qed.
End QcNS.
Module QcNT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbNi Qah QbNh Q7E Qx7 QY Q6h QT QU Qjn QZ Qap QaF Qf1 QaN QQ QjI Qbl QN QcY QhO QAs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YiAV {F}(a en:state 64 F)ev:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\
(recipient=(ev+n2w 240)%w \/exists pm,Yj a ev 112=panSem.Word pm/\
(Yg0K ev(pm+n2w 32)%w ->Yj a pm 32=panSem.Word recipient)).
Lemma YiAW {F}(a h en:state 64 F)ev:Yy h=Yy a ->YiAV h en ev ->YiAV a en ev.
Proof.
intros Data;unfold YiAV,Yj;rewrite(f_equal fst Data:memory h=memory a);auto.
Qed.
Lemma YiAX {F}(h u en:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->caller_path Yb0 tgt u(Yi(YaA op))h ->YEx u en ->YiAV h en ev.
Proof.
intros Op M Fr Ev Path(sender&recipient&Caller&To&LocalTo&_).
destruct(Yg0V h u ev op tgt Op M Fr Ev Path)as(pm&dest&Ptr&_&Actual&Kind).
unfold Ya in Actual;rewrite LocalTo in Actual;injection Actual as<-.
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right;exists pm;auto].
Qed.
End QcNT.
Module QcNU.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbbK Qbdy Qks QbbI QbbJ Qcf QDf QjF QY QT QU Qap QaF QOn Qf1 QEr QaN QQ QjI Qaw Qab QaE Qpa QJ Qac Qah Qk7 Qa4 QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate Yh.
Import asm.
Definition YiAY {F}(a en:state 64 F)ev:=exists pm,Yj a ev 112=panSem.Word pm/\YgZ9 en ev pm.
Lemma YiAZ {F} op p(a h t en:state 64 F)ev ret:
(op=244 \/op=250) ->Yi(YaA op)=p ->mapped h ->YH ev ->YF a ev ->Yy h=Yy a ->evaluate(p,h)=(Some(panSem.Return ret),t) ->reached p h Ybo en ->YiAY a en ev.
Proof.
intros Op<- M Fr Ev Data Run At.
assert(Args:fst(YkC(Yi(YaA op)))=fst(YkC(Yoy op)))by(destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yhd nil(Yi(YaA op))=Some(DecCall(strlit "started")One(strlit "generic_call")
(fst(YkC(Yi(YaA op))))QEr.after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YgZG op _ h t ret eq_refl Op Args Cut M Run)as(pre&actual&mid&flag&post&fin&_&_&Entry&_&Recipient&_).
pose proof(Yggi op h en actual Op(proj1 M)At Entry)as<-.
assert(Active:YF h ev)by(unfold YF;rewrite(f_equal snd Data:globals h=globals a);exact Ev).
destruct(Recipient ev Fr Active)as(pm&Slot&Key).
exists pm;split;[unfold Yj;rewrite<-(f_equal fst Data:memory h=memory a);exact Slot|exact Key].
Qed.
End QcNU.
Module QcNV.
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
Import QFa Qhe Qbfn Qee QCu Qty QY QT Qc7 QjA Qan QaJ Qap Qbg QaF QbS Qai QJ Qah Qaa QN QdC QG Qbf QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YiAa input ctxt s0 k lower(d u entry fin:S)child cr m sender key out
bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->evaluate(YA,d)=(None,u) ->lower<=clock u ->reached YA d(Yi guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word m ->Yd8(w2n cr)(globals entry) ->YgX entry child(cr+n2w 103)%w ->Ybv entry bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yj entry m 16=panSem.Word sender ->Yj entry m 32=panSem.Word key ->Ycv bs tx msg fence first entry sender ->Ycb entry bs tx msg fence first key ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->Yy u=Yy fin ->Ycb u bs tx msg fence first key/\
(forall i,List.In i[32;152;160] ->Yj u msg i=Yj entry msg i).
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables Journal Floor Sent Addr Sender K Body End.
assert(Id:Ym7 entry entry bs tx msg fence first).
{ split;[intros own R;exact R|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Tables)))as Fields.
unfold Yf9;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(Ygl3 entry bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry fin child cr m sender key out D U P(Yn _ _ _ _ _ _ Site At)Body(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At Run Body))
(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act Cur Fr Low Gap Ptr Order Fresh(conj Tables Id)Journal Sent Addr Sender K)as Post.
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Du&_&Bu&_).
assert(Dom:memaddrs u=memaddrs fin)by(now rewrite Du,Df,(YbD _ _ _ _ At)).
assert(Byte:be u=be fin)by(now rewrite Bu,Bf,(reached_byte_order _ _ _ _ At)).
split.
- refine(Yca fin u _ _ _ _ _ _ _(Yca entry fin _ _ _ _ _ _(proj1(proj2 Post))K)).
intros owns R;exact(proj1(YgRS fin u bs tx msg fence first End Dom Byte owns R)).
- intros i I;unfold Yj;rewrite(f_equal fst End:memory u=memory fin).
exact(proj1(proj2(proj2 Post))i I).
Qed.
Definition YiAb(entry:S)m key:=Yj entry m 32=panSem.Word key/\
exists bs pl rows n bo arr tx log builder anchor fence first sender,Ybv entry bs pl rows n bo arr tx log builder anchor fence first/\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
w2n YG<=w2n bs/\Yj entry m 16=panSem.Word sender/\
Ycv bs tx anchor fence first entry sender/\Ycb entry bs tx anchor fence first key.
End QcNV.
Module QcNW.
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
Import QFa Qhe Qbfn Qee QCu Qty QY QT Qc7 QjA Qan QaJ Qap Qbg QaF QbS Qai QJ Qah Qaa QN QdC QG Qbf QaW QcNV Qbo Qvc Qm5 QZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YiAc {F}(s:state 64 F)m anchor:=exists bs pl rows n bo arr tx log builder fence first sender key,Ybv s bs pl rows n bo arr tx log builder anchor fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Yj s m 16=panSem.Word sender/\Yj s m 32=panSem.Word key/\
(YcL bs sender \/Ycb s bs tx anchor fence first sender) /\Ycb s bs tx anchor fence first key.
Lemma YiAd(s entry:S)m anchor hp:table_heap_frame s entry hp hp ->FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->Yj entry m off=Yj s m off) ->YiAc s m anchor ->YiAc entry m anchor.
Proof.
intros Frame J Cells(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&key&
(R&Ix&Fld&Links) &Log&Mark&Send&Recv&A&B).
pose proof(Yse s entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,key.
rewrite J,Cells,Cells by lia.
refine(conj Tables(conj Log(conj Mark(conj Send(conj Recv _))))).
assert(Lift:forall k,Ycb s bs tx anchor fence first k ->Ycb entry bs tx anchor fence first k).
{ intros k K;refine(Yca s entry _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxy s entry bs tx anchor fence first hp hp Frame X Y)). }
split;[destruct A as[Sep|H];[now left|right;exact(Lift sender H)]|exact(Lift key B)].
Qed.
Lemma YiAe input ctxt s0 k lower(d u entry fin:S)child cr m key out anchor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->evaluate(YA,d)=(None,u) ->lower<=clock u ->reached YA d(Yi guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word m ->Yd8(w2n cr)(globals entry) ->YgX entry child(cr+n2w 103)%w ->YiAc entry m anchor ->Yj entry m 32=panSem.Word key ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->Yy u=Yy fin ->
(exists bs tx fence first,Ycb u bs tx anchor fence first key) /\
Yj u anchor 32=Yj entry anchor 32.
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&addr&Tables&J&Floor&Sent&Addr&Sender&Key)Read Body End.
rewrite Read in Addr;injection Addr as<-.
pose proof(YiAa input ctxt s0 k lower d u entry fin child cr m sender key out
bs pl rows n bo arr tx log builder anchor fence first D U P Site Run Time At Act Cur Fr Low Gap
Ptr Order Fresh Tables J Floor Sent Read Sender Key Body End)as(K&Words).
split;[|exact(Words 32(or_introl eq_refl))].
exists bs,tx,fence,first;exact K.
Qed.
Lemma YiAf(s entry:S)m anchor hp:table_heap_frame s entry hp hp ->YiAc s m anchor ->Yj entry anchor 32=Yj s anchor 32.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&first&_&_&
((h&_&_&_&H&_&_&_&_&_&Fit&Bound&_) &_) &_).
destruct Frame as[Ptr _ _ _ _ _ _ _ Older].
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp);unfold Yj;apply Older;rewrite Yq by lia;lia.
Qed.
End QcNW.
Module QDh.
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
Import Qhe Qyf QQG Qee Qb6 Qbev QeH QkY QY Qgw QU QcLL QL9 QIo QEJ QcLT QQa Qan QaJ QZ Qap QjX QQ QbS QcN7 Qab Qai QcLY QAn QJ QcNW Qzh Qaa QN QkC QdC QG Qad Qaq.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YvB(s:S)(msg:word 64):=exists bs pl rows n bo arr tx log builder fence first m ca sender sp fp,Ybv s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "cm")m/\
Yj s m 32=panSem.Word ca/\Ycb s bs tx msg fence first ca/\
Yj s m 16=panSem.Word sender/\Ycv bs tx msg fence first s sender/\
Ya s(strlit "child_mark")sp/\Ya s(strlit "child_mem_mark")fp/\
w2n m+176<=w2n sp/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).
Lemma YiAg(s:S)m msg:Ya s(strlit "cm")m ->YvB s msg ->YiAc s m msg.
Proof.
intros Cm(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&sp&fp&Tables&J&Floor&Name&Addr&New&Sent&Read&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,ca.
exact(conj Tables(conj J(conj Floor(conj Sent(conj Addr(conj Read New)))))).
Qed.
Lemma YiAh(s:S):Yi9W s<->exists msg,YvB s msg.
Proof.
split.
- intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&I).
exists msg,bs,pl,rows,n,bo,arr,tx,log,builder;exact I.
- intros(msg&bs&pl&rows&n&bo&arr&tx&log&builder&I).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg;exact I.
Qed.
Theorem YiAi bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d Ygi s ->evaluate(YA,d)=(None,u) ->lower<=clock u ->mapped s ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(Ygi,s)=(None,z) ->
(forall a,YB msg 176 a ->memory z a=memory s a) /\
Ybv z bs pl rows n bo arr tx log builder msg fence first/\
Ycb z bs tx msg fence first ca/\Yb8 s z bs tx msg fence first/\
YZe s z/\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi4I s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YnG s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3n input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YnG b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSP c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YnG v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:YZe s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(Ygi0 c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In),
(f_equal globals B:globals c=globals b),
(Ygi0 a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In),
(f_equal globals A:globals a=globals s);reflexivity. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(Yi9T input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as(NonceKeep&Tf&N).
pose proof(proj2(Yi3v input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m
D Root Re U P Me Te Arg(or_intror Ke)Je Se Floor Inc ltac:(lia)))as Above.
destruct(YnG f z bs pl rows n bo arr tx log builder msg fence first ca F Tf(Yca e f _ _ _ _ _ _ N Ke))as(Tz&Kz).
assert(All:Yb8 s z bs tx msg fence first).
{ intros owns R.
apply(Ya4 f z _ _ _ _ _ F),N,(Ya4 v e _ _ _ _ _ E),Keep,
(Ya4 b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(Ya4 s a _ _ _ _ _ A owns R))). }
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C),
(f_equal memory E:memory e=memory v),(MarkKeep addr C),
(f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f),
(Yi49 e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n Yz)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v),
(Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
Theorem YiAj msg input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d Ygi s ->evaluate(YA,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->reached YA d YfK z ->YvB s msg ->Ya s(strlit "kind")(n2w 2) ->
(forall key,key=strlit "cm" \/List.In key YfI ->FLOOKUP(locals z)key=FLOOKUP(locals s)key) ->qbb o ev rec s ->evaluate(Ygi,s)=(None,z) ->Yiw s ev ->YvB z msg/\Yiw z ev/\
Yj z msg 32=Yj s msg 32.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M Hit(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp)Kind Names I Pre Fits.
destruct(YiAi bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre)as(Words&Tz&Kz&All&Close&Above).
destruct(YeX s ev rec(proj1(proj1 I)))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
split.
2:{ split;[refine(Yi4S s z ev Fe Fits _);intros addr L;apply Above;lia|].
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound0&_).
pose proof(w2n_lt hp);unfold Yj;apply Words;unfold YB;rewrite Yq by lia;lia. }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k d YfK z _ D Root Hit(proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|R];[now left|right;exact(Yca s z _ _ _ _ _ _ All R)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact Ms.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End QDh.
Module QcNX.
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
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY QT QU Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ QZ Qap Qbg QaF Qaj Qvc Qm5 QjX QQ QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QN QkC QdC QG Qae Qbf Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YH4 {F}(s:state 64 F)ev msg:=exists bs pl rows n bo arr tx log builder fence first ca sender,YH ev/\YF s ev/\
Ybv s bs pl rows n bo arr tx log builder msg fence first/\
Ya s(strlit "sender_address")sender/\(YcL bs sender \/Ycb s bs tx msg fence first sender) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca.
Lemma YiAk(s t:S)ev msg:YH4 s ev msg ->gas_step s t ev ->YZz s t ->YH4 t ev msg.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&Ix&Sender&Key&J&Floor&K&Created) (G&D&B&W)Names.
assert(Outer:Y77 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBT s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(Ylu bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(YR6 s t bs tx msg fence first ca Pass Created))))))))).
- unfold YF;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct Ix as(R&Reads&Fields&Links).
refine(Yse s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
Theorem YiAl(s w a stop:S)bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:mapped s ->reached YcT s YhV w ->reached YcT s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(v,stop) ->Yqp v ->YH ev ->Yaz s ev rec ->YZe s a ->Ybv a bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Ycb a bs tx msg fence first ca ->Ycv bs tx msg fence first a sender ->YvB w msg.
Proof.
intros M Sc Path Run Flow Fr Stack Keys Tables J Floor Ca Sender New Read.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(Yghu a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiK x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(Yn _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9N s w site(proj1 M)Sc Site)as ->.
assert(Keep:Yb8 a site bs tx msg fence first).
{ intros owns R.
refine(Yi0 a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(YgiO a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(Yca a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(Yca a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
Import ListNotations.
Theorem YiAm msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d YcT s ->evaluate(YA,d)=(None,u) ->lower<=clock u ->YH4 s ev msg ->Yaz s ev rec ->reached YcT s YhV w ->evaluate(YcT,s)=(v,last) ->Yqp v ->YvB w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
destruct(Yi9R s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(YiAk s x ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Yghd x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(Yn _ _ _ _ _ _ Rd(Yn _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YnG x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(Yi9U input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf&Keep).
destruct(YnG fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yca en fin _ _ _ _ _ _ Keep Ke))as(Ta&Ka).
pose proof(Yn _ _ _ _ _ _ Path Next)as Pa.
refine(YiAl s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Flow Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(YeX s ev rec Stack)as(sp&Sp&_).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(Yi49 en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root(Yn _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit(proj1 journal_globals_fixed));exact Je.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(Yca fin after _ _ _ _ _ _(Ya4 fin after _ _ _ _ _ Out)
(Yca en fin _ _ _ _ _ _ Keep R)).
Qed.
Theorem YiAn msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->reached YA d YcT s ->evaluate(YA,d)=(None,u) ->lower<=clock u ->YH4 s ev msg ->Yaz s ev rec ->reached YcT s YhV w ->evaluate(YcT,s)=(Some(panSem.Return v),last) ->YvB w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
exact(YiAm msg input ctxt s0 k lower d u s w last ev rec _ D U P Root Rd DRun Cut I Stack Sc Run(or_introl(ex_intro _ v eq_refl))).
Qed.
 
Definition YiAo {F}(d u:state 64 F)anchor:=forall(second:bool)e h ev rec w last,let handler:=Yi(if second then guestFn_op_create2 else guestFn_op_create)in
reached YA d handler e ->Yl e=Yl d ->reached handler e YcT h ->qbb d ev rec h ->reached YcT h YhV w ->evaluate(YcT,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->Yl u=Yl last ->YH4 h ev anchor.
End QcNX.
Module QcNY.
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
Import QT Qhe QY QaJ QaF QJ QN Qah Qap QcNX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition YiAp {F}(d u:state 64 F) (key:word 64) :=forall anchor,YiAo d u anchor ->exists bs tx fence first,Ycb u bs tx anchor fence first key.
Definition YiAq {F}(d u:state 64 F) :=exists child fresh m key,YF u child/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) /\
Yj u fresh 16=panSem.Word(n2w 2) /\Yj u child 112=panSem.Word m/\Yj u fresh 40=panSem.Word m/\Yj u m 32=panSem.Word key/\
w2n child+280<=w2n(m+n2w 32)%w/\YiAp d u key.
End QcNY.
