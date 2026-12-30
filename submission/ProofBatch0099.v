From Candidate Require Import ProofBatch0098 ProofBatch0095 ProofBatch0096 ProofBatch0097 ProofBatch0090 ProofBatch0054 ProofBatch0084 ProofBatch0000 ProofBatch0070 ProofBatch0034 ProofBatch0002 ProofBatch0007 ProofBatch0018 ProofBatch0036 ProofBatch0001 ProofBatch0089 ProofBatch0062 ProofBatch0083 ProofBatch0058 ProofBatch0055 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0013 ProofBatch0003 ProofBatch0006 ProofBatch0085 ProofBatch0047 ProofBatch0067 ProofBatch0086 ProofBatch0043 ProofBatch0057 ProofBatch0011 ProofBatch0080 ProofBatch0022 ProofBatch0063 ProofBatch0010 ProofBatch0032 ProofBatch0023 ProofBatch0008 ProofBatch0035 ProofBatch0021 ProofBatch0012 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0056 ProofBatch0046 ProofBatch0045 ProofBatch0014 ProofBatch0028 ProofBatch0037 ProofBatch0026 ProofBatch0081 ProofBatch0059 ProofBatch0092 ProofBatch0075 ProofBatch0091 ProofBatch0066 ProofBatch0093 ProofBatch0082 ProofBatch0077 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0072 ProofBatch0040 ProofBatch0044 ProofBatch0073 ProofBatch0064 ProofBatch0065 ProofBatch0078 ProofBatch0087 ProofBatch0088 ProofBatch0069 ProofBatch0053 ProofBatch0051 ProofBatch0049 ProofBatch0076 ProofBatch0030 ProofBatch0074 ProofBatch0019 ProofBatch0029 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0061 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0071.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module QbdE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h QCV QbcJ QbcO QHV QbW5 Q1z QbbY QRi QIy QbbQ QPD QTS Qyq Qar Qx7 QT QU Qkh Qan QZ Qap Qbp QaF Qf1 Qaj Qm5 QaD QgB Qgv Qk3 QQ Qa6 Qab Qai Qao QJ Qac Qaa QN QG Qam Qau Qad QY Qjh QaV QkL QbdB QHs QYH QbdC QbbV QZc QbbE Qb0 Qa5 Qkd Q0H QbdD QbEt QkC QS1 Qadl Qby QdE Qae Qm3 QSw Qhy.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygeb input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys YbF en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YIF en x ev ->reached YbF en(Yi guestFn_get_account)g ->Ya g(strlit "addr")target ->YcL bs target ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
Live ev rec a post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\
(forall i,(i=168 \/i=176) \/i=88 ->Yj post ev i=Yj pre ev i) /\
Yj post ev 216=Yj x ev 216/\
YeT pre post bs tx msg fence first/\
(forall key,Yw7 pre(Yaa(memory pre)ev 168)key ->Yw7 post(Yaa(memory post)ev 168)key).
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YIF pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YIF;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgeX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(KeyArg:Yd6 g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- refine(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z post
Fr Gap Clear Before After eq_refl eq_refl eq_refl _).
exact(YgTf input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- pose proof(YaO _ _ _ _ Path)as End;rewrite Run in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yf5 g bs tx target Read KeyArg)as(Kp&Kb).
destruct(Y6T input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run ltac:(lia)St RM Floor target Kp Kb Addr)as(Preserve&High).
split.
+intros q I;transitivity(memory x q).
*change(memory z q=memory g q);apply High;lia.
*apply(proj2(proj2(proj2 Frame)));intros i J Eq.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
subst q;cbn in J;rewrite Yq in I by(change(dimword 64)with 18446744073709551616;lia);lia.
+split.
2:{ split.
{ change(memory z(ev+n2w 216)%w=memory g(ev+n2w 216)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- intros owns R.
assert(Rg:=Yi0 pre g bs tx msg fence first owns R(proj1(proj2 Frame)) (proj1(proj2(proj2 Frame)))ltac:(intros key _;rewrite<-(proj1 Frame);reflexivity)ltac:(intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia])).
destruct(Preserve owns Rg)as(more&Rz&Ext).
exists more;exact(conj(Yhg z post bs tx msg fence first more eq_refl Rz)Ext).
- intros key Safe.
destruct L as((_& (_&aa&ak&Linked) &_) &_).
pose proof(Ygea pre g bs pl rows n bo arr tx log builder msg fence first ev aa ak Fr Frame Linked)as AtG.
destruct(YeX g ev rec St)as(sp&Sp&Low&Cap).
destruct(Yfb2 input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr KeyArg Fr AtG Sp ltac:(lia)Run)as(_&AtZ).
pose proof(proj1 Linked)as(hp&_&_&_&H&_&Hi&_).
assert(Hg:Yo g hp)by(change(Yo x hp);unfold Yo;rewrite(proj1 Frame);exact H).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Path))as Mg.
destruct(YfaC g z(w2n hp)val(proj1 Mg)
(ex_intro _ hp(conj Hg(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow&_).
exact(YgeZ pre z _ _ _ _ _ _ _ _ _ _ _ _ ev aa ak hp stop key Linked AtZ H Ptr Grow Safe). }
intros i J;unfold Yj;transitivity(memory x(ev+n2w i)%w).
*change(memory z(ev+n2w i)%w=memory g(ev+n2w i)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia.
Qed.
End Loss.
End QbdE.
Module QbdF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbcU QbcT Q1z QbbY QbcQ QbcX QTS Qar Qx7 QT Qd2 Qan Qap QAU Qbp Qf1 Qgv Qk3 QQ Qa6 Qfq Qai QbF2 Qao QJ Qac Qah QN QG QAs Qau QPD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygec(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\
Yex ev u a/\YeF ev u a/\cellP s ev u a(memory s a) /\
(f=strlit "get_account" \/f=strlit "is_account_alive") /\YN site f args/\
reached(before_mark Yb0(Yi f0))h site x/\Live ev u a x/\
QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.
Theorem Yged input ctxt s0 k sys h op ev lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->mapped h ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Yga8 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygec h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Cold&Site&Bad&Sender&Lost).
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
exfalso.
assert(Mark:price_leaf site=true).
{ destruct Names as[W|[->|N]];[rewrite(proj1(Site W));reflexivity| |contradiction].
unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(proj1(YgcP op Op))h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)
(conj(YJT bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena(proj1 Cell)Root)Ix)). }
destruct(YgcV op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(YgcZ input ctxt s0 k sys h mid x f0 Yb0(YgV op) (paid_tail op)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order(proj2(YgcP op Op))Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold(fun Eq _=>Bad Eq)))).
Qed.
End Loss.
End QbdF.
Module QbdG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbcU QbcT Q1z QbbY QbcQ QbcX QTS Qar Qx7 QT Qd2 Qan Qap QAU Qbp Qf1 Qgv Qk3 QQ Qa6 Qfq Qai QbF2 Qao QJ Qac Qah QN QG QAs Qau Qaa Qab QU QHV Qyq Qm5 Qkh Qaj QaD Qam QbdF QPD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygee(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\
Yex ev u a/\YeF ev u a/\cellP s ev u a(memory s a) /\
(f=strlit "get_account" \/f=strlit "is_account_alive") /\YN site f args/\
reached(before_mark Yb0(Yi f0))h site x/\Live ev u a x/\
QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "get_account" ->~exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\
YcL bs addr) /\(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.
Theorem Ygef input ctxt s0 k sys h f0 ev lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygec s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygee h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Sender&Lost).
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split].
intros -> (target&Addr&Mode);apply Lost.
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(YgTf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
Qed.
End Loss.
End QbdG.
Module QbdH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbcU QbcT Q1z QbbY QbcQ QbcX QTS Qar Qx7 QT Qd2 Qan Qap QAU Qbp Qf1 Qgv Qk3 QQ Qa6 Qfq Qai QbF2 Qao QJ Qah QN QG QAs Qau Qaa Qab QU QHV Qyq Qm5 Qkh Qaj QaD Qam QbdF QPD QbdG QbbQ QbW5 Q7E QaF QRi Qac Q3h.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygeg(h:S)f0 ev:Prop:=exists u a site args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\
Yex ev u a/\YeF ev u a/\cellP s ev u a(memory s a) /\
YN site(strlit "is_account_alive")args/\
reached(before_mark Yb0(Yi f0))h site x/\Live ev u a x/\
QJ.entry_call x(strlit "is_account_alive")args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w/\
~Live ev u a z.
Theorem Ygeh(h:S)op ev:
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->Yyi s ev msg bs ->Ygee s bs pl rows n bo arr tx log buf address msg fence first lo h(YaA op)ev ->Ygeg h(YaA op)ev.
Proof.
intros Op M Ev E Ga Root Tables Loc(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Bad&Site&Lost).
destruct Names as[->| ->].
- exfalso;apply(Bad eq_refl).
refine(YgZe op h x ev bs site args p ls rt Op M Fr Ev At(Site eq_refl)Here Enter _).
exact(YgNu s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX))))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(YWz op h ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter).
Qed.
End Loss.
End QbdH.
Module QbdI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbcU QbcT Q1z QbbY QbcQ QbcX QTS Qar Qx7 QT Qd2 Qan Qap QAU Qbp Qf1 Qgv Qk3 QQ Qa6 Qfq Qai QbF2 Qao QJ Qac Qah QN QG QAs Qau Qaa Qab QU QHV Qyq Qm5 Qkh Qaj QaD Qam QbdF QPD QbdH QbcO Qad QZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygei input ctxt s0 k sys h f0 ev lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~Ygeg s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout(rec&a&site&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Here&At&LiveX&Enter&Run&Addr&Lost).
apply Lost.
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Loss.
End QbdI.
Module QbdJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import Qti Qae1 Qbe.
Example single_quote_read_only:arithmetic_read_only(arithmetic_reader 5)(Yi guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygej {F}(s t:state 64 F)key sh es q rv:mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->exists f d(mid last:state 64 F),mapped mid/\Yy mid=Yy s/\
locals mid=locals s|+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\
w2n d<137438953472/\w2n d mod 32=0/\
forall ev cur a b c h i j k l,YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->extra.OPT_MMAP(eval s)es=Some[Yi2 a b c h;Yi2 i j k l] ->f<>YjG ->Yhk i j k l=n2w 0 \/w2n(Yhk a b c h)+w2n(Yhk i j k l)<=w2n cur+w2n d.
Proof.
intros M Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost1")=Some([(strlit "start",Yg7);(strlit "size",Yg7)],(Yi guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdHG entry z val(proj1 M)Body)as(f&d& -> &Bound).
destruct(YdI6 entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(Ydq _(YbV 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(YQ _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur a b c h i j k l Fr Ev Cell A Operands Fin;rewrite Args in Operands;injection Operands as ->.
exact(YdJ0 entry z ev cur a b c h i j k l f d M Fr Ev Cell A eq_refl eq_refl Body Fin).
Qed.
End QbdJ.
Module QbdK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import QbdJ Qadw QaB QaL Qak Qce.
Theorem Ygek {F}(s t:state 64 F)ev cur a b c h i j k l fee delta:mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->FLOOKUP(locals s)(strlit "s2")=Some(Yi2 a b c h) ->FLOOKUP(locals s)(strlit "n2")=Some(Yi2 i j k l) ->evaluate(Yi guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->fee<>YjG ->Yhk i j k l=n2w 0 \/w2n(Yhk a b c h)+w2n(Yhk i j k l)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Roof Al Off Size Run Fin.
destruct(Ygej _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&_).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=YjG)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=YjG))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Ygp 32)=Some saved)in Read;rewrite(YeI m ev 32 cur Em(Ycg m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaD store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbK entry v _ _ _ _(YdC entry _ ev 32 Em)W First)))as Cell.
destruct(Ybl _ _ _ _ First)as(Lv&Gv).
assert(EvV:YF v ev)by(unfold YF;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(Ygej _ _ _ _ _ _ _(YQ _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&Cover).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaD store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybl _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=YjG)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=YjG))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply Yt3 in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>YjG)by(intro Eq;assert(T:bool_decide(g=YjG)=true)by(now apply bool_decide_spec);congruence).
specialize(Cover ev(cur+x)%w a b c h i j k l Fr EvV Cell Align).
assert(Args:extra.OPT_MMAP(eval v)[Var Local(strlit "s2");Var Local(strlit "n2")]=Some[Yi2 a b c h;Yi2 i j k l]).
{ cbn[extra.OPT_MMAP eval];rewrite Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;rewrite Lm,!FLOOKUP_UPDATE;cbn;rewrite Off,Size;reflexivity. }
destruct(Cover Args NZ)as[Z|H];[now left|right];rewrite Add in H;unfold word_add;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbdK.
Module QbdL.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].
Import QaZ Qs0 QdU Qsp QrX Qah QbdK QaF.
Definition Ygel tail:=DecCall(strlit "need")One(strlit "add_sat")
[Var Local(strlit "access_cost");RField 0(Var Local(strlit "x"))]
(Seq(discard "charge_gas"[Var Local(strlit "need")])tail).
Theorem Ygem {F}(s t:state 64 F)ev gas access fee delta tail rv:code s=Yh ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Ya s(strlit "access_cost")access ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Ygel tail,s)=(Some(panSem.Return rv),t) ->fee<>YjG/\exists after:word 64,w2n after+w2n access+w2n fee=w2n gas.
Proof.
intros C Ev Gas Budget X Q Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Add&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,Q in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(YaL3 entry mid access v eq_refl Add)as(need& -> &_).
pose proof(@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yi guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Tail)as(args&sub&lx&rt&ret&paid&Arg&Lookup&Pay&Rest).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as<-.
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,YaTE in Lookup;injection Lookup as<- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(Yadc _ _ _ Pay)as(e&before&Active&Read&Old).
assert(Eu:YF pay ev)by(unfold YF;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YF in Eu;rewrite Eu in Active;injection Active as<-.
unfold Yj in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as<-.
destruct(Y05 pay paid ev gas need ret Eu eq_refl Read Pay)as(after&Cell&Debit).
assert(NZ:ValWord need<>ValWord YjG)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(Y70 entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum&Eq&Total);injection Eq as<-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|exists after;lia].
Qed.
End QbdL.
Module QbdM.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].
Import QaZ Qs0 QdU Qsp QrX QbdK QaF QbdL Qa53 Qap Qpj Qabx Qah Qe3.
Lemma Ygen {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yh ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Y2D tail,s)=(Some(panSem.Return rv),t) ->fee<>YjG/\w2n fee+100<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
destruct(Ydv _ _ _ _ _(Qhm.YMo(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yao5 eq_refl)Run)as(after&Step&Next).
assert(Data:=@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yao5 eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(YlD(strlit "x")Yao5 eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
assert(Access:exists a,Ya after(strlit "access_cost")a/\100<=w2n a).
{ rewrite(evaluate_eqn Yao5)in Step;unfold Yao5 at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]| |]|];try discriminate Step;destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[injection Step as<-|discriminate Step].
exists(n2w 3000);split;[unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|change(100<=3000);lia].
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-;exists(n2w 100);split;[unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]. }
destruct Access as(a&A&Floor);destruct(Ygem after last ev gas a fee delta tail rv Ca Ea Ga Small A Xa Next)as(Fin&bal&Total);split;[exact Fin|lia].
Qed.
End QbdM.
Module QbdN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Import QaeD QaeC QaeA Qae1 Qti QaeF QaeE.
Definition Ygeo(cur fee delta:word 64)(gas:N):=let extent:=w2n cur+w2n delta in
YTV(extent/32)+(gas-w2n fee)<=200000000/\extent<=10215424.
Lemma Ygep cur fee delta gas:w2n cur mod 32=0 ->w2n delta mod 32=0 ->YTV((w2n cur+w2n delta)/32)=YTV(w2n cur/32)+w2n fee ->YTV(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->Ygeo cur fee delta gas.
Proof.
intros Al D Price Budget Paid;unfold Ygeo.
assert(B:YTV((w2n cur+w2n delta)/32)<=200000000)by lia.
pose proof(YdJ2 _ _ B)as Words;rewrite block_memory_words_checked in Words.
assert(A:(w2n cur+w2n delta)mod 32=0)by(rewrite N.add_mod by discriminate;rewrite Al,D;reflexivity).
pose proof(N.div_mod(w2n cur+w2n delta)32 ltac:(discriminate));split;lia.
Qed.
End QbdN.
Module QbdO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import QbdJ Qadw QaB QaL Qak Qce QaeG QaeE QaeC QbdN.
Theorem Ygeq {F}(s t:state 64 F)ev cur fee delta gas:mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yi guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->YTV(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->Ygeo cur fee delta gas.
Proof.
intros M Fr Ev Len Roof Al Run Budget Paid.
assert(Fin:fee<>YjG)by(intro E;subst fee;change(w2n YjG)with 18446744073709551615 in Paid;lia).
destruct(YdJG _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=YjG)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=YjG))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Ygp 32)=Some saved)in Read;rewrite(YeI m ev 32 cur Em(Ycg m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaD store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbK entry v _ _ _ _(YdC entry _ ev 32 Em)W First)))as Cell.
destruct(Ybl _ _ _ _ First)as(Lv&Gv).
assert(EvV:YF v ev)by(unfold YF;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(YdJG _ _ _ _ _ _ _(YQ _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaD store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybl _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=YjG)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=YjG))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply Yt3 in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>YjG)by(intro Eq;assert(T:bool_decide(g=YjG)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>YjG)by(intro Eq;assert(T:bool_decide(f=YjG)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px&Fx).
destruct(SecondPrice ev(cur+x)%w Fr EvV Cell Align NZ)as(Py&Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
apply(Ygep cur(f+g)%w(x+y)%w gas Al Axy);try assumption.
rewrite Add in Py;rewrite Dsum,Fsum,N.add_assoc,Py,Px;lia.
Qed.
Import QbdK.
End QbdO.
Module QbdP.
Import Qac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import QbdJ Qadw QaB QaL Qak Qce QbdK QbdM Qa53 QhI Qajg QaMj Qabx Qcx Qf1 QAs QaN Qbk Ql8 QeD QJ QbdO.
Definition Yger key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2")
[Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")]
(DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](Y2D tail)).
Definition Yges(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "extend_memory_cost2")|_=>false end.
Theorem Yget {F}(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yger key tail,s)=(Some(panSem.Return rv),t) ->exists a b c d i j k l fee delta(u last:state 64 F),FLOOKUP(locals s)(strlit "out_start")=Some(Yi2 a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(Yi2 i j k l) /\
reached(Yger key tail)s(Y2D tail)u/\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y2D tail,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YA3[strlit "out_start";strlit "out_size"]s u/\ Yy u=Yy s/\
w2n fee+100<=w2n gas/\w2n delta<274877906944/\
(QaeC.YTV(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Yger key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some([(strlit "s1",Yg7);(strlit "n1",Yg7);(strlit "s2",Yg7);(strlit "n2",Yg7)],(Y7p,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yg7)=shape_of ?v|- _=>destruct(YHi v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yg7)=shape_of ?v|- _=>destruct(YHi v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdHJ entry z value C Body)as(f&delta& -> &Limit).
pose proof(Ydf4 entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd8J st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yy u=Yy s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygen u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YA3[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(QaeC.YTV(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(Ygeq entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(Ygek entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End QbdP.
Module QbdQ.
Import Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QP7 QQQ QpY QT QN QQ Qap QY Qxd QeU QaMU Qf1 QhK Qbb QaG QaY Qak Qaw QeD QhO Qa8 Q4h Qam Qbl Qd5 QcY QhN Qa5 QU QJ Qby Qzh QuG.
Open Scope N_scope.
Lemma Ygeu {F}(s t:state 64 F)key f args ev cost:YrO f=Some cost ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YxF s t key f args ->globals t=globals s/\forall off,off<232 ->off<>16 ->Yj t ev off=Yj s ev off.
Proof.
intros Check M Fm Ev(vs&b&ls&sh&rv&z&Args&Look&Run& ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YrO in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*;destruct(Yj en ev 16)as[sp]eqn:S.
assert(R:eval en(Ygp 16)=Some(ValWord sp))by(apply(YeI en ev 16 sp Ev);[apply(Ycg en ev 16 M Fm);lia|exact S]).
destruct(YEH en z ev sp rv Ev R Run)as(G&_&Other);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply(Other(ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !QZ.Yq in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YwL(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G&Mem);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem(ev+n2w off)%w);left;rewrite YvZ by lia;lia.
Qed.
Theorem Ygev {F} fuel p root(start s t:state 64 F)ev ret tail n:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\globals u=globals s/\
forall off,off<232 ->off<>16 ->Yj u ev off=Yj s ev off.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Site E.
Ltac same_pricing_scan S st last:=injection S as<- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]].
- same_pricing_scan Scan s t.
- destruct p;try solve[same_pricing_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(YrO f)as[cost|]eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YxF s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(Ygeu s mid _ f _ ev cost Price M Fm Ev Bind)as(G&Keep).
destruct(IH rest mid last q consumed Next(YQ _ _ _ _ Call M)Fm(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))G)Ev)At Body)as(u&final&R&Tail&Exit&Gu&Cells).
exists u,final;split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End QbdQ.
Module QbdR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q69 Qnh Qpg QQ QaL QadY QaG Qak Qap Qau Qat Qah QG Qbu QaB QbU QEk.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qadu QU QT QaY Qbc QY Qbl QcY QhO Qcx Qk8 QaBN Qh7 Qce QN.
Local Opaque evaluate.
Import Q3H Qpj Qcx Qag Qcc QaB Qce QaF Qmt Qay Q9k.
Theorem Ygew {F}(s t:state 64 F)ev len delta rv:mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word len ->Ya s(strlit "expand_by")delta ->evaluate(Yda,s)=(Some(panSem.Return rv),t) ->Yj t ev 32=panSem.Word(len+delta)%w.
Proof.
intros M Fr Ev L D Run;rewrite expansion_split in Run.
assert(G:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(delta=n2w 0)then n2w 1 else n2w 0)))by(cbn[expand_quantity eval];rewrite D;reflexivity).
destruct(Y5B s t _(panLang.Return(panLang.Const(n2w 0)))expansion_decls rv eq_refl Run)as(w&Test&Path);rewrite G in Test;injection Test as<-.
destruct(bool_decide(delta=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst delta;rewrite(proj1 WORD_ADD_0).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Path.
apply Ypj in Path;subst t;exact L.
- change(evaluate(expansion_decls,s)=(Some(panSem.Return rv),t))in Path;unfold expansion_decls in Path.
destruct(returned_decl _ _ _ _ _ _ _ Path)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 len Ev(Ycg s ev 32 M Fr ltac:(lia)eq_refl)L)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cs:=st)in R3 end.
assert(CL:Ya cs(strlit "len")len)by(apply Yat;[discriminate|apply YaS]).
assert(CD:Ya cs(strlit "expand_by")delta)by(apply Yat;[discriminate|apply Yat;[discriminate|exact D]]).
change(eval cs(Y4Q "len" "expand_by")=Some v3)in R3;rewrite(Y2H _ _ _ _ _ CL CD)in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?st)=_=>set(entry:=st)in B3 end.
assert(New:Ya entry(strlit "nlen")(len+delta)%w)by apply YaS.
unfold capacity_body,YdH6 in B3.
destruct(YaD(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(v&Grow&Tail).
destruct(YaD(YFt clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(z&Clear&End).
destruct(YcO _ _ _ _ _ _ End)as(final&Put&Ret);apply Ypj in Ret;subst u3.
assert(NE:Ya z(strlit "nlen")(len+delta)%w).
{ unfold Ya;rewrite(YlD(strlit "nlen")(YFt clear_address expand_quantity)eq_refl v z None Clear Logic.I),(YlD(strlit "nlen")(If expansion_cond growth_arm panLang.Skip)eq_refl entry v None Grow Logic.I);exact New. }
pose proof(Yar(strlit "ev")Ymw(proj1 active_writer_table) ((If expansion_cond growth_arm panLang.Skip),entry) (proj1 M)eq_refl _ _ Grow)as Ev1.
pose proof(Yar(strlit "ev")Ymw(proj1 active_writer_table) (YFt clear_address expand_quantity,v) (eq_trans(evaluate_code_invariant _ _ _ _ Grow)(proj1 M))eq_refl _ _ Clear)as Ev2.
assert(Ez:YF z ev)by(exact(eq_trans Ev2(eq_trans Ev1 Ev))).
exact(proj1(proj2(YbK z final _(Var Local(strlit "nlen"))_(len+delta)%w(YdC z _ ev 32 Ez)NE Put))).
Qed.
End QbdR.
Module QbdS.
Import Qac QjF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import QbdJ Qadw QaB QaL Qak Qce QbdK QbdM Qa53 QhI Qajg QaMj Qabx Qf1 QAs QaN Qbk Ql8.
Import QbdP QU4 Qcf Qbp QJ QQo Qa2 QbU Qbt ProtectedGlobal QjO Q1p Qaa Qab Qcc Qag Qcx Qa5.
Import QbdQ QQQ QjI QbdR Qtw Qgw QadW Qh7 Qdr QyC Qa4.
Definition Yq9(p:prog 64):=match p with|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "extend_memory")
|_=>false end.
Definition Ygex:=[strlit "x";strlit "out_start";strlit "out_size"].
Definition Ygey op:=Y2D(after_access(Yi(YaA op))).
Definition Ygez op:=match prefix_target Yq9 Ygex(Ygey op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Lemma Ygf0 op:op=244 \/op=250 ->prefix_target Yq9 Ygex(Ygey op)=Some(Seq(discard "extend_memory"[Y17])(Ygez op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem Ygf1 {F} op(s t:state 64 F)rv fee delta:
(op=244 \/op=250) ->code s=Yh ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Ygey op,s)=(Some(panSem.Return rv),t) ->exists caller en closed next last result,reached(Ygey op)s(Seq(discard "extend_memory"[Y17])(Ygez op))caller/\
YA3 Ygex s caller/\reached(Ygey op)s Yda en/\
Ya en(strlit "expand_by")delta/\evaluate(Yda,en)=(Some(panSem.Return result),closed) /\
reached(Ygey op)s(Ygez op)next/\Yy next=Yy closed/\
locals next=locals caller/\ evaluate(Ygez op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\(exists finish,evaluate(before_mark Yq9(Ygey op),s)=(None,finish) /\Yy finish=Yy en).
Proof.
intros Op C Qu Run.
destruct(YgK _ _ _ _(Ygf0 op Op)_ _ _ _ _(reached_root _ s)Run)as(caller&endc&Path&At&Slots&Site).
destruct(YjU _ _ _ _ _ Path _ _ Site)as(z&Z&Exit);rewrite Run in Z;injection Z as<-.
destruct(YfJ _ _ _ _ _ Path)as(finish&Prefix&Data).
destruct(Yqx _ _ _ _ _ _ Site)as(vs&p&ls&rt&result&closed&Args&Look&Body&Rest).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[Y17]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[Y17]=Some vs)in Args;unfold Y17,Y8n in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Cc:code caller=Yh)by(now rewrite(Ylt _ _ _ _ At)).
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|exists finish;split;[exact Prefix|exact Data]]]]]].
Qed.
End QbdS.
Module QbdT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QbXv QOZ QIy QbbF QbYI QPD QSP QbXu Qx7 QyR QY QT Qot Qd2 Qcx QZ Qap QbU Qbp QbK Qgv QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab Q4s Qao QJ Qbu Qah Qby Qkx QN Qam Qau Q0H Qkh QbdS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Theorem Ygf2(e y:state 64 F)f0 r mark:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(mark=sender_site \/mark=Yq9) ->
(forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->YcF(before_mark Yb0(Yi f0))e Inv site f args) ->Inv e ->evaluate(before_mark mark(before_mark Yb0(Yi f0)),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Cut Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgZa o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgTa extra YpH r _ _ M _ _).
- destruct Kind as[->| ->];destruct Cut as[->| ->];vm_compute;reflexivity.
- intros f B;unfold YgTa in B;apply andb_true_iff in B as[B Ne].
unfold YNy,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros q f args Name Call x0 p0 ls0 rt0 rr last R0.
destruct(YgQ mark _ _ _ _ _ _ _ _(reached_root _ e)R0 Call)as(site&Full&Here).
assert(W:YcF(before_mark Yb0(Yi f0))e Inv site f args).
2:{ exact(W x0 p0 ls0 rt0 rr last Full). }
destruct Name as[Wr|Ext].
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&W)En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YGH(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(YgZY ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;congruence.
Qed.
End Prefix.
End QbdT.
Module QbdU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qbe QhN QbW4 QCV QOZ QSP QbXu QVc QyR QY QT Qot Qd2 Qcx QZ Qap QaG QbU Qbp QaF QbK Qgv Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab QbdS Qao QJ Qbu Qah Qby Qkx Qk7 QN QEh Qam Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition Ygf3 p:=before_mark Yq9(YdM p).
Definition Ygf4:=List.map strlit["warm_address";"calculate_delegation_cost";"ext_code_of"].
Definition Ygf5 f:=YHQ f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked") ||Ydx Ygf4 f.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Lemma Ygf6(x z:state 64 F)dst val r:Yvv[72;184]dst val=true ->YF x ev ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->Yj z ev 32=Yj x ev 32.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
unfold Yj;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run))).
intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\Yj x ev 32=Yj o ev 32).
Lemma Ygf7(e y:state 64 F)code r(extra:mlstring->bool):Yj9 YpH(effect_function(fun f=>Ygf5 f||extra f)5)code=true ->mapped e ->
(forall site f args,(Ydx Ygf4 f=true \/extra f=true) ->YN site f args ->YcF code e Inv site f args) ->Inv e ->evaluate(code,e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Check M Writers Ie Run Flow.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yln x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YVx o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypo;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact W. }
refine(YAp _ e Inv T0 _(Yo1 _ _ Inv T0(fun f=>Ygf5 f||extra f)_ M 5)M YpH _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:(f=strlit "stack_pop" \/f=strlit "charge_gas") ->Yj z ev 32=Yj o ev 32).
{ intros[->| ->];rewrite<-W.
- pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YFi Look)as ->.
exact(Y3S(set_locals ls(dec_clock x))z ev r0 Mx Fr Ev Body Fl 32(or_intror(or_introl eq_refl))).
- exact(YGI x z(strlit "charge_gas")args p ls rt ev r0 ltac:(vm_compute;reflexivity)Mx Ev Enter Body 32(or_intror(or_introl eq_refl))). }
apply orb_true_iff in B as[B|Ex].
2:{ exact(Writers site f args(or_intror Ex)Here x p ls rt r0 z At Full Enter Body Fl). }
unfold Ygf5 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;tauto].
*exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;tauto].
*exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ rewrite<-W;unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNt o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At(Ix&W0)Body Fl;destruct q;try discriminate Sp.
split.
2:{ rewrite<-W0.
exact(Ygf6 x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfyz x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Lemma length_step(e y:state 64 F)f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydx Ygf4 f=true ->YN site f args ->YcF(Ygf3(Yi f0))e Inv site f args) ->Inv e ->evaluate(Ygf3(Yi f0),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Writers.
refine(Ygf7 e y _ r(fun _=>false)_ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros site f args[W|E];[exact(Writers site f args W)|discriminate].
Qed.
End Prefix.
End QbdU.
Module QbdV.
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
Import Qdr Qa2S QY QT QU Qgd Qak QaF Qpj QdU Qhm Qs0 Qaw Qsp QrX Qah QN QaY Qa53 Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Theorem Ygf8 {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yh ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YaTF tail,s)=(Some(panSem.Return rv),t) ->fee<>YjG/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Budget Q Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Add&Tail&End).
cbn[extra.OPT_MMAP eval YH8]in Args;rewrite Q in Args.
destruct(FLOOKUP(locals s)(strlit "access_cost"))as[[[a]| |]|]in Args;destruct(FLOOKUP(locals s)(strlit "transfer_cost"))as[[[b]| |]|]in Args;try discriminate Args.
change(Some[ValWord(a+(b+n2w 0))%w;ValWord fee]=Some vs)in Args.
set(access:=(a+(b+n2w 0))%w)in*;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(YaL3 entry mid access v eq_refl Add)as(need& -> &_).
pose proof(@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yi guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Tail)as(args&sub&lx&rt&ret&paid&Arg&Lookup&Pay&Rest).
cbn[YH8 extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as<-.
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,YaTE in Lookup;injection Lookup as<- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(Yadc _ _ _ Pay)as(e&before&Active&Read&Old).
assert(Eu:YF pay ev)by(unfold YF;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YF in Eu;rewrite Eu in Active;injection Active as<-.
unfold Yj in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as<-.
destruct(Y05 pay paid ev gas need ret Eu eq_refl Read Pay)as(after&Cell&Debit).
assert(NZ:ValWord need<>ValWord YjG)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(Y70 entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum&Eq&Total);injection Eq as<-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|lia].
Qed.
Definition Ygf9:=If(Cmp Equal(YH8 "vz") (panLang.Const(n2w 0)))
(Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip.
Definition YZ4(cc:bool)tail:=Dec(strlit "access_cost")One(panLang.Const(n2w 100)) (Seq Yao5(if cc then DecCall(strlit "vz")One(strlit "u256_is_zero") [YH8 "value"] (YaTG tail)else YaTG tail)).
Lemma YgfA {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yh ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YaTG tail,s)=(Some(panSem.Return rv),t) ->fee<>YjG/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in*.
destruct(Ydv _ _ _ _ _(Qhm.YMo(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Ygf9 eq_refl)Run)as(after&Step&Next).
assert(Data:=@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Ygf9 eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(YlD(strlit "x")Ygf9 eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
exact(Ygf8 after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
Lemma YgfB {F} cc(s t:state 64 F)ev gas fee delta tail rv:code s=Yh ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YZ4 cc tail,s)=(Some(panSem.Return rv),t) ->fee<>YjG/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
destruct(Ydv _ _ _ _ _(Qhm.YMo(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yao5 eq_refl)Run)as(after&Step&Next).
assert(Data:=@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yao5 eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(YlD(strlit "x")Yao5 eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
destruct cc.
- destruct(Ybb _ _ _ _ _ _ _ _ Next)as(vs&pc&ls&sh&v&mid&fin&Args&L&Body&Tail&End).
assert(Fn:FLOOKUP Yh(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Ca,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yi guestFn_u256_is_zero)eq_refl st mid _ Ca Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
refine(YgfA u fin ev gas fee delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Body)Ca)_ _ Small _ Tail).
+unfold YF;rewrite(f_equal snd D:globals u=globals after);exact Ea.
+unfold Yj;rewrite(f_equal fst D:memory u=memory after);exact Ga.
+unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Xa.
- exact(YgfA after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
End QbdV.
Module QbdW.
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
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&checked_sequence_spine b|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f&&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F)goal,code s=Yh ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(Yfi _ _ _ _ C Edge)as Cu;cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
Open Scope N_scope.
Import ListNotations.
Definition expansion_bad:=Eval vm_compute in grow_bad Yq9[]20.
Definition YgfC f:=negb(Ydx expansion_bad f).
Example expansion_closed:forallb(YaG Yq9 YgfC)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_path_checked op:(op=244 \/op=250) ->checked_sequence_spine Yq9 YgfC(Yi(YaA op))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Fixpoint expansion_first(p:prog 64):bool:=if Yhd p then false else
if Yq9 p then true else
match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_first b|_=>false end.
Lemma YgfD p:expansion_first p=true ->before_mark Yq9(YdM p)=before_mark Yq9 p.
Proof.
unfold YdM.
induction p;cbn[expansion_first before_mark Yhd Yq9];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark Yq9];try(intro H;now rewrite IHp2).
destruct(bool_decide _);[reflexivity|intro H;now rewrite IHp2].
- destruct(bool_decide _);[discriminate|cbn[before_mark Yq9];intro H;now rewrite IHp].
Qed.
Lemma YgfE {F} op(h site:state 64 F)q:
(op=244 \/op=250) ->code h=Yh ->reached(Yi(YaA op))h q site ->Yq9 q=true ->exists z,evaluate(before_mark Yq9(YdM(Yi(YaA op))),h)=(None,z) /\
Yy z=Yy site.
Proof.
intros Op C R Mark.
pose proof(sequence_spine_path _ _ expansion_closed _(expansion_path_checked op Op)h site q C R Mark)as Path.
rewrite YgfD;[exact(YfJ _ _ _ _ _ Path)|destruct Op as[->| ->];reflexivity].
Qed.
Lemma YgfF {F} op(h site paid finish en:state 64 F)q:
(op=244 \/op=250) ->code h=Yh ->reached(Yi(YaA op))h(Ygey op)paid ->reached(Ygey op)paid q site ->Yq9 q=true ->evaluate(before_mark Yq9(Ygey op),paid)=(None,finish) ->Yy finish=Yy en ->exists z,evaluate(before_mark Yq9(YdM(Yi(YaA op))),h)=(None,z) /\
Yy z=Yy en.
Proof.
intros Op C R At Mark Run Data.
assert(Check:checked_sequence_spine Yq9 YgfC(Ygey op)=true)by(destruct Op as[->| ->];reflexivity).
pose proof(sequence_spine_path _ _ expansion_closed _ Check paid site q(eq_trans(Ylt _ _ _ _ R)C)At Mark)as Path.
destruct(YfJ _ _ _ _ _ Path)as(z&Body&Eq).
rewrite Run in Body;injection Body as<-.
destruct(YgfE op h site q Op C(Yn _ _ _ _ _ _ R At)Mark)as(t&E&D).
exists t;exact(conj E(eq_trans D(eq_trans(eq_sym Eq)Data))).
Qed.
End QbdW.
Module QbdX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbdV QbdW Qcf Qdr QjF QyC QT QU Qh7 Qbp Qf1 Qtw QaZ QaN QbdS QaeB QJ Qac Qah Qa4 QN Qa53.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yh evaluate.
Local Opaque YSb.
Definition YgfG op:=YZ4(op=?242) (after_access(Yi(YaA op))).
Definition Y4T op:=match prefix_target Yq9 Ygex(YgfG op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Lemma YgfH op:op=241 \/op=242 ->prefix_target Yq9 Ygex(YgfG op)=Some(Seq(discard "extend_memory"[Y17])(Y4T op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem YgfI {F} op(s t:state 64 F)rv fee delta:
(op=241 \/op=242) ->code s=Yh ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YgfG op,s)=(Some(panSem.Return rv),t) ->exists caller en closed next last result,reached(YgfG op)s(Seq(discard "extend_memory"[Y17])(Y4T op))caller/\
YA3 Ygex s caller/\reached(YgfG op)s Yda en/\
Ya en(strlit "expand_by")delta/\evaluate(Yda,en)=(Some(panSem.Return result),closed) /\
reached(YgfG op)s(Y4T op)next/\Yy next=Yy closed/\
locals next=locals caller/\ evaluate(Y4T op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\Yy caller=Yy en.
Proof.
intros Op C Qu Run.
destruct(YgK _ _ _ _(YgfH op Op)_ _ _ _ _(reached_root _ s)Run)as(caller&endc&Path&At&Slots&Site).
destruct(YjU _ _ _ _ _ Path _ _ Site)as(z&Z&Exit);rewrite Run in Z;injection Z as<-.
destruct(Yqx _ _ _ _ _ _ Site)as(vs&p&ls&rt&result&closed&Args&Look&Body&Rest).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[Y17]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[Y17]=Some vs)in Args;unfold Y17,Y8n in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Cc:code caller=Yh)by(now rewrite(Ylt _ _ _ _ At)).
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|reflexivity]]]]].
Qed.
Lemma YgfJ {F} op(h site:state 64 F)q:
(op=241 \/op=242) ->code h=Yh ->reached(Yi(YaA op))h q site ->Yq9 q=true ->exists z,evaluate(before_mark Yq9(Yi(YaA op)),h)=(None,z) /\
Yy z=Yy site.
Proof.
intros Op C R Mark.
assert(Check:checked_sequence_spine Yq9 YgfC(Yi(YaA op))=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
exact(YfJ _ _ _ _ _(sequence_spine_path _ _ expansion_closed _ Check h site q C R Mark)).
Qed.
End QbdX.
Module QbdY.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbe Qxo QbdU QPD QbdX Qcf Q8h Qx7 QY QT Qap Qak Qbp QaF Qf1 QaN Qao QJ Qa4 Qaa QN.
Local Opaque evaluate Yh guestAst.
Open Scope N_scope.
Import ListNotations.
Fixpoint YgfK(p:prog 64):bool:=negb(Yb0 p) && (sender_site p||match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>YgfK q|_=>false end).
Lemma YgfL {F} target(x:state 64 F)p h:caller_path sender_site target x p h ->YgfK p=true ->caller_path sender_site(before_mark Yb0 target)x(before_mark Yb0 p)h.
Proof.
intros Path;induction Path.
- intro;destruct target;try discriminate H;apply at_mark;exact H.
- cbn[YgfK];intro A;eapply after_dec;[reflexivity|exact H0|exact H1|apply IHPath;exact A].
- cbn[YgfK];rewrite H;intro A;apply andb_true_iff in A as[B A];apply negb_true_iff in B.
cbn[before_mark];rewrite B;eapply after_seq;[reflexivity|exact H0|apply IHPath;exact A].
- cbn[YgfK];rewrite H;intro A;eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|apply IHPath;exact A].
Qed.
Definition sender_binding op:=match Y4T op with|Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Definition sender_args op:=match sender_binding op with|DecCall _ _ _ args _=>args|_=>[]end.
Definition sender_body op:=match sender_binding op with|DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YgfM:=panLang.Store(Yfs(strlit "ev")72)(panLang.Const(n2w 0)).
Lemma YgfN op:(op=241 \/op=242) ->Y4T op=Dec(strlit "reservoir")One(Ya9(strlit "ev")72)
(Seq YgfM(sender_binding op)) /\
sender_binding op=DecCall(strlit "sender")One(strlit "get_account")(sender_args op)(sender_body op) /\
arithmetic_read_only(arithmetic_reader 12)(before_mark Yb0(sender_body op))=true/\
checked_binding_spine sender_site YgTY(Yi(YaA op))=true/\
YgfK(Yi(YaA op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Lemma YgfO {F} target(u x:state 64 F)args q:caller_path Yb0 target u(DecCall(strlit "sender")One(strlit "get_account")args q)x ->exists b ls rt v z,QJ.entry_call x(strlit "get_account")args b ls rt/\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\
caller_path Yb0 target u q(set_var(strlit "sender")v(set_locals(locals x)z)).
Proof. intros P;inversion P;subst;[discriminate|do 5 eexists;split;[eassumption|split;eassumption]]. Qed.
Lemma YgfP {F} target(u next:state 64 F)q ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev ->YF next ev ->caller_path Yb0 target u(Dec(strlit "reservoir")One(Ya9(strlit "ev")72)(Seq YgfM q))next ->exists x,reached(Dec(strlit "reservoir")One(Ya9(strlit "ev")72)(Seq YgfM q))next q x/\
caller_path Yb0 target u q x/\Yj x ev 32=Yj next ev 32.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YgfM,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];exact(Ygf6 ev rec Fr Gap st last(Yfs(strlit "ev")72) (panLang.Const(n2w 0))None eq_refl Ev E Logic.I)end.
Qed.
Definition YgfQ {F} op(h:state 64 F)ev:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeC op)h ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Yj z ev 32=Yj x ev 32.
Lemma YgfR {F} op(h next u:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->code h=Yh ->YH ev ->w2n rec+104<=w2n ev ->YgfQ op h ev ->reached(Yi(YaA op))h(Y4T op)next ->YF next ev ->caller_path Yb0 target u(Y4T op)next ->Yj u ev 32=Yj next ev 32.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(YgfN op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(YgfP _ _ _ _ _ _ Fr Gap Ev Path)as(x&Site&Tail&Len).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YgfL _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YgfO _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run)as Same.
destruct(YfJ _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(Ylt _ _ _ _ At)C)).
pose proof(Ydq _(YbV 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
rewrite<-Len,<-Same;unfold Yj;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QbdY.
Module QbdZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbp Qx7 QbdS.
Open Scope N_scope.
Fixpoint expansion_before_funds(p:prog 64):bool:=if Yb0 p then false else
if Yq9 p then true else
match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_before_funds b|_=>false end.
Lemma YgfS p:expansion_before_funds p=true ->before_mark Yq9(before_mark Yb0 p)=before_mark Yq9 p.
Proof.
induction p;cbn[expansion_before_funds before_mark Yb0 Yq9];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark Yq9];try(intro H;now rewrite IHp2).
all:repeat match goal with|- context[if ?b then _ else _] =>destruct b;cbn[before_mark Yq9];try discriminate end;first[reflexivity|intro H;now rewrite IHp2].
- intro H;now rewrite IHp.
Qed.
End QbdZ.
Module Qbda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QbXv QOZ QIy QbbF QbYI QPD QSP QbXu Qx7 QyR QY QT Qot Qd2 Qcx QZ Qap QbU Qbp QbK Qgv QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab Q4s Qao QJ Qbu Qah Qby Qkx QN Qam Qau QbdU Q0H Qkh Qa5 QbdS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\Yj x ev 32=Yj o ev 32).
Lemma YgfT(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydx Ygf4 f=true \/f=strlit "is_account_alive") ->YN site f args ->YcF(before_mark Yb0(Yi f0))e Inv site f args) ->Inv e ->evaluate(before_mark Yq9(before_mark Yb0(Yi f0)),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Writers.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yln x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YVx o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypo;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact W. }
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")||bool_decide(f=strlit "u256_is_zero")).
refine(Ygf7 o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ r extra _ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros q f args Name Call x p ls rt r0 z At Full En Body Flow.
destruct(YgQ Yq9 _ _ _ _ _ _ _ _(reached_root _ e)At Call)as(site&R&Here).
destruct Name as[Wr|Ext].
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z R Full En Body Flow).
+unfold extra in Ext;rewrite !orb_true_iff in Ext;destruct Ext as[[A|C]|Z].
*apply bool_decide_spec in A;exact(Writers site f args(or_intror A)Here x p ls rt r0 z R Full En Body Flow).
*apply bool_decide_spec in C;subst f;destruct Full as(Ix&W);split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z R Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YGH(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
rewrite<-W;unfold Yj;apply Keep;intros j J Eq.
apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
*apply bool_decide_spec in Z;subst f.
exact(reader_invocation _ e Inv(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)T0 M site args Here x p ls rt r0 z R Full En Body Flow).
Qed.
End Prefix.
End Qbda.
Module Qbdb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qxo QbbE QbcP QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QIy Q37 QNO QbXz QbY0 QTS QSP Qyq Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa QN QG QAs Qam QbRO Qau Qa5 QbdT QbdY QPD Qkg Qcf Qbg Qbu QjI QbdZ QaU QZ QbdU Qbda QbdS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgfU input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb0(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->Yyi s ev msg bs ->(Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec) /\YgfQ op h ev/\
(forall z,evaluate(before_mark Yq9(Yi f0),h)=(None,z) ->YF z ev/\Yj z ev 32=Yj h ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygcc s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>Ygcd input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap)as Lookup.
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygc9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->forall x p ls rt v z,reached(before_mark Yb0(Yi f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->Live ev rec a z/\record_words x z rec/\(f<>strlit "extend_memory" ->Yj z ev 32=Yj x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
enough(Live ev rec a z/\record_words x z rec/\Yj z ev 32=Yj x ev 32)as(J0&J1&J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymj in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb0(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\Yj z' ev 32=Yj y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
exact(conj Lz(conj W Len)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgTO op h x site args Op Mh Visit Here _).
destruct(wmark(YgV op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgTN op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|exact(conj(YRr x z ev rec(proj1(proj2 Wa))Gap High)(High _ High32))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb0(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y13 en z val(fun y=>Live ev rec a y/\record_words x y rec/\Yj y ev 32=Yj x ev 32)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Len);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split;[intros i I|];unfold Yj;rewrite(f_equal fst E:memory y=memory u);[exact(Ru i I)|exact Len].
*intros u y Fresh(Lu&Ru&Len);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
split;[|exact(eq_trans(Hi _ High32)Len)];exact(Yqt x u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp). }
assert(Writers:forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->YcF(before_mark Yb0(Yi f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz&W&_).
exact(conj Lz(Yqt s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split.
- exact(YgZb s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h pre f0 r Kind Mh Writers InitH Run Flow).
- split.
2:{ intros z Exec.
assert(Cut:before_mark Yq9(before_mark Yb0(Yi f0))=before_mark Yq9(Yi f0))by(apply YgfS;destruct Kind as[->| ->];vm_compute;reflexivity).
rewrite<-Cut in Exec.
assert(Init32:Yj h ev 32=Yj s ev 32)by(unfold Yj;now rewrite(f_equal memory H:memory h=memory s)).
rewrite Init32.
unshelve epose proof(YgfT s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h z f0 None Kind Mh _(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz&Len).
- intros site f args Name Here x p ls rt v y At(I0&Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\
(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ymj in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|];
(split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne&Ng&F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v y At I0 Enter Body Good)as(Ly&_&L).
exact(conj Ly(eq_trans(L Ne)Lx)).
- exact(conj(proj1(proj1(proj1(proj2(proj1(proj1 Iz))))))Len). }
intros site x args p ls rt val z Path Mark Here Enter Body.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfJ _ _ _ _ _ Path)as(y&Exec&Eq).
destruct(Ygf2 s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h y f0 None sender_site
Kind Mh(or_introl eq_refl)Writers InitH Exec Logic.I)as(Iy&_).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YQ _ _ _ _ Exec Mh))))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy)as Ix.
exact(proj2(proj2(Accounts Cls Cell site _ args x p ls rt val z(or_introl eq_refl)Here At Ix Enter Body(fun _=>Mark)))).
Qed.
End Loss.
End Qbdb.
Module Qbdc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe Qd0 QDf QY QT QU Q2Q QOn QJc QEe QaC Qeq QJ Qac Qah QN Ql3 Q7E Qo5 Qe3 QnY Qbd6.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YgfV {F} root(start s t:state 64 F)key name tail a b c d:code s=Yh ->reached root start(DecCall key One(strlit "sat_word")[Var Local name]tail)s ->FLOOKUP(locals s)name=Some(Yi2 a b c d) ->evaluate(DecCall key One(strlit "sat_word")[Var Local name]tail,s)=(None,t) ->exists en last,reached root start tail en/\Yy en=Yy s/\
code en=Yh/\evaluate(tail,en)=(None,last) /\
t=YcQ s last key/\locals en=locals s|+ (key,ValWord(Yhk a b c d)).
Proof.
intros C At V Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]u]eqn:H8;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(tail,_))as[r last]eqn:Rq;injection Run as<- <-.
do 2 eexists;split;[eapply reached_child;[exact At|eapply continuation_run;[exists vs;exact(conj Args(conj L Tick))|exact H8|exact S|exact T]]|].
cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "sat_word")=Some([(strlit "v",Yg7)],(Yi guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of H8 with evaluate(_,?st)=_=>pose proof(YdIx st u a b c d _ eq_refl H8)as Result;pose proof(@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yi guestFn_sat_word)ltac:(vm_compute;reflexivity)st u _ C H8)as Data end.
refine(conj Data(conj(eq_trans(evaluate_code_invariant _ _ _ _ H8)C)(conj Rq(conj eq_refl _)))).
cbn[set_var set_locals locals];now rewrite Result.
Qed.
Lemma YgfW {F} pay(s:state 64 F)vs pc ls rt off size:
(pay=cc_pay \/pay=Yu1) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->extra.OPT_MMAP(eval s)(call_args(dc_q(dc_q(dc_q(dc_q pay)))))=Some vs ->lookup_code Yh(strlit "generic_call")vs=Some(pc,(ls,rt)) ->pc=Yi guestFn_generic_call/\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YdFX;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YdFX;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFW in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
injection Look as<- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
Lemma YgfX {F} pay root(start u m:state 64 F)ev a b c d i j k l:
(pay=cc_pay \/pay=Yu1) ->code u=Yh ->reached root start pay u ->evaluate(pay,u)=(None,m) ->FLOOKUP(locals u)(strlit "out_start")=Some(Yi2 a b c d) ->FLOOKUP(locals u)(strlit "out_size")=Some(Yi2 i j k l) ->
(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n(theWord(Yj u ev 32))) ->exists en flag mid,reached root start(Yi guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEx u en/\YgeD en ev.
Proof.
intros Pay C R Run O Z Fits.
assert(Sh:Yg0Q pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yg0P _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yg0P _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
assert(S3:dc_q(dc_q pay)=DecCall(strlit "os")One(strlit "sat_word")[Var Local(strlit "out_start")](dc_q(dc_q(dc_q pay))))by(destruct Pay as[->| ->];reflexivity).
assert(S4:dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")One(strlit "sat_word")[Var Local(strlit "out_size")](dc_q(dc_q(dc_q(dc_q pay)))))by(destruct Pay as[->| ->];reflexivity).
rewrite S3 in R2,Run2.
destruct(YgfV _ _ _ _ _ _ _ a b c d C2 R2 ltac:(rewrite Slots2,Slots1 by discriminate;exact O)Run2)as(e3&l3&R3&M3&C3&Run3& -> &L3).
rewrite S4 in R3,Run3.
destruct(YgfV _ _ _ _ _ _ _ i j k l C3 R3 ltac:(rewrite L3,FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Z)Run3)as(e4&l4&R4&M4&C4&Run4& -> &L4).
rewrite E5 in R4,Run4.
destruct(Ydio _ _ _ e4 l4 Run4)as(p&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&Args&Look&_);rewrite C4 in Look.
assert(Os:Ya e4(strlit "os")(Yhk a b c d))by(unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;reflexivity).
assert(Oz:Ya e4(strlit "osz")(Yhk i j k l))by(unfold Ya;rewrite L4,FLOOKUP_UPDATE;reflexivity).
destruct(YgfW pay e4 vs p ls rt _ _ Pay Os Oz Args Look)as(-> &Off&Size).
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy e4=Yy u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YTF \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yg0N _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite L4,L3,!FLOOKUP_UPDATE in LocalTo;rewrite Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Mm. }
eexists _,_;refine(conj Off(conj Size _)).
rewrite M3,M2,M1 in M4.
change(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n(theWord(Yj e4 ev 32))).
unfold Yj;rewrite(f_equal fst M4:memory e4=memory u);exact Fits.
}
rewrite !YfZO by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
Definition YgfY {F}(u:state 64 F)ev:Prop:=exists a b c d i j k l,FLOOKUP(locals u)(strlit "out_start")=Some(Yi2 a b c d) /\
FLOOKUP(locals u)(strlit "out_size")=Some(Yi2 i j k l) /\
(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n(theWord(Yj u ev 32))).
 
Lemma YgfZ {F} pay root(start u m:state 64 F)ev:
(pay=cc_pay \/pay=Yu1) ->code u=Yh ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yi guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEx u en/\
(YgfY u ev ->YgeD en ev).
Proof.
intros Pay C R Run;destruct(classic(YgfY u ev))as[(a&b&c&d&i&j&k&l&O&Z&Fits)|Bad].
- destruct(YgfX pay root start u m ev a b c d i j k l Pay C R Run O Z Fits)as(en&flag&mid&A&B&G&D&E&H&Fout).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun _=>Fout))))))).
- destruct(Yg0R pay root start u m Pay C R Run)as(en&flag&mid&A&B&G&D&E&H).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun X=>False_rect _(Bad X)))))))).
Qed.
End Qbdc.
Module Qbdd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbdV QnY QY QT Qajg Qabx Qap QaF QhI QbdK QaN QQ QaMj Qe3 Qaw QbdO QaeC QaeB Qadw QJ Qac Qah Qo5 QN QeD.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yh evaluate.
Local Opaque YSb.
Definition Ygfa cc key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2")
[Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")]
(DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](YZ4 cc tail)).
Theorem Ygfb {F} cc(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Ygfa cc key tail,s)=(Some(panSem.Return rv),t) ->exists a b c d i j k l fee delta(u last:state 64 F),FLOOKUP(locals s)(strlit "out_start")=Some(Yi2 a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(Yi2 i j k l) /\
reached(Ygfa cc key tail)s(YZ4 cc tail)u/\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(YZ4 cc tail,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YA3[strlit "out_start";strlit "out_size"]s u/\ Yy u=Yy s/\
w2n fee<=w2n gas/\w2n delta<274877906944/\
(QaeC.YTV(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Ygfa cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some([(strlit "s1",Yg7);(strlit "n1",Yg7);(strlit "s2",Yg7);(strlit "n2",Yg7)],(Y7p,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yg7)=shape_of ?v|- _=>destruct(YHi v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yg7)=shape_of ?v|- _=>destruct(YHi v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdHJ entry z value C Body)as(f&delta& -> &Limit).
pose proof(Ydf4 entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd8J st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yy u=Yy s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(YgfB cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YA3[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(QaeC.YTV(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(Ygeq entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(Ygek entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End Qbdd.
Module Qbde.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbdV Qbdd Qa2S QnY QY QT Qap QaF Qf1 Qhm QaN QQ QjI Qaw QiO Qab QaeC QaeB QJ Qac Qah Qa4 Qaa Qo5 QN QQQ QbdQ QaY Qa53 QhO QAs QeD Qay.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yh evaluate.
Local Opaque YSb.
Definition Ygfc:=match Yoy 241 with|Dec _ _ _(DecCall _ _ _ _(Seq guard _))=>guard|_=>panLang.Skip end.
Definition Ygfd:=match Yoy 242 with|Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition paid_quote op:=Ygfa(op=?242) (YgV op)
(after_access(Yi(YaA op))).
Definition Ygfe op:=if(op=?242)then Dec(strlit "to")One Ygfd(paid_quote op)else DecCall(strlit "vz")One(strlit "u256_is_zero")[YH8 "value"]
(Seq Ygfc(paid_quote op)).
Example paid_quote_scan op:op=241 \/op=242 ->scan_message_operands 8(Yi(YaA op))=
(Dec(strlit "msg")One(Ygp 112)(Ygfe op),7).
Proof. intros[->| ->];reflexivity. Qed.
Lemma Ygff {F} op root(start s t:state 64 F)rv:code s=Yh ->reached root start(Ygfe op)s ->evaluate(Ygfe op,s)=(Some(panSem.Return rv),t) ->exists u last,reached root start(paid_quote op)u/\
evaluate(paid_quote op,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\Yy u=Yy s.
Proof.
intros C At Run;unfold Ygfe in At,Run;destruct(op=?242).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&Body& ->).
destruct(QiO.YRn _ _ _ Read)as([w] & ->).
exists(set_var(strlit "to")(ValWord w)s),z.
exact(conj(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Read eq_refl))(conj Body(conj eq_refl eq_refl))).
- destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Body&Tail&End).
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mid At Run Args L Body)as Guard.
assert(Fn:FLOOKUP Yh(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yi guestFn_u256_is_zero)eq_refl st mid _ C Body)as D end.
destruct(Ydv _ _ _ _ _(Qhm.YMo(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Ygfc eq_refl)Tail)as(u&Step&Next).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ Guard(seq_right_run _ _ _ _ Step))(conj Next(conj _ _))).
+rewrite End;reflexivity.
+exact(eq_trans(@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Ygfc eq_refl(set_var(strlit "vz")v(set_locals(locals s)mid))u _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Step)D).
Qed.
Theorem Ygfg {F} op(s t:state 64 F)ev gas cur rv:
(op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yi(YaA op),s)=(Some(panSem.Return rv),t) ->let prog:=Yi(YaA op)in let tail:=after_access prog in
exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,reached prog s(paid_quote op)at_quote/\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(Yi2 a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(Yi2 i j k l) /\
reached prog s(YZ4(op=?242)tail)at_payment/\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(YZ4(op=?242)tail,at_payment)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YA3[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yj at_payment ev 32=panSem.Word cur/\
w2n fee<=w2n gas/\w2n delta<274877906944/\
(QaeC.YTV(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Ygev 8 prog prog s s t ev rv _ 7(paid_quote_scan op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(QiO.YRn _ _ _ Read)as([w] & ->).
set(msgst:=set_var(strlit "msg")(ValWord w)v)in*.
assert(Entry:reached prog s(Ygfe op)msgst)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
destruct(Ygff op prog s msgst z rv(eq_trans(Ylt _ _ _ _ Entry)(proj1 M))Entry Exec)as(u&fin&At&QuoteRun&Close&U).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals v),Globals;exact Ev).
assert(Keep:forall i,List.In i[32;64] ->Yj u ev i=Yj s ev i).
{ intros i[<-|[<-|[]]];unfold Yj;rewrite(f_equal fst U:memory u=memory v);apply Cells;lia. }
destruct(Ygfb(op=?242)u fin ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al QuoteRun)as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yj paid ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yl t=Yl last)by(rewrite Eouter,DeclEnd;exact(eq_trans Close Equote)).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(Yn _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End Qbde.
Module Qbdf.
Import Qac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import QbdJ Qadw QaB QaL Qak Qce QbdK QbdM Qa53 QhI Qajg QaMj Qabx Qf1 QAs QaN Qbk Ql8.
Import QbdP QU4 Qcf Qbp QJ QQo Qa2 QbU Qbt ProtectedGlobal QjO Q1p Qaa Qab Qcc Qag Qcx Qa5.
Import QbdQ QQQ QjI.
Definition Ygfh op:=Dec(strlit "msg")One(Ygp 112)
(Yger(YgV op)(after_access(Yi(YaA op)))).
Example scanned_to_quote op:op=244 \/op=250 ->scan_message_operands 8(Yi(YaA op))=(Ygfh op,6).
Proof. intros[->| ->];reflexivity. Qed.
Theorem Ygfi {F} op(s t:state 64 F)ev gas cur rv:
(op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yi(YaA op),s)=(Some(panSem.Return rv),t) ->let prog:=Yi(YaA op)in let tail:=after_access prog in
exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,reached prog s(Yger(YgV op)tail)at_quote/\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(Yi2 a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(Yi2 i j k l) /\
reached prog s(Y2D tail)at_payment/\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y2D tail,at_payment)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YA3[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yj at_payment ev 32=panSem.Word cur/\
w2n fee+100<=w2n gas/\w2n delta<274877906944/\
(QaeC.YTV(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Ygev 8 prog prog s s t ev rv(Ygfh op)6(scanned_to_quote op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(QiO.YRn _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in*.
assert(At:reached prog s(Yger(YgV op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:YF u ev)by(unfold YF;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i[32;64] ->Yj u ev i=Yj s ev i)by(intros i[<-|[<-|[]]];apply Cells;lia).
destruct(Yget u z ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al Exec)as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yj paid ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yl t=Yl last)by(rewrite Eouter,DeclEnd;exact Equote).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(Yn _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End Qbdf.
Module Qbdg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import QbdJ Qadw QaB QaL Qak Qce QbdK QbdM Qa53 QhI Qajg QaMj Qabx Qf1 QAs QaN Qbk Ql8.
Import QbdP QU4 Qcf Qbp QJ QQo Qa2 QbU Qbt ProtectedGlobal QjO Q1p Qaa Qab Qcc Qag Qcx Qa5.
Import QbdQ QQQ QjI Qbdf QbdR Qtw Qgw QadW Qh7 Qdr QyC Qa4 QbdS QOn QNj Qk7 QE0 Qbe Qih QaG Qaf Qaw QDU QcD Qao Qam.
Definition price_prefix op:=before_mark Yq9(Ygey op).
Definition price_leaf(p:prog 64):=arithmetic_read_only(fun _=>false)p||match p with Store a e=>Yvv[184]a e|_=>false end.
Definition length_at {F}(s:state 64 F)ev cur:=YF s ev/\Yj s ev 32=panSem.Word cur.
Lemma Ygfj {F}(s t:state 64 F)ev cur:Yy t=Yy s ->length_at s ev cur ->length_at t ev cur.
Proof. unfold length_at,YF,Yj;intros E;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);auto. Qed.
End Qbdg.
Module Qbdh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy Qbde QbdX QnY QY QT Qag Qh7 Qcc Qap Qbp QaF Qf1 QbK QQ Qab QbdS Qbdg QJ Qac Qby QbdR Qa4 Qaa Qo5 QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Lemma Ygfk {F} op(s t:state 64 F)ev rv:
(op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yad s ev ->Y8 s ->Yd9 s ->evaluate(Yi(YaA op),s)=(Some(panSem.Return rv),t) ->
(forall z,evaluate(before_mark Yq9(Yi(YaA op)),s)=(None,z) ->YF z ev/\Yj z ev 32=Yj s ev 32) ->exists next last a b c d i j k l,reached(Yi(YaA op))s(Y4T op)next/\
evaluate(Y4T op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\YF next ev/\
FLOOKUP(locals next)(strlit "out_start")=Some(Yi2 a b c d) /\
FLOOKUP(locals next)(strlit "out_size")=Some(Yi2 i j k l) /\
(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n(theWord(Yj next ev 32))).
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch.
destruct(YuL s ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
set(cur:=Yaa(memory s)ev 32)in*.
set(gas:=Yaa(memory s)ev 64)in*.
destruct(Ygfg op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(YgfI op paid endc rv fee delta Op(eq_trans(Ylt _ _ _ _ Pay)(proj1 M))X Body)as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&Snapshot).
pose proof(Yn _ _ _ _ _ _ Pay Visit)as Reach.
destruct(YgfJ op s site _ Op(proj1 M) (Yn _ _ _ _ _ _ Pay Site)eq_refl)as(z&Cut&Before).
pose proof(eq_trans Before Snapshot)as View.
destruct(Watch z Cut)as(A&Cell).
destruct(Ygfj z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active&L).
assert(Length:Yj next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ygew en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YF next ev).
{ unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yar _ _(proj1 active_writer_table)(Yda,en) (eq_trans(Ylt _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(Yi2 a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(Yi2 i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(Yn _ _ _ _ _ _ Pay After)as Later.
exists next,last,a,b,c,d,i,j,k,l.
refine(conj Later(conj Tail(conj(eq_trans OuterExit InnerExit)(conj Enext(conj O0(conj Z0 _)))))).
rewrite Length;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qbdh.
Module Qbdi.
Import string.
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
Import QbdW QbdX Qbdc Qx7 Qaw4 QnY QaF Qo5 Qac.
Import Qbdh QQ Qap QbK Qau BBCopy QY.
Open Scope N_scope.
Import ListNotations.
Definition Ygfl:=Eval vm_compute in grow_bad Yb0[]20.
Definition Ygfm f:=negb(Ydx Ygfl f).
Example funds_closed:forallb(YaG Yb0 Ygfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygfn {F} mark keys p target q(s u:state 64 F):caller_path mark q u p s ->prefix_target mark keys p=Some target ->q=target.
Proof.
intros Path;induction Path.
{ destruct q;cbn[prefix_target];rewrite H;congruence. }
all:cbn[prefix_target];rewrite H.
all:match goal with|-context[if ?c then _ else _]=>destruct c;try discriminate;auto end.
Qed.
Lemma Ygfo {F} op(h next last u:state 64 F)target rv:
(op=241 \/op=242) ->code h=Yh ->reached(Yi(YaA op))h(Y4T op)next ->evaluate(Y4T op,next)=(Some(panSem.Return rv),last) ->caller_path Yb0 target u(Yi(YaA op))h ->YA3[strlit "out_start";strlit "out_size"]next u/\
caller_path Yb0 target u(Y4T op)next.
Proof.
intros Op C R Run Path.
set(keys:=[strlit "out_start";strlit "out_size"]).
assert(Check:checked_sequence_spine Yb0 Ygfm(Yi(YaA op))=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Cut:exists q,prefix_target Yb0[] (Yi(YaA op))=Some q/\
prefix_target Yb0 keys(Y4T op)=Some q)by(destruct Op as[->| ->];eexists;split;reflexivity).
destruct Cut as(q&A&B).
pose proof(Ygfn _ _ _ _ _ _ _ Path A)as ->.
destruct(YgK _ _ _ _ B _ _ _ _ _ R Run)as(x&z&P&At&Slots&E).
assert(Mark:Yb0 q=true)by(clear - P;induction P;auto).
pose proof(sequence_spine_path _ _ funds_closed _ Check h x q C At Mark)as P0.
rewrite(YY6 _ _ _ _ _ _ Path P0);auto.
Qed.
Lemma Ygfp {F} op(s t u:state 64 F)ev rv target:
(op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yad s ev ->Y8 s ->Yd9 s ->evaluate(Yi(YaA op),s)=(Some(panSem.Return rv),t) ->
(forall z,evaluate(before_mark Yq9(Yi(YaA op)),s)=(None,z) ->YF z ev/\Yj z ev 32=Yj s ev 32) ->caller_path Yb0 target u(Yi(YaA op))s ->
(forall next,reached(Yi(YaA op))s(Y4T op)next ->YF next ev ->caller_path Yb0 target u(Y4T op)next ->Yj u ev 32=Yj next ev 32) ->YgfY u ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch Path After.
destruct(Ygfk op s t ev rv Op M Fr Ev Buf Arena Range Run Watch)as(next&last&a&b&c&d&i&j&k&l&Reach&Tail&Exit&Active&Off&Size&Fits).
destruct(Ygfo op s next last u target rv Op(proj1 M)Reach Tail Path)as(Slots&At).
exists a,b,c,d,i,j,k,l;rewrite(After next Reach Active At).
rewrite(Slots(strlit "out_start")ltac:(cbn;auto)),(Slots(strlit "out_size")ltac:(cbn;auto));auto.
Qed.
End Qbdi.
Module Qbdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qxo QbbE QbcP QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QIy Q37 QNO QbXz QbY0 QTS QSP Qyq Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa QN QG QAs Qam QbRO Qau Qa5 Qbu QZ QaU QHs QYH QbcD Qqv QjI QbEX QeF QyR Qby QbbR QbcC QaN Q8h Qcf QbdB.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition early:=before_mark account_mark(creation_prefix false).
Definition Ygfq f:=(YwA f&&negb(Ydx Yh4 f)) ||YfZt f||bool_decide(f=strlit "extend_memory").
Lemma early_checked:Yj9 YpH(effect_function Ygfq 5)early=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygfr(start h pre:S)r ev rec:code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)h ->mapped h ->Yl h=Yl s ->evaluate(early,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Init Seed.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YgZZ s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h pre _ _(fun _=>false)_ r early_checked _ Mh _ _ InitH Run Flow).
- intros f B;unfold Ygfq in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+left;apply andb_true_iff in Core;exact(proj1 Core).
+right;left;unfold YfZt in Rd;rewrite !orb_true_iff in Rd.
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B[W|W]Here x p ls rt v z Visit(I0&Rx)Enter Body Good;[|discriminate W].
assert(Ex:f=strlit "extend_memory").
{ unfold Ygfq in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R];[|now apply bool_decide_spec in R].
unfold YfZt in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W. }
subst f.
destruct(YgQ account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)h)Visit Here)as(local&Reach&Call).
{ destruct(YgQ Yjk _ _ _ _ _ _ _ _ Hit Reach Call)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(Yqt s x z rec Rx);exact(Y3Y start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
- intros q Sp Off;congruence.
Qed.
Lemma Ygfs(start h x:S)ev rec site args:code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)h ->mapped h ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->Yj x ev 112=Yj s ev 112.
Proof.
intros Cs R M E B A Buf Ga Fr Gap Stack Init Seed At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgZg YXn _(proj1 YgZh)h x site(proj1 M)At Site)as Path.
destruct(YfJ _ _ _ _ _ Path)as(t&Run&Same).
pose proof(Ygfr start h t None ev rec Cs R M E Run Logic.I B A Buf Ga Fr Gap Stack Init Seed)as((((_&_&_&Slot) &_) &_) &_).
unfold Yj;rewrite<-(f_equal fst Same:memory t=memory x);exact Slot.
Qed.
End Loss.
End Qbdj.
Module Qbdk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h QCV QbcJ QbcO QHV QbW5 Q1z QbbY QRi QIy QbbQ QPD QTS Qyq Qar Qx7 QT QU Qkh Qan QZ Qap Qbp QaF Qf1 Qaj Qm5 QaD QgB Qgv Qk3 QQ Qa6 Qab Qai Qao QJ Qac Qaa QN QG Qam Qau Qad QY QbdB QHs QYH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygft input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->Yyi s ev msg bs ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec a z/\record_words x z rec/\Yj z ev 32=Yj x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\YcL bs addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgeW h x ev bs site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YgNu s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:Yd6 en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgTf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygc2 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qbdk.
Module Qbdl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo QbbE QbcP QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QIy Q37 QNO QbXz QbY0 QTS QSP Qyq Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa QN QG QAs Qam QbRO Qau Qa5 Qbu QZ QaU QHs QYH Qbdj Qbdk QbcZ QbEZ QbEX Qgv Qd2 QCV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygfu input ctxt s0 k sys lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yl h=Yl s ->evaluate(QbcD.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yex ev rec watch ->YeF ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yyi s ev msg bs ->Ygce s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Fresh.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
refine(Ygcg s bs pl rows n bo arr tx log buf address msg fence first lo start h pre early second r ev rec watch(proj1 M0)Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Fresh _).
intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct Name as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygfs s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(Ygft s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb watch
D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz&W&_).
exact(conj Lz W).
Qed.
End Loss.
End Qbdl.
Module Qbdm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcb Qbch Qbcg Qbdl QHs Qbca QbW5 Q1z QRi QIy QbXz QTS Qyq Qar QT Qag Qav Qb0 Qan QaJ Qap QbK Qaj QaD QbEM Qcd Qbn Qk3 QQ Qa6 Qab Qai QJ Qac Qaa Qkc QN QG Qau Qgv Qd2 QCV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygfv input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yl h=Yl s ->evaluate(QbcD.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yex ev rec watch ->YeF ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yyi s ev msg bs ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(Ygfu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre early second r ev rec kb watch D Sys(Yn _ _ _ _ _ _ Dispatch Handler)U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target _).
refine(Ygcj s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh _).
refine(Ygcm s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor YgdB YgdD).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start d YA M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yal _ _ Cs YA d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yal _ _ Cp YA d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
Qed.
End Loss.
End Qbdm.
Module Qbdn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QbbD Qb6 QHf Qbb5 Qbcq Qbd5 Qb5 QY QfQ QbV QaP QbO Qby Qxb.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section Push.
Context(bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition Ygfw(x:S):Prop:=forall t child next,YaM t child next((ev,rec)::tail) ->YAI x t ev rec ->Yb8 x t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj x msg i) ->holds(suspended_output ev next)(memory t) ->YoW bs tx msg fence first t.
Lemma Ygfx(s x:S):Ygfw s ->YAI s x ev rec ->Yb8 s x bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj x msg i=Yj s msg i) ->Ygfw x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct(YgeA s x t ev rec Up Up')
(YeO s x t _ _ _ _ _ Pres Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I))Out).
Qed.
Lemma Ygfy s root stack:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyC s tail ->Ybg s ev msg ->Ycu s ev rec ->YjO s bs tx msg fence first ev ->YCj bs tx msg fence first s ->Ygfw s.
Proof.
intros C N Full Links Packet Log(Loc&_&Saved&_)t child next Ct Up Pres Msg Out.
pose proof Up as(Hi&Keep&_&Slots).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
refine(YgdZ s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(YgdY s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybg,Yaa in Links|- *;unfold Yj in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Push.
End Qbdn.
Module Qbdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL Qbd8 QbW2 QbbD Qtv Qr3 Q5T QbdI Qoc Qbdb QbdG QbW5 Q1z QbbY QbdH QRi QbdF QbY7 Q8O Qyq QbVo Qbd5 Qty Qdb Qar Qx7 QY QT Qb0 Qan QaJ FrameIterationWork Qap QbV Qbp QaF Qf1 Qaj Qwo QaD QoT Qbn Qk3 QQ QbO Qab Qai QJ Qac Qaa QN QG Qaz Qae Qea Qau.
Import QdC QbdY Qbdi Qbdc QbdS BBCopy QaN QbK.
Import QIy Qbdm QHs QbbE QCV Qgv Qd2 Qa5 QZ QFa Qb6 Qbdn Qbcq.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygfz(s h pre:S)second:Prop:=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\
Yaz s ev rec/\Yaz pre ev rec/\
Yj pre ev 112=Yj s ev 112/\YeT s pre bs tx msg fence first/\
YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\
YCj bs tx msg fence first pre/\
(QbW2.current_key h pre ev bs/\Ybv pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\YoH pre ev rec/\
(exists tail root stack,YaM pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\Yj4 bs pl rows n bo arr tx log buf msg fence first pre/\
YAI s pre ev rec/\
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) /\
Ygfw bs tx msg fence first ev rec tail s)) /\
Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre/\
(forall prior,evaluate(QbcD.creation_cut true second,h)=(None,prior) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) /\
(forall post,Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->record_words pre post rec ->
(forall i,i=168 \/i=176 ->Yj post ev i=Yj pre ev i) ->YCj bs tx msg fence first post) /\
(forall post z,Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->record_words pre post rec ->
(forall i,i=168 \/i=176 ->Yj post ev i=Yj pre ev i) ->Yaz z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory post q) ->Ym7 post z bs tx msg fence first ->YCj bs tx msg fence first z) /\
(forall t,YgeB pre t bs tx msg fence first ->YCj bs tx msg fence first t).
Definition creation_setup(s:S):Prop:=forall d second h pre r,reached YU s YA d ->Yl d=Yl s ->reached YA d(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->Yl h=Yl s ->evaluate(creation_prefix second,h)=(r,pre) ->YaX r ->Ygfz s h pre second.
Lemma Ygg0 input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb1 x tx ->YCj bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->creation_setup(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs
d second h pre r LocalSite Frame LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjj start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfw input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qk3.YjS(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):Yj4 bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->Yex ev rec' watch ->YeF ev rec' watch ->cellP(dec_clock x)ev rec' watch(memory(dec_clock x)watch) ->Ye9(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\
QIy.record_words(dec_clock x)pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(Ygfv(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(Ykg(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YC3(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y8H(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YVI(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgYu(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y2e _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo L(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(YgNu(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)). }
split;[exact(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6M(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1.
refine(conj Hp1(conj _(conj _(conj Hi1(conj(conj IxPre(conj OrderPre Marks)) (conj Up(conj Handles _)))))));[lia|lia|].
exact(Ygfy bs tx msg fence first ev rec tail(dec_clock x)root stack(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (YsI x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(Ygfv(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h prior true second None ev rec kb(ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I
Before After Buf Arena Fr Gap(proj1 Xs)Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields.
refine(YgYu(dec_clock x)post ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 St)_(Y2e _ _ _ _ _ _ _ Reg)_ _ Field(fun _=>PostMarks)Old).
- intros q([(i&Small& ->)|Above] &Ne);[|exact(HighPost q Above)].
exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))).
- intros i J;destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YVI pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))). }
split.
{ intros post z(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields Sz HiZ(KeepZ&MsgZ&MarksZ).
refine(YgYu(dec_clock x)z ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Sz)_(YeO _ _ _ _ _ _ _ _(Y2e _ _ _ _ _ _ _ Reg)KeepZ)_ _ _(fun _=>MarksZ)Old).
- intros q([(i&Small& ->)|Above] &Ne).
+refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+exact(eq_trans(HiZ q ltac:(lia))(HighPost q Above)).
- intros i J;refine(eq_trans(MsgZ i J)_);destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YVI pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- refine(eq_trans(HiZ _ _)Field).
rewrite Yq by(pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
intro t.
exact(YgeC(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (YsI x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbdo.
Module Qbdp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCV QNO QbXy QbY4 Qcf Qx7 QjF QT QU QaJ Qbp Qf1 QJc QEe QbEV QRl QaN QQ Qbk QaE QJ Qac Qah Qil QN Qat QR9.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygg1(f:decl 64) (h t:S)r(ev:word 64) (Fail:S->Prop):Prop:=exists target pre u last,prefix_target Yb0[] (Yi f)=Some target/\
evaluate(before_mark Yb0(Yi f),h)=(None,pre) /\
Yy pre=Yy u/\
caller_path Yb0 target u(Yi f)h/\ reached(Yi f)h target u/\evaluate(target,u)=(r,last) /\
Yl t=Yl last/\ (Fail pre \/ ~YrS pre t ev).
Lemma Ygg2(h t:S)f r ev(Fail:S->Prop):
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
(exists v,r=Some(panSem.Return v)) \/ (exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->evaluate(Yi f,h)=(r,t) ->
(forall pre,YrS pre t ev ->Fail pre) ->
(exists exn,evaluate(before_mark Yb0(Yi f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/Ygg1 f h t r ev Fail.
Proof.
intros Kind Shape Run Lost.
assert(C:exists target,prefix_target Yb0[] (Yi f)=Some target).
{ destruct Kind as[->| ->];[exists YRX;exact(proj1 call_cut)|exists YRY;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
enough((exists exn,evaluate(before_mark Yb0(Yi f),h)=(Some(Exception(strlit "EvmErr")exn),t)) \/exists u last,caller_path Yb0 target u(Yi f)h/\reached(Yi f)h target u/\evaluate(target,u)=(r,last))as[(ex&Early)|(u&last&Path&Site&Bind)].
- left;exists ex;exact(conj Early(Lost t(YYE t ev))).
- right;destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
exists target,pre,u,last;refine(conj Cut(conj Exec(conj Data(conj Path(conj Site(conj Bind(conj Exit _))))))).
destruct(classic(YrS pre t ev));[left;now apply Lost|now right].
- destruct Shape as[(v& ->)|(ex& ->)].
+destruct(YgK _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
+destruct(YDJ _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
Lemma Ygg3(s u y:S)op j ev(Fail:S->Prop):
(op=241 \/op=242) ->mapped s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->source_work YI YA s=Some j ->Yl y=Yl u ->
(forall pre,YrS pre y ev ->Fail pre) ->
(forall pre t z v exn,YrS pre t ev ->mapped t ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yv0,z)=(None,v) ->Yl y=Yl v ->Fail pre) ->let f:=YaA op in
exists h t r,reached YA s(Yi f)h/\Yl h=Yl s/\
evaluate(Yi f,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\
FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(Yv0,z)=(None,u))) /\
((exists exn,evaluate(before_mark Yb0(Yi f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/Ygg1 f h t r ev Fail).
Proof.
intros Op M Fetch Call W End Loss Caught f.
assert(Kind:f=guestFn_op_call \/f=guestFn_op_callcode)by(unfold f;destruct Op as[->| ->];[now left|now right]).
assert(Four:op=241 \/op=242 \/op=244 \/op=250)by tauto.
pose proof(YiN _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(Yha s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfZi _ s _ z op rv Four Cen Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
assert(F:Yl y=Yl t)by(rewrite End;exact HEnd).
exists h,t,(Some(panSem.Return value));refine(conj AtH(conj En(conj HRun(conj(or_introl(ex_intro _ value(conj eq_refl F)))_)))).
refine(Ygg2 h t f _ ev Fail Kind(or_introl(ex_intro _ value eq_refl))HRun _).
intros pre Tail;apply Loss;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as(C&Path).
exact(conj(watch_frame o t y _ _ _ _ _ _ _ _ F C)(refund_trans _ _ _ Path(YBX _ _ F))).
- destruct(YfZj _ s _ z op exn Four Cen Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
exists h,t,(Some(Exception(strlit "EvmErr")exn));refine(conj AtH(conj En(conj HRun(conj _ _)))).
+right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z));exact(conj eq_refl(conj HEnd(conj eq_refl Handler))).
+refine(Ygg2 h t f _ ev Fail Kind(or_intror(ex_intro _ exn eq_refl))HRun _).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
intros pre Rt;exact(Caught pre t(set_var(strlit "err")exn(set_locals(locals s)z))u exn Rt(YQ _ _ _ _ HRun Mh)HEnd eq_refl Handler End).
Qed.
End Qbdp.
Module Qbdq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei QbW4 QCV QOZ QNO QbXy Qe0 QT Qom QU Qap Qbg QEr Q0E Qgv QCF QJc QEe Qbn QbNL QQ QeF Qrq Qab QaC Qa0 QJ Qac Qah Qkx QN Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Definition Ygg4(p:prog 64):=Seq YfzH(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq clear_empty p)).
Example funds_reject_shape:Yy5=Ygg4(Seq cr_s1 cr_s2) /\YBI=Ygg4(Seq cr_s1(Seq cr_s2 cr_if)).
Proof. split;reflexivity. Qed.
Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>YkD h x bs tx msg fence first ev rec a/\refund_path initial x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Away:forall i,List.In i YjD ->a<>(ev+n2w i)%w).
Lemma Ygg5(x z:state 64 F):mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(proj1(proj2(proj1 Q)))as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbE _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YgSc h initial bs tx msg fence first ev rec a Fr Gap Away x(set_locals(locals x)u)G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[YjD List.In]in*;tauto.
Qed.
Lemma Ygg6 p(s t:state 64 F)r:Yeh(effect_function YcH 1)p=true ->mapped s ->W s ->evaluate(p,s)=(r,t) ->YaX r ->W t.
Proof.
intros C M(Q&Path)Run Flow.
split;[exact(watch_stack p h s t ev rec 1 r bs tx msg fence first a C M Fr Gap Clear Run Flow Q)|].
exact(refund_trans initial s t Path(refund_stack p s t ev rec 1 r C M Fr(proj1(proj1(proj2 Q)))Run Flow)).
Qed.
Lemma Ygg7(s t:state 64 F)p:
(p=Yy5 \/p=YBI) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Ygg4(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Ygg4 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(Ygg6 YfzH s m1 None Ck M Q Push Logic.I)as Q1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya3 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Ygg5 d m2 M1(watch_move h initial bs tx msg fence first ev rec a m1 d eq_refl Q1)Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgSd h initial bs tx msg fence first ev rec a Fr Gap Away m2 m3 _ _ W1 Q2 St1)as Q3.
refine(watch_move h initial bs tx msg fence first ev rec a u(YcQ m1 u(strlit "empty"))eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YgSd h initial bs tx msg fence first ev rec a Fr Gap Away m3 u _ _ W2 Q3 Rest2).
- destruct(Ya3 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YgSd h initial bs tx msg fence first ev rec a Fr Gap Away m3 m4 _ _ W2 Q3 St2)as Q4.
exact(YgSe h initial bs tx msg fence first ev rec a Fr Gap Away m4 u(YQ _ _ _ _ St2(YQ _ _ _ _ St1 M2))Q4 IfR).
Qed.
Lemma Ygg8(s t:state 64 F)p ex:
(p=Yy5 \/p=YBI) ->mapped s ->W s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfzH q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold Ygg4;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YAt _(Ynd 16)_ Safe m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- exact(Ygg6 YfzH s t _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End Rejection.
Lemma funds_entry {F} p q target(h pre u:state 64 F)ev:mapped h ->evaluate(p,h)=(None,pre) ->Yy pre=Yy u ->reached q h target u ->YrS pre u ev.
Proof.
intros M Run Eq R o bs tx msg fence first rec a Fr Gap Cls Away(Regions&Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Heap:Yln pre u).
2:{ exact(conj(conj(YVx o pre u _ _ _ _ _ Heap Regions)
(cellP_data pre u ev rec a _(eq_sym Eq)Cell))(refund_memory pre u Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory u);reflexivity.
Qed.
Lemma Ygg9 {F} (pre m last t:state 64 F)ev r:mapped m ->YrS pre m ev ->Yl t=Yl last ->
(last=m \/evaluate(QEr.after_started,m)=(r,last)) ->YaX r ->YrS pre t ev.
Proof.
intros M Tail Exit End Fl o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
apply(watch_move o pre bs tx msg fence first ev rec a last t Exit).
destruct End as[->|Run];[exact W|].
exact(Ygg6 o pre bs tx msg fence first ev rec a Fr Gap Cls _ m last r started_tail_checked M W Run Fl).
Qed.
Lemma YggA {F} (pre u m:state 64 F)ev p r:mapped u ->YrS pre u ev ->(p=Yy5 \/p=YBI) ->evaluate(p,u)=(r,m) ->(r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YrS pre m ev.
Proof.
intros M Tail Kind Run Exit o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
destruct Exit as[->|(ex& ->)].
- exact(Ygg7 o pre bs tx msg fence first ev rec a Fr Gap Cls Away u m p Kind M W Run).
- exact(Ygg8 o pre bs tx msg fence first ev rec a Fr Gap Cls u m p ex Kind M W Run).
Qed.
End Qbdq.
Module Qbdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaN Q7E Qbdp Qbdq QbXy QbXx QbY4 Qx7 QT Qk5 QU QbD Qap Qbp QaF QEr QCF QJc QEe QRl Qbn QQ Qbk Qab QJ Qac Qah QN Qks Qau QcJ.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Funds.
Context(f:decl 64) (h pre u last t:S) (ev:word 64).
Local Abbreviation body:=(Yi f).
Hypotheses(M:mapped h) (Prefix:evaluate(before_mark Yb0 body,h)=(None,pre))
(Data:Yy pre=Yy u) (Exit:Yl t=Yl last)
(Bad:~YrS pre t ev).
Lemma YggB en:reached body h Ybo en ->Yy en=Yy u ->YF en ev/\Ybh en.
Proof.
intros R En;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&_) &_).
exfalso;apply N;pose proof(proj1 Sx)as(Ev&_&Empty&_);exact(conj Ev Empty).
Qed.
Definition YggC(r:option(result 64)):Prop:=exists en mid value,r=Some(panSem.Return value) /\reached body h Ybo en/\
YF en ev/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\YEx u en.
Lemma YggD m r pay:
(pay=cc_pay \/pay=Yu1) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QEr.after_started,m)=(r,last) ->YaX r ->YggC r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybo en/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEx u en).
{ exact(Yg0R _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
destruct(YggB en Reach En)as(A&empty&Empty).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y2q _ _ _ Key Tail)as(value& ->).
pose proof(QEr.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(YgSb en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
refine(Ygg9 pre m last t ev r(YQ _ _ _ _ Run Mu)_ Exit(or_intror Tail)Flow).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a mid m Frame(YgSf o pre bs tx msg fence first ev rec a Fr Gap Cls Away en mid flag Me(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))Reach o bs tx msg fence first rec a Fr Gap Cls Away Q)Depth)).
Qed.
Lemma YggE pay ex:
(pay=cc_pay \/pay=Yu1) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h Ybo en ->Y8 en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybo en/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yl last=Yl mid).
{ destruct Pay as[->| ->];[exact(YfZc _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfZp _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
destruct(YggB en R En)as(A&Empty).
apply Bad;exact(YgSm h pre en mid t f _ ev ex M Prefix(eq_trans Data(eq_sym En))R A Empty(Arena en R)Gen(eq_trans Exit Frame)).
Qed.
Lemma YggF reject pay r:
(reject=Yy5 \/reject=YBI) ->(pay=cc_pay \/pay=Yu1) ->let test:=If YzC reject pay in
falls_through test=true ->reached body h(Seq test QEr.after_started)u ->evaluate(Seq test QEr.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h Ybo en ->Y8 en) ->YggC r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(funds_entry _ _ _ h pre u ev M Prefix Data Site)as Head.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ygg9 pre m last t ev r(YQ _ _ _ _ Test Mu)
(YggA pre u m ev reject None Mu Head Reject Test(or_introl eq_refl))Exit(or_intror Tail)Fl).
+exact(YggD m r pay Pay Mu Reach Test Tail Fl).
- pose proof(Yiq test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ygg9 pre last last t ev _(YQ _ _ _ _ Test Mu)
(YggA pre u last ev reject _ Mu Head Reject Test(or_intror(ex_intro _ ex eq_refl)))Exit(or_introl eq_refl)Fl).
+exfalso;exact(YggE pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.
Lemma YggG f(h pre u last t en:S)ev:mapped h ->evaluate(before_mark Yb0(Yi f),h)=(None,pre) ->Yy pre=Yy u ->Yy en=Yy u ->reached(Yi f)h Ybo en ->Yl t=Yl last ->~YrS pre t ev ->exists rec,YH ev/\w2n rec+104<=w2n ev/\child_arena en rec.
Proof.
intros M Run Data En R _ Bad;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Run(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&_) &_).
exfalso;apply N;exists rec;split;[exact Fr|split;[exact Gap|]].
destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) &
(b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto.
Qed.
Theorem YggH(f:decl 64) (h t:S)r ev:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached(Yi f)h Ybo en ->Y8 en) ->Ygg1 f h t r ev(fun _=>False) ->exists pre u,evaluate(before_mark Yb0(Yi f),h)=(None,pre) /\
(exists target,caller_path Yb0 target u(Yi f)h) /\
Yy pre=Yy u/\YggC f h u t ev r/\
(forall en,reached(Yi f)h Ybo en ->Yy en=Yy u ->exists rec,YH ev/\w2n rec+104<=w2n ev/\child_arena en rec).
Proof.
intros Kind M Flow Ga(target&pre&u&last&Cut&Prefix&Data&Path&At&Run&Exit& [Bad|Bad]);[contradiction|].
exists pre,u;refine(conj Prefix(conj(ex_intro _ target Path)(conj Data(conj _ _)))).
2:{ intros en R E;exact(YggG f h pre u last t en ev M Prefix Data E R Exit Bad). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Run.
exact(YggF _ h pre u last t ev M Prefix Data Exit Bad YBI Yu1 r(or_intror eq_refl)(or_intror eq_refl)Ft At Run Flow Ga).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Run.
exact(YggF _ h pre u last t ev M Prefix Data Exit Bad Yy5 cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Run Flow Ga).
Qed.
End Qbdr.
Module Qbds.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdq QbbG QT Qom QU Qb0 Qap Q0E QCF QJc QEe QbNL QQ QaC Qa0 Qkx QN Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YggI(x z:S):mapped x ->Yaz x ev rec ->evaluate(clear_empty,x)=(None,z) ->Yv3 ev rec x z.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbE _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YgZ0 ev rec Fr Gap x(set_locals(locals x)u)G D B _ Sx).
intros addr Free;apply Keep;intros i In;apply Free;cbn[YjD List.In]in*;tauto.
Qed.
Lemma YggJ(s t:S)p:
(p=Yy5 \/p=YBI) ->mapped s ->Yaz s ev rec ->evaluate(p,s)=(None,t) ->Yv3 ev rec s t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Ygg4(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Ygg4 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgYz ev rec Fr Gap YfzH s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya3 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(YggI d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgZ1 ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
assert(Final:Yv3 ev rec m3 u).
{ destruct End as[->| ->].
- exact(YgZ1 ev rec Fr Gap m3 u _ _ W2(proj1(proj1 Q3))Rest2).
- destruct(Ya3 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YgZ1 ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
exact(YwF ev rec m3 m4 u Q4(YgZ2 ev rec Fr Gap m4 u(YQ _ _ _ _ St2(YQ _ _ _ _ St1 M2))(proj1(proj1 Q4))IfR)). }
exact(YwF ev rec s m1(YcQ m1 u(strlit "empty"))Q1(YwF ev rec m1 m2 u Q2(YwF ev rec m2 m3 u Q3 Final))).
Qed.
Lemma YggK(s t:S)p ex:
(p=Yy5 \/p=YBI) ->mapped s ->Yaz s ev rec ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->Yv3 ev rec s t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfzH q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold Ygg4;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YAt _(Ynd 16)_ Safe m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- exact(YgYz ev rec Fr Gap YfzH s t 1 _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End PaidReject.
End Qbds.
Module Qbdt.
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
Import QbbH QbbD QbbG Qoc Qbds Qb0 QaJ Qap QaF QEr QJc QEe QQ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidExit.
Context(start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:YfE start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(YCj bs tx msg fence first).
Lemma YggL(u last z v:S)ev rec ex:mapped last ->Yaz u ev rec ->Yv3 ev rec u last ->Yl z=Yl last ->FLOOKUP(locals z)(strlit "err")=Some ex ->evaluate(Yv0,z)=(None,v) ->Yl y=Yl v ->L u ->L y.
Proof.
intros M Live A Z Err Catch End.
destruct(YgZ6 start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Catch End Post)as(e&r&E&R&B).
pose proof(proj1(proj1(proj1 A)))as(Ev&Cur&_).
unfold YF in E;rewrite Ev in E;injection E as<-.
rewrite Cur in R;injection R as<-.
exact(YgZ7 start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post(proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (YwF ev rec u last y A B)).
Qed.
End PaidExit.
End Qbdt.
Module Qbdu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbdc Qbd6 QbbG QbbL Q7E Qbds QbXx Qx7 QT QU Qb0 Qap Qbg QEr QCF QJc QEe QRl Qbn QQ Qbk Qab QJ Qac Qah QN Qks Qau QcJ.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YggM(f:decl 64) (h u t:S)ev(r:option(result 64)):Prop:=exists en mid value,r=Some(panSem.Return value) /\reached(Yi f)h Ybo en/\
YF en ev/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\
YEx u en/\(YgfY u ev ->YgeD en ev).
Section Paid.
Context(f:decl 64) (h u last:S) (ev rec:word 64).
Local Abbreviation body:=(Yi f).
Hypotheses(M:mapped h) (Fr:YH ev) (Gap:w2n rec+104<=w2n ev)
(Live:Yaz u ev rec) (Bad:~Yv3 ev rec u last).
Lemma paid_seed en:reached body h Ybo en ->Yy en=Yy u ->be en=be u ->memaddrs en=memaddrs u ->Yv3 ev rec u en.
Proof.
intros R E B D.
refine(YgZ0 ev rec Fr Gap u en(f_equal snd E)D B _ Live).
intros a _;now rewrite(f_equal fst E:memory en=memory u).
Qed.
Lemma YggN m r pay:
(pay=cc_pay \/pay=Yu1) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QEr.after_started,m)=(r,last) ->YaX r ->YggM f h u last ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybo en/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEx u en/\(YgfY u ev ->YgeD en ev)).
{ exact(YgfZ _ _ _ _ _ ev Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(paid_seed en Reach En(eq_trans(reached_byte_order _ _ _ _ Reach)(eq_sym(reached_byte_order _ _ _ _ Site)))
(eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(proj1(proj1 Base))as Stack.
pose proof(proj1 Stack)as(A&_& (empty&Empty) &_).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y2q _ _ _ Key Tail)as(value& ->).
pose proof(QEr.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj Frame Addresses)))))).
- exfalso;apply Bad.
pose proof(YgSb en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
pose proof(YgZ3 ev rec Fr Gap en mid flag Me Stack Depth)as W.
pose proof(YJO ev rec mid m Frame(proj1(proj1 W)))as Fm.
pose proof(YgYz ev rec Fr Gap _ m last 1 _ started_tail_checked(YQ _ _ _ _ Run Mu)(proj1(proj1 Fm))Tail Flow)as Ft.
exact(YwF ev rec u en last Base(YwF ev rec en mid last W(YwF ev rec mid m last Fm Ft))).
Qed.
Lemma YggO pay ex:
(pay=cc_pay \/pay=Yu1) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h Ybo en ->Y8 en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybo en/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yl last=Yl mid).
{ destruct Pay as[->| ->];[exact(YfZc _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfZp _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(paid_seed en R En(eq_trans(reached_byte_order _ _ _ _ R)(eq_sym(reached_byte_order _ _ _ _ Site)))
(eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(YgZI ev rec Fr Gap en mid ex Me(Arena en R)(proj1(proj1 Base))Gen)as W.
apply Bad;exact(YwF ev rec u en last Base(YwF ev rec en mid last W(YJO ev rec mid last Frame(proj1(proj1 W))))).
Qed.
Lemma YggP reject pay r:
(reject=Yy5 \/reject=YBI) ->(pay=cc_pay \/pay=Yu1) ->let test:=If YzC reject pay in
falls_through test=true ->reached body h(Seq test QEr.after_started)u ->evaluate(Seq test QEr.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h Ybo en ->Y8 en) ->YggM f h u last ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad.
pose proof(YggJ ev rec Fr Gap u m reject Reject Mu Live Test)as W.
exact(YwF ev rec u m last W(YgYz ev rec Fr Gap _ m last 1 _ started_tail_checked(YQ _ _ _ _ Test Mu)(proj1(proj1 W))Tail Fl)).
+exact(YggN m r pay Pay Mu Reach Test Tail Fl).
- pose proof(Yiq test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(YggK ev rec Fr Gap u last reject ex Reject Mu Live Test).
+exfalso;exact(YggO pay ex Pay Mu Reach Test Arena).
Qed.
End Paid.
End Qbdu.
Module Qbdv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbdU QbY1 QbbE QbW5 Q1z QbbY QRi Q7T QbcQ Q55 Qbcv QNO QbXz QTS QSP Qyq QbYD Qar QY QT Qkh QYF QEB Qfa Qb0 Qan QZ Qap QbU QbK Qaj QaD Qbn QpP QdE Qk3 Qyh QQ Qa6 Qfb Qfq Qab QbdS Qai Qao QJ Qac Qah Qk7 Qaa QN QbGP QG QAs Qam QEs QbRO Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma length_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->Yj z ev 32=Yj x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcE x ev rec St)as Low.
unfold Yj;destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Yfep input ctxt s0 k sys sys en z target v(ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YggQ start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->evaluate(Ygf3(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygdl bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->Yj z ev 32=Yj x ev 32) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\Yj pre ev 32=Yj s ev 32.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
refine(length_step s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(YgQ Yq9 _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)as(site0&Site0&Here0).
clear Visit Here site;rename site0 into site,Site0 into Visit,Here0 into Here.
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymj in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(YdM(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\Yj z' ev 32=Yj y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdn s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yid opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgTE opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgV opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgSi opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|rewrite<-Rx;unfold Yj;apply High;destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdM(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y13 en z val(fun y=>Live ev rec a y/\Yj y ev 32=Yj s ev 32)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact Ru.
*intros u y Fresh(Lu&Ru);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
rewrite<-Ru;unfold Yj;apply Hi;destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly(eq_trans Kp Rx)).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz(eq_trans Kp Rx)).
- split.
2:{ unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbdv.
Module Qbdw.
Import Qac QjF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import QbdJ Qadw QaB QaL Qak Qce QbdK QbdM Qa53 QhI Qajg QaMj Qabx Qf1 QAs QaN Qbk Ql8.
Import QbdP QU4 Qcf Qbp QJ QQo Qa2 QbU Qbt ProtectedGlobal QjO Q1p Qaa Qab Qcc Qag Qcx Qa5.
Import QbdQ QQQ QjI Qbdf QbdR Qtw Qgw QadW Qh7 Qdr QyC Qa4 QbdS QOn QNj Qk7.
Definition YggR:=[strlit "out_start";strlit "out_size"].
Definition YggS key name tail:prog 64:=DecCall(strlit key)One(strlit "sat_word")[Var Local(strlit name)]tail.
Definition YggT op:=YggS "os" "out_start"(YggS "osz" "out_size"(Y4u(Yoy op))).
Definition YggU(p:prog 64):=match p with DecCall key _ _ _ _=>bool_decide(key=strlit "os")|_=>false end.
Example after_expansion_converts op:op=244 \/op=250 ->prefix_target YggU YggR(Ygez op)=Some(YggT op).
Proof. intros[->| ->];reflexivity. Qed.
Import Q1p QfI QbX QjI Qax Qaf QBc.
Definition YggV op:=before_mark YggU(Ygez op).
Lemma YggW {F} op(s t:state 64 F)ev:
(op=244 \/op=250) ->code s=Yh ->YF s ev ->evaluate(YggV op,s)=(None,t) ->YF t ev/\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbRF(Yvv[72])(fun _ _=>false)YHQ(YggV op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:Ypt(YggV op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")Ymw(YggV op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yar _ _(proj1 active_writer_table)(YggV op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:Ye0(YggV op)s addr).
{ apply(YbRG(Yvv[72])(fun _ _=>false)YHQ _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(Yer Y0W YHQ setup_reads_only u f args b ls rt(YP _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaU Y0W YHQ setup_reads_only _(set_locals ls(dec_clock u))_ st(YP _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(YAq _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i&w& [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(Yg3(YggV op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.
Lemma YggX {F} root(start s t:state 64 F)key name tail a b c d rv:code start=Yh ->reached root start(YggS key name tail)s ->FLOOKUP(locals s)(strlit name)=Some(Yi2 a b c d) ->evaluate(YggS key name tail,s)=(Some(panSem.Return rv),t) ->exists u last,reached root start tail u/\Yy u=Yy s/\locals u=locals s|+ (strlit key,ValWord(Yhk a b c d)) /\evaluate(tail,u)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof.
intros C At V E;destruct(Yyx _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&w&z&last&Args&L&B&Call&K&Rest).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "sat_word")=Some([(strlit "v",Yg7)],(Yi guestFn_sat_word,One)))by(vm_compute;reflexivity).
pose proof L as LocalLook;unfold lookup_code in L;rewrite(Ylt _ _ _ _ At),C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YdIx en z a b c d _ eq_refl Call)as ->;pose proof(@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yi guestFn_sat_word)ltac:(vm_compute;reflexivity)en z _(eq_trans(Ylt _ _ _ _ At)C)Call)as Data end.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs' &pc' &ls' &rt' &w' &z' &last' &A' &L' &B' &R' &Back).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs')in A';cbn[extra.OPT_MMAP eval]in A';rewrite V in A';injection A' as<-.
rewrite LocalLook in L';injection L' as<- <- <-;rewrite Call in B';injection B' as<- <-;rewrite Rest in R';injection R' as<-.
eexists;exists last;split;[exact K|split;[exact Data|split;[reflexivity|split;[exact Rest|rewrite Back;reflexivity]]]].
Qed.
Theorem YggY {F} op(s t:state 64 F)a b c d i j k l rv:
(op=244 \/op=250) ->code s=Yh ->FLOOKUP(locals s)(strlit "out_start")=Some(Yi2 a b c d) ->FLOOKUP(locals s)(strlit "out_size")=Some(Yi2 i j k l) ->evaluate(Ygez op,s)=(Some(panSem.Return rv),t) ->exists site last,reached(Ygez op)s(Y4u(Yoy op))site/\
Ya site(strlit "os")(Yhk a b c d) /\Ya site(strlit "osz")(Yhk i j k l) /\
evaluate(Y4u(Yoy op),site)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
(forall ev,YF s ev ->YF site ev/\forall addr,addr<>(ev+n2w 72)%w ->memory site addr=memory s addr).
Proof.
intros Op C Off Size Run.
destruct(YgK _ _ _ _(after_expansion_converts op Op)_ _ _ _ _(reached_root _ s)Run)as(u&z&Path&At&Keys&E).
destruct(YjU _ _ _ _ _ Path _ _ E)as(endc&Outer&Ez);rewrite Run in Outer;injection Outer as<-.
destruct(YggX _ _ u z "os" "out_start" _ a b c d rv C At(eq_trans(Keys(strlit "out_start")ltac:(cbn;auto))Off)E)as(v&z' &Av&Dv&Lv&E' &Ez').
assert(V:FLOOKUP(locals v)(strlit "out_size")=Some(Yi2 i j k l))by(rewrite Lv,FLOOKUP_UPDATE;exact(eq_trans(Keys(strlit "out_size")ltac:(cbn;auto))Size)).
destruct(YggX _ _ v z' "osz" "out_size" _ i j k l rv C Av V E')as(site&last&Visit&Ds&Ls&End&Elast).
exists site,last;split;[exact Visit|];split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE,Lv,FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE;reflexivity|split;[exact End|split;[exact(eq_trans Ez(eq_trans Ez' Elast))|]]]].
intros ev Active;destruct(YfJ _ _ _ _ _ Path)as(finish&Prefix&Df).
destruct(YggW op s finish ev Op C Active Prefix)as(Act&Keep).
pose proof(eq_trans Ds(eq_trans Dv(eq_sym Df)))as Data;split.
- unfold YF;rewrite(f_equal snd Data:globals site=globals finish);exact Act.
- intros addr H;rewrite(f_equal fst Data:memory site=memory finish);exact(Keep addr H).
Qed.
End Qbdw.
Module Qbdx.
Import QBP Qac.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import QbdJ Qadw QaB QaL Qak Qce QbdK QbdM Qa53 QhI Qajg QaMj Qabx Qf1 QAs QaN Qbk Ql8.
Import QbdP QU4 Qcf Qbp QJ QQo Qa2 QbU Qbt ProtectedGlobal QjO Q1p Qaa Qab Qcc Qag Qcx Qa5.
Import QbdQ QQQ QjI Qbdf QbdR Qtw Qgw QadW Qh7 Qdr QyC Qa4 QbdS QOn QNj Qk7 Qbdw Qby Qbdg.
Lemma YggZ {F} op(s:state 64 F)vs pc ls rt off size:
(op=244 \/op=250) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->extra.OPT_MMAP(eval s)(fst(YkC(Yoy op)))=Some vs ->lookup_code Yh(strlit "generic_call")vs=Some(pc,(ls,rt)) ->pc=Yi guestFn_generic_call/\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YdFX;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YdFX;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdFW in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
injection Look as<- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
End Qbdx.
Module Qbdy.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qak QbB QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QeG QbC QQ Qau QbH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qak QbB QU QgP QaT Qfe Qc5 QaN QbC QaO Qbw Qax Qdg Qdm QaX Qbj.
Import QKB QDf Qks Qf1.
Definition Ygga(p:prog 64):bool:=match p with|Dec k _(Var Global g) (Seq(panLang.Call _ f _) (Dec m _ _ _)) =>bool_decide(k=strlit "empty") &&bool_decide(g=strlit "evm_empty") &&bool_decide(f=strlit "set_retdata") &&bool_decide(m=strlit "msg")
|_=>false end.
Definition Yggb f:=negb(existsb(fun g=>bool_decide(f=g))(sys_bad++map strlit["generic_create";"op_create";"op_create2";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_create_message";"process_message";"process_message_call";"process_transaction";"run_frames"])).
Fixpoint unique_generic(p:prog 64):bool:=negb(Ygga p) &&match p with|Seq a b=>excludes_site Ygga Yggb a&&unique_generic b|Dec _ _ _ b=>unique_generic b|DecCall _ _ f _ b=>if bool_decide(f=strlit "generic_call")then excludes_site Ygga Yggb b
else Yggb f&&unique_generic b|_=>false end.
Example generic_checks:forallb(YaG Ygga Yggb)(functions guestAst)=true/\
(match Ybo with Dec _ _ _ b=>excludes_site Ygga Yggb b|_=>false end)=true/\
unique_generic(Yi guestFn_op_staticcall)=true/\
unique_generic(Yi guestFn_op_delegatecall)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh guestAst evaluate.
Lemma Yggc {F} p(s t:state 64 F):code s=Yh ->excludes_site Ygga Yggb p=true ->reached p s Ybo t ->False.
Proof.
intros C X R;pose proof(YaU _ _(proj1 generic_checks)_ _ _ _ C X R)as Bad;discriminate Bad.
Qed.
Lemma Yggd {F}(s t:state 64 F):code s=Yh ->reached Ybo s Ybo t ->s=t.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(p&u&Step&More)];[exact E|].
rewrite begin_generic_shape in Step;inversion Step;subst;exfalso.
exact(Yggc _ _ _(Yfi _ _ _ _ C Step) (proj1(proj2 generic_checks))More).
Qed.
Local Opaque Ybo.
Lemma Ygge {F} p(s t:state 64 F):Ygga p=false ->reached p s Ybo t ->exists q u,child_run p s q u/\reached q u Ybo t.
Proof.
assert(M:Ygga Ybo=true)by(rewrite begin_generic_shape;reflexivity).
intros B R;destruct(Ya2 _ _ _ _ R)as[(-> &_)|E];[congruence|exact E].
Qed.
Lemma Yggf {F} k sh args b(s t:state 64 F):code s=Yh ->excludes_site Ygga Yggb b=true ->reached(DecCall k sh(strlit "generic_call")args b)s Ybo t ->exists ls rt,QJ.entry_call s(strlit "generic_call")args Ybo ls rt/\t=set_locals ls(dec_clock s).
Proof.
intros C X R;destruct(Ygge(DecCall k sh(strlit "generic_call")args b)_ _ eq_refl R)as(q&u&Step&More).
pose proof(Yfi _ _ _ _ C Step)as Cu.
inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ ?body _ _|- _=>assert(Eq:body=Ybo)by(destruct E as(vs&_&L&_);rewrite C in L;exact(Yaoc _ _ _ _ L));subst body end.
do 2 eexists;split;[eassumption|symmetry;exact(Yggd _ _ Cu More)].
- exfalso;exact(Yggc _ _ _ Cu X More).
Qed.
Lemma Yggg {F} k sh f args b(s t:state 64 F):code s=Yh ->Yggb f=true ->reached(DecCall k sh f args b)s Ybo t ->exists body ls rt v z,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
reached b(set_var k v(set_locals(locals s)z))Ybo t.
Proof.
intros C Fok R;destruct(Ygge(DecCall k sh f args b)_ _ eq_refl R)as(q&u&Step&More).
pose proof(Yfi _ _ _ _ C Step)as Cu.
inversion Step;subst.
- exfalso;eapply Yggc;[exact Cu| |exact More].
eapply Yer;[exact(proj1 generic_checks)|exact C|eassumption|exact Fok].
- do 5 eexists;split;[eassumption|split;[eassumption|exact More]].
Qed.
Theorem Yggh {F} p:forall(s a b:state 64 F),code s=Yh ->unique_generic p=true ->reached p s Ybo a ->reached p s Ybo b ->a=b.
Proof.
induction p;intros s0 x y C Check R S;cbn[unique_generic]in Check;apply andb_true_iff in Check as[Off H];try discriminate H;apply negb_true_iff in Off.
- destruct(Ygge _ _ _ Off R)as(q&u&Step&More).
destruct(Ygge _ _ _ Off S)as(q' &u' &Step' &More').
pose proof(Yfi _ _ _ _ C Step)as Cu.
inversion Step;subst;inversion Step';subst.
eapply IHp;[exact Cu|exact H|exact More|].
match goal with E:eval _ _=Some _,E':eval _ _=Some _|- _=>rewrite E in E';injection E' as<-;exact More' end.
- apply andb_true_iff in H as[X T].
assert(Next:forall z,reached(Seq p1 p2)s0 Ybo z ->exists u,evaluate(p1,s0)=(None,u) /\reached p2 u Ybo z).
{ intros z Z;destruct(Ygge _ _ _ Off Z)as(q&u&Step&More);inversion Step;subst.
- exfalso;exact(Yggc _ _ _ C X More).
- eexists;split;[eassumption|exact More]. }
destruct(Next _ R)as(u&E&M);destruct(Next _ S)as(w&E' &M').
rewrite E in E';injection E' as<-;exact(IHp2 u x y(eq_trans(evaluate_code_invariant _ _ _ _ E)C)T M M').
- match type of H with context[bool_decide(?fn=strlit "generic_call")]=>destruct(bool_decide(fn=strlit "generic_call"))eqn:B end.
+apply bool_decide_spec in B;subst.
destruct(Yggf _ _ _ _ _ _ C H R)as(ls&rt&E& ->).
destruct(Yggf _ _ _ _ _ _ C H S)as(ls' &rt' &E' & ->).
destruct(Yef1 _ _ _ _ _ _ _ _ _ E E')as(_& <- &_);reflexivity.
+apply andb_true_iff in H as[X T].
destruct(Yggg _ _ _ _ _ _ _ C X R)as(d&ls1&rt1&v1&z&E&A&M).
destruct(Yggg _ _ _ _ _ _ _ C X S)as(d' &ls2&rt2&v2&z' &E' &A' &M').
destruct(Yef1 _ _ _ _ _ _ _ _ _ E E')as(<- & <- &_).
rewrite A in A';injection A' as<- <-.
eapply IHp;[|exact T|exact M|exact M'];exact(eq_trans(evaluate_code_invariant _ _ _ _ A)C).
Qed.
Corollary Yggi {F} op(s x y:state 64 F):op=244 \/op=250 ->code s=Yh ->reached(Yi(YaA op))s Ybo x ->reached(Yi(YaA op))s Ybo y ->x=y.
Proof.
intros O C;apply(Yggh(Yi(YaA op))s x y);[exact C|].
destruct generic_checks as(_&_&S&D);destruct O as[->| ->];[exact D|exact S].
Qed.
End Qbdy.
Module Qbdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy QbdW QbdU Qbd6 QnY QY QT Qag Qbdw Qh7 Qcc Qap QaF Qf1 Qbdx QbK QaN QQ QjI Qab QbdS Qbdg Qbdy QJ Qby Qk7 QbdR Qbdf Qa4 Qaa Qo5 QN Qks Qau Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Lemma Yggj {F} op(s t entry:state 64 F)ev rv:
(op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yad s ev ->Y8 s ->Yd9 s ->evaluate(Yi(YaA op),s)=(Some(panSem.Return rv),t) ->reached(Yi(YaA op))s Ybo entry ->
(forall z,evaluate(Ygf3(Yi(YaA op)),s)=(None,z) ->YF z ev/\Yj z ev 32=Yj s ev 32) ->YgeD entry ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R Watch.
destruct(YuL s ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
set(cur:=Yaa(memory s)ev 32)in*.
set(gas:=Yaa(memory s)ev 64)in*.
destruct(Ygfi op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(Ygf1 op paid endc rv fee delta Op(eq_trans(Ylt _ _ _ _ Pay)(proj1 M))X Body)as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&finish&Prefix&Snapshot).
pose proof(Yn _ _ _ _ _ _ Pay Visit)as Reach.
destruct(YgfF op s site paid finish en _ Op(proj1 M)Pay Site eq_refl Prefix Snapshot)as(z&Cut&View).
destruct(Watch z Cut)as(A&Cell).
destruct(Ygfj z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active&L).
assert(Length:Yj next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ygew en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YF next ev).
{ unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yar _ _(proj1 active_writer_table)(Yda,en) (eq_trans(Ylt _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(Yi2 a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(Yi2 i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(Yn _ _ _ _ _ _ Pay After)as Later.
clear Site Args Visit Body;rename site into oldsite.
destruct(YggY op next last a b c d i j k l rv Op(eq_trans(Ylt _ _ _ _ Later)(proj1 M))O0 Z0 Tail)as(site&fin&Visit&O&Z&E&Middle&Frame).
pose proof(Yn _ _ _ _ _ _ Later Visit)as Site.
assert(Actual:Y4u(Yoy op)=DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yoy op)))(snd(YkC(Yoy op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(Yyx _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&started&final&z1&Args&Look&Entry&Body&_&TailRun).
pose proof Look as LocalLook.
rewrite(Ylt _ _ _ _ Site),(proj1 M)in Look.
destruct(YggZ op site vs pc ls rt _ _ Op O Z Args Look)as(-> &Foff&Fsize).
pose proof(Yggi op s _ entry Op(proj1 M)Entry R)as Back.
rewrite<-Back.
eexists _,_;refine(conj Foff(conj Fsize _)).
destruct(Frame ev Enext)as(Act&Keep).
assert(Same:Yj site ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite Keep;[exact Length|intro Eq;apply Qa5.Yds in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }
change(Yhk i j k l=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk i j k l)<=w2n(theWord(Yj site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qbdz.
Module Qbe0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL QbcV QbbE Qoc QbYH QbcX QbY7 QTS Qyq QbVo Qdb Qar QY QT Qb0 Qan QaJ FrameIterationWork Qap QaF Qf1 Qaj Qwo QaD QoT Qbn QQ QbO Qbk Qab Qai QJ Qac Qk7 Qaa QN QG Qaz Qau Qa5.
Import Q37 Qk3 Qbcw Qbcv Q1z QbbD Q8O Qea Qty QbV Qqy QfQ Q5T Qbd5 Qbcq Qr3 Qtv.
Import QbdU Qbdv Qbdz Qbd6 Qbd8 Qbd9 Qks QbK BBCopy Qae.
Import QRi.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition Yggk(s:S):Prop:=forall d op h pre r,reached YU s YA d ->Yl d=Yl s ->
(op=244 \/op=250) ->reached YA d(Yi(YaA op))h ->Yl h=Yl s ->evaluate(YdM(Yi(YaA op)),h)=(r,pre) ->YaX r ->exists ev rec,YH ev/\w2n rec+104<=w2n ev/\
Yaz s ev rec/\Yaz pre ev rec/\
Yj pre ev 112=Yj s ev 112/\YeT s pre bs tx msg fence first/\
YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\
YCj bs tx msg fence first pre/\
YoH pre ev rec/\
(exists tail root stack,YaM pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\Yj4 bs pl rows n bo arr tx log buf msg fence first pre) /\
(forall en t,reached(Yi(YaA op))h Ybo en ->YoH en ev rec ->YgeN en t ev rec tail root stack ->YgeQ en t ev rec tail) /\
(forall en t rv,Yd9 h ->evaluate(Yi(YaA op),h)=(Some(panSem.Return rv),t) ->reached(Yi(YaA op))h Ybo en ->YgeD en ev)) /\
(forall t,YgeB pre t bs tx msg fence first ->YCj bs tx msg fence first t).
Lemma Yggl input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb1 x tx ->YCj bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->Yggk(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjj start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfw input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YC3(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygca input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgcX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgTW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgTG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(YaA op)pre r _ eq_refl(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YNW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qk3.YjS(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ygdm(dec_clock x)bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h(YaA op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>YgaA input ctxt s0 k sys lower h(YaA op)site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(Ygdo(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre(YaA op)r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y8H(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YVI(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgYu(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y2e _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split;[exact(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6M(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|split].
+destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia.
+split.
*intros en t R Log Entry.
exact(YgeR input ctxt s0 k en t ev rec tail root stack D(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))Fr Gap Log Entry).
*intros en t rv Range Body R.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
assert(Ah:YF h ev)by(change(YF(Yl h)ev);now rewrite H).
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);now rewrite H).
assert(Gh:Y8 h)by(change(Y8(Yl h));now rewrite H).
refine(Yggj op h t en ev rv Op(path_mapped _ _ _ _ M Origin)Fr Ah Bh Gh Range Body R _).
intros z Cut.
pose proof(fun site args st p ls rt v z0=>length_lookup input ctxt s0 k sys lower h(YaA op)site args st p ls rt v z0 ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Fr Gap)as LenLookup.
destruct(YggQ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h z(YaA op)None ev rec kb Kind Origin H Cut Logic.I
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing LenLookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as(LiveZ&LenZ).
split;[exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveZ))))))|].
unfold Yj;rewrite(f_equal memory H:memory h=memory(dec_clock x));exact LenZ. }
intro t.
exact(YgeC(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (YsI x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbe0.
Module Qbe1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbd8 QT Qax Qco QbL QQ Qfl Qab QfE QaS Qcn Qae Qad.
Open Scope N_scope.
Local Opaque evaluate.
Example start_heap_checks:YjY[] (Yi guestFn_frame_start)=true/\
Yhm(Yi guestFn_frame_start)=true/\
excludes_site Yl1 Ymb(Yi guestFn_frame_start)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yggm(s t:S)ev rec tail root stack hp stop:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yo t stop ->YgeN s t ev rec tail root stack ->w2n hp<=w2n stop.
Proof.
intros M H High End(entry&last&child&cr&cm&out&At&Run&Back&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Keys&_).
assert(Start:YaJ(w2n hp)(globals entry)).
{ exists hp;split;[exact(eq_trans(Keys _(or_introl eq_refl))H)|lia]. }
destruct start_heap_checks as(A&B&C).
destruct(Yhw _ entry last _ out(proj1(path_mapped _ _ _ _ M At))A B C Start Run)as(top&Ptr&Bound).
unfold Yo in End;rewrite(f_equal snd Back:globals t=globals last),Ptr in End.
injection End as<-;lia.
Qed.
End Qbe1.
Module Qbe2.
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
Import QFa QbWa Qb6 Qty Qay7 QZ Qmj QRV Qd6 Qfq Qaq QaQ Qae Qea QaW Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma Yggn(s:S) (bs tx msg hp:word 64):w2n bs+80<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->Yb1 s tx ->forall p,record_word s tx msg p ->w2n bs<=w2n p.
Proof.
intros BT TM Top Fields p[->|(spec&Kind& [->|(h&r&b&n&H&Slot&Row&Seg&Cell)])].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(I:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn;tauto).
pose proof(Fields spec _ I Slot)as Low.
destruct Row as((_&_&_&_&_&_&_&_& (pos&next&live&slots&Lay&_)) &_).
pose proof(YePK _ _ _ _ _ _ _ _ _ b n Lay Seg)as(L&_).
unfold YB in Cell;lia.
Qed.
Lemma Yggo(s t:S)bs pl rows n bo arr tx log builder msg fence first hp stop:Yet s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s tx ->Yf9 s tx ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ym7 s t bs tx msg fence first.
Proof.
intros Ix Fields Marks H P Al Span BG TG D B Keep.
destruct(YAV s bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L&_).
pose proof L as(Ptr&_&_&BT&TF&FM&Top&FH&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- refine(YZM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L P Al Span BG TG D B _).
intros a A;exact(Keep a(YIi s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)
(Ytc s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
- split.
+intros i I;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+refine(proj2(YgOg s t tx msg hp stop H P(proj1 Span)D B _)Marks).
intros a W;exact(Keep a(Yggn s bs tx msg hp BT ltac:(lia)ltac:(lia)Fields a W)
(YgOf s tx msg hp H ltac:(lia)ltac:(lia)a W)).
Qed.
End Qbe2.
Module Qbe3.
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
Import QFa Qbd8 Qbe1 Qbe2 Qty QY QT Qap QaF QQ Qfq Qab Qack Qj4 QJ Qah QN Qks Qae Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yggp(en t:S) (bs:word 64):Prop:=exists entry last child cm cr out a hp,reached Ybo en(Yi guestFn_frame_start)entry/\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),last) /\
Yy t=Yy last/\YF entry child/\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Yj entry child 112=panSem.Word cm/\YiC entry cm/\
~YdAC entry cm/\Yo entry hp/\w2n hp<=scratchStart/\
w2n bs<=w2n a/\w2n a+8<=w2n hp/\memory last a<>memory entry a/\
FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs).
Lemma Yggq(pre en t:S)bs pl rows n bo arr tx log builder msg fence first ev rec tail root stack:mapped en ->Yy pre=Yy en ->memaddrs t=memaddrs pre ->be t=be pre ->Yet pre bs pl rows n bo arr tx log builder msg fence first ->Yb1 pre tx ->Yf9 pre tx ->Yet t bs pl rows n bo arr tx log builder msg fence first ->YgeN en t ev rec tail root stack ->~Ym7 pre t bs tx msg fence first ->Yggp en t bs.
Proof.
intros M E D B Ix Fields Marks End Entry Bad.
pose proof(proj1(proj1 Ix))as(hp&_&_&_&H&_&Hi&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 End))as(stop&_&_&_&P&Al&Max&_&_&_&_&_&Bs' &Ts' &_).
assert(He:Yo en hp)by(unfold Yo;rewrite<-(f_equal snd E:globals pre=globals en);exact H).
pose proof(Yggm en t ev rec tail root stack hp stop M He Hi P Entry)as Le.
destruct Entry as(entry&last&child&cr&cm&out&At&Run&Back&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low).
change(w2n hp<=scratchStart)in Hi.
assert(Change:exists a,w2n bs<=w2n a/\w2n a+8<=w2n hp/\memory last a<>memory entry a).
{ apply NNPP;intro No;apply Bad.
refine(Yggo pre t bs pl rows n bo arr tx log builder msg fence first hp stop
Ix Fields Marks H P Al(conj Le Max) (eq_trans Bs'(eq_sym Bs)) (eq_trans Ts'(eq_sym Ts))D B _).
intros a A Hole;rewrite(f_equal fst Back:memory t=memory last),(f_equal fst E:memory pre=memory en),<-(Low a ltac:(lia)).
apply NNPP;intro N;apply No;exists a;auto. }
destruct Change as(a&A&Hole&Diff).
exists entry,last,child,cm,cr,out,a,hp.
refine(conj At(conj Run(conj Back(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Q _)))))))))).
split.
- intros(_&addr&Slot&Miss);apply Diff.
pose proof(YdAD entry last child cm addr out(path_mapped _ _ _ _ M At)Ev Ptr Q Slot Miss Run)as Eq.
now rewrite(f_equal fst Eq:memory last=memory entry).
- refine(conj(eq_trans(Keys _(or_introl eq_refl))He)(conj Hi(conj A(conj Hole(conj Diff _))))).
rewrite(Keys _(or_intror(or_introl eq_refl))),<-(f_equal snd E:globals pre=globals en).
exact Bs.
Qed.
End Qbe3.
Module Qbe4.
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
Import QFa Qbd8 Qbe1 Qbe2 Qty QY QT Qap QaF QQ Qfq Qab Qack Qj4 QJ Qah QN Qks Qae Qea Qbe3 QbGJ QbFL QbG Qcx QG Qaj Qaa Qby Qf1 QZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yggr input ctxt s0 k op h en t bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yi(YaA op))h ->
(op=244 \/op=250) ->reached(Yi(YaA op))h Ybo en ->
~Yggp en t bs.
Proof.
intros D Site Op Path(entry&last&child&cm&cr&out&a&hp&At&Run&_&Active&Cur&Fr&Lo&Gap&Ptr&Q&_&Hp&Hi&Above&Below&Diff&Name).
pose proof(Yn _ _ _ _ _ _ Path At)as Reach.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yez input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yfej input ctxt s0 k(YaA op)h entry child bs hp a
D Site Kind Reach Active Fr Name Hp Hi Above Below)as Keep.
apply Diff.
assert(Link:Yaa(memory entry)child 112=cm).
{ unfold Yaa;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(Yfbz entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbe4.
Module Qbe5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbaj QT QU QbEY QaJ FrameIterationWork QbZ Qak Qf1 QbEV QQ Qbk QaE Qcr QJ Qac Qil QN Qat.
Import Qbd8 QjN QbV QY Qab Qbcu Q5T Qb0 Qau Qaa Qbd5 Qbe0 QbbN QbbD QbbM Qk7 Qks Qpa QEr Qbn Qah QbbI QaF.
Import QFa Qbd9 QfP Qbd6 BBCopy QkI.
Import Qbe3 QO7 Qfq Qar.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition switch_gap bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=let body:=Yi(YaA op)in
YCj bs tx msg fence first h/\~YCj bs tx msg fence first t/\
((op=244 \/op=250) ->exists value pre en mid,r=Some(panSem.Return value) /\
evaluate(YdM body,h)=(None,pre) /\Yy pre=Yy en/\
reached body h Ybo en/\Ymd en/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl y=Yl mid/\YgZJ bs tx msg fence first en/\
~YCj bs tx msg fence first mid/\~YgeB pre mid bs tx msg fence first/\
exists ev rec tail root stack pm,Yj en ev 112=panSem.Word pm/\YgZ9 en ev pm/\
Yaz en ev rec/\YaM pre ev rec tail/\
YgeN en mid ev rec tail root stack/\
YgeQ en mid ev rec tail/\YgeD en ev/\
~Ym7 pre mid bs tx msg fence first/\YnR mid/\Yggp en mid bs).
Lemma Yggs(origin s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->YkE origin ->Yl s=Yl origin ->Yet y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->(forall en,reached YU s Ybo en ->Y8 en) ->Yggk bs pl rows n bo arr tx log buf address msg fence first lo s ->Yx6 s y(YgZQ bs tx msg fence first y) ->Yx6 s y(switch_gap bs tx msg fence first y).
Proof.
intros M Meter Tick Post Arenas Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Old(conj Bad _));intro Op.
assert(Ready:forall pre result,evaluate(YdM(Yi(YaA(w2n b))),h)=(result,pre) ->YaX result ->YgZJ bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)as(ev&rec&Fr&Sep&_&Stack&_&_&_&New&_).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct(Gap Op)as[(v&Ret&pre&en&mid&flag&Pre&Data&R&Call&Recipient&Args&Loss)|
(exn&_& [(Early&Fail)|(pre&en&mid&Pre&_&_&_&_&_&Fail)])].
- destruct Loss as[Fail|(-> &Eq&Good&Lost)];[exact(False_rect _(Fail(Ready _ _ Pre Logic.I)))|].
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Pre Logic.I)as(ev&rec&Fr&Sep&Stack0&Stack&Slot&_&_&Prior&Log& (tail&root&stack&Chain&Nest& (hp&Hp&Tx&Msg&Hi&IxPre&OrderPre&Marks) &Start&Room) &Recover).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R))as Here.
pose proof(Yep pre en ev rec(eq_sym Data)Stack)as St.
assert(L:YoH en ev rec).
{ unfold YoH,Yj;rewrite<-(f_equal fst Data:memory pre=memory en);exact Log. }
pose proof(Ygdk en mid ev rec(proj1(path_mapped _ _ _ _ M Here)) (Arenas en Here)Fr Sep St L Args Call)as Push.
assert(C:YaM en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yie pre en ev rec _(eq_sym(f_equal fst Data)) (proj2(proj2 Chain))))). }
pose proof(YgeO en mid ev rec tail root stack C Nest(path_mapped _ _ _ _ M Here)
(Arenas en Here)Fr Sep St L Push)as Entry.
exists v,pre,en,mid;refine(conj Ret(conj Pre(conj Data(conj R(conj Args(conj Call(conj Eq(conj Good(conj Lost(conj(fun Sw=>Lost(Recover mid Sw))_)))))))))).
assert(Ev:YF h ev).
{ change(YF(Yl h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm&Ptr&To).
assert(Pm:Yj en ev 112=panSem.Word pm).
{ unfold Yj in Slot,Ptr|- *;rewrite<-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v(proj1(YqM origin h Meter(eq_trans E Tick))) (eq_trans Run(f_equal(fun a=>(a,t))Ret))R)as Fits.
exists ev,rec,tail,root,stack,pm.
refine(conj Pm(conj To(conj St(conj Chain(conj Entry(conj Active(conj Fits _))))))).
assert(BadHeap:~Ym7 pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(YgeT pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep(proj1(proj1 Good)ev(proj1(proj1 St)))Pm To Active Fits Heap). }
split;[exact BadHeap|].
destruct(evaluate_invariants _ _ _ _ Pre)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Call)as(D1&_&B1&_).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qbg.reached_byte_order _ _ _ _ R). }
split.
+exact(YgeU pre en mid ev rec tail root stack bs tx msg fence first hp(path_mapped _ _ _ _ M Here)Data D B Hp Tx Msg Hi Marks Entry BadHeap).
+exact(Yggq pre en mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ev rec tail root stack(path_mapped _ _ _ _ M Here)Data D B IxPre OrderPre Marks(YKV y mid _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Post)Entry BadHeap).
- exfalso;exact(Fail(Ready _ _ Early eq_refl)).
- exfalso;exact(Fail(Ready _ _ Pre Logic.I)).
Qed.
Import Qbe4 QG.
Definition remaining_launch bs tx msg fence first y op h t r:=
(op=240 \/op=245 \/op=241 \/op=242) /\YgZQ bs tx msg fence first y op h t r.
Lemma Yggt input ctxt s0 k(s y:S)bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YU s ->Yx6 s y(switch_gap bs tx msg fence first y) ->Yx6 s y(remaining_launch bs tx msg fence first y).
Proof.
intros D Iter(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad&Gap) &End).
assert(NotQuiet:~(w2n b=244 \/w2n b=250)).
{ intro Q.
destruct(Gap Q)as(v&pre&en&mid&_&_&_&R&_&_&_&_&_&_&ev&rec&tail&root&stack&pm&_&_&_&_&_&_&_&_&_&Change).
exact(Yggr input ctxt s0 k(w2n b)h en mid bs D(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path))Q R Change). }
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
split;[clear - Kind NotQuiet;lia|].
refine(conj Old(conj Bad _));intro Q;exact(False_rect _(NotQuiet Q)).
Qed.
End Qbe5.
Module Qbe6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbdp Qbdr QbbH QbbD QbbG Qoc Qbdt Qbdu QbbM Qx7 QT QaJ Qbg Qbp QJc QEe QRl QaN QQ Qbk Qab QJ Qac Qah QN Qks Qau.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Gap.
Context(bs tx msg fence first:word 64).
Local Abbreviation L:=(YCj bs tx msg fence first).
Local Abbreviation Ready:=(YgZJ bs tx msg fence first).
Definition Yggu(f:decl 64) (h t:S) (r:option(result 64)):Prop:=let body:=Yi f in let prefix:=before_mark Yb0 body in(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/
(exists pre,evaluate(prefix,h)=(None,pre) /\
(~Ready pre \/exists u target ev,caller_path Yb0 target u body h/\
Yy pre=Yy u/\Ready u/\YggM f h u t ev r)).
Lemma Yggv(start h t y:S)f r pl rows n bo arr log buf address lo:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->evaluate(Yi f,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yl z=Yl t/\
FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(Yv0,z)=(None,v) /\Yl y=Yl v)) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached(Yi f)h Ybo en ->Y8 en) ->
~L t ->~L y ->Yggu f h t r.
Proof.
intros Kind M Run End Post Arena Lost Bad.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(Ygg2 h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Exec&Data&Path&At&Bind&Exit&_)].
{ left;exists ex;auto. }
right;exists pre;split;[exact Exec|].
destruct(classic(Ready pre))as[Ok|No];[right|now left].
pose proof(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YgZK bs tx msg fence first pre u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old&ev&rec&Fr&Gap&Stack).
exists u,target,ev;refine(conj Path(conj Data(conj(conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack)))))_))).
assert(No:~Yv3 ev rec u last).
{ intro W;apply Bad.
destruct End as[(v&_&Eq)|(ex&z&v&_&Z&Err&Catch&Fin)].
- exact(YgZ7 start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))
(YwF ev rec u last y W(YJO ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))Old).
- exact(YggL start y bs pl rows n bo arr tx log buf address msg fence first lo Post
u last z v ev rec ex(YQ _ _ _ _ Bind Mu)Stack W(eq_trans Z Exit)Err Catch Fin Old). }
enough(YggM f h u last ev r)as(en&mid&val&Eq&Reach&A&G&Gen&E&Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
exact(YggP _ h u last ev rec M Fr Gap Stack No YBI Yu1 r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(YggP _ h u last ev rec M Fr Gap Stack No Yy5 cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
End Gap.
Import Qbe5 QbbN Qf1 FrameIterationWork Qaa.
Definition Yggw bs tx msg fence first y op h t r:=remaining_launch bs tx msg fence first y op h t r/\
((op=241 \/op=242) ->Yggu bs tx msg fence first(YaA op)h t r).
Lemma Yggx(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached YU s Ybo en ->Y8 en) ->
~YCj bs tx msg fence first y ->Yx6 s y(remaining_launch bs tx msg fence first y) ->Yx6 s y(Yggw bs tx msg fence first y).
Proof.
intros M Post Arena Bad(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run&Gap&End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Gap _)End))))))))).
intro Op.
pose proof(Yn _ _ _ _ _ _ Site Path)as At.
refine(Yggv bs tx msg fence first start h t y(YaA(w2n b))r pl rows n bo arr log buf address lo
_(path_mapped _ _ _ _ M At)Run End Post(fun en R=>Arena en(Yn _ _ _ _ _ _ At R))
(proj1(proj2(proj2 Gap)))Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qbe6.
Module Qbe7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL Qbd8 QbW2 QbbD Qtv Qr3 Q5T QbdI Qoc Qbdb QbdG QbW5 Q1z QbbY QbdH QRi QbdF QbY7 Q8O Qyq QbVo Qbd5 Qty Qdb Qar Qx7 QY QT Qb0 Qan QaJ FrameIterationWork Qap QbV Qbp QaF Qf1 Qaj Qwo QaD QoT Qbn Qk3 QQ QbO Qab Qai QJ Qac Qaa QN QG Qaz Qae Qea Qau.
Import QdC QbdY Qbdi Qbdc QbdS BBCopy QaN QbK.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yggy(s:S):Prop:=forall d op h pre r,reached YU s YA d ->Yl d=Yl s ->
(op=241 \/op=242) ->reached YA d(Yi(YaA op))h ->Yl h=Yl s ->evaluate(before_mark Yb0(Yi(YaA op)),h)=(r,pre) ->YaX r ->exists ev rec,YH ev/\w2n rec+104<=w2n ev/\
Yaz s ev rec/\Yaz pre ev rec/\
Yj pre ev 112=Yj s ev 112/\YeT s pre bs tx msg fence first/\
YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\
YCj bs tx msg fence first pre/\
(YgNj h pre ev/\Ybv pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\YoH pre ev rec/\
(exists tail root stack,YaM pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\Yj4 bs pl rows n bo arr tx log buf msg fence first pre)) /\
(forall target u t rv,caller_path Yb0 target u(Yi(YaA op))h ->evaluate(Yi(YaA op),h)=(Some(panSem.Return rv),t) ->YgfY u ev) /\
(forall t,YgeB pre t bs tx msg fence first ->YCj bs tx msg fence first t).
Lemma Yggz input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb1 x tx ->YCj bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->
(forall h,Yl h=Yl x ->Yd9 h) ->Yggy(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs Range
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjj start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfw input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YNW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qk3.YjS(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):Yj4 bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YC3(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygei(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygeh(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op Mh Eh H Arena Init Seed Target).
apply(Ygef(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Yged(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(Yga9(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTe(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(YgfU(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y8H(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YVI(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgYu(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y2e _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo L(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first.
exact(conj Tables(conj Journal(YgNu(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)))). }
split;[exact(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6M(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia. }
split.
{ intros target u t rv Path Run.
refine(Ygfp op h t u ev rv target Op Mh Fr Eh _ _(Range h H)Run Watch Path _).
- change(Yad(Yl h)ev);rewrite H;exact Buf.
- change(Y8(Yl h));rewrite H;exact Arena.
- intros next;exact(YgfR op h next u ev rec target Op(proj1 Mh)Fr Gap Sender). }
intro t.
exact(YgeC(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (YsI x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbe7.
Module Qbe8.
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
Import Qbd8 Qbcu QbW0 Q5T QPB QY QT Qb0 Qap QbV QaF QQ QbO QjN Qai Qj8 QdG QJ QaV Qac Qah Qaa QN QdC QG Qks Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygh0(pre en mid:S)ev rec tail root stack:mapped en ->Y8 en ->Yy en=Yy pre ->YH ev ->w2n rec+104<=w2n ev ->Yaz pre ev rec ->YaM pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YoH pre ev rec ->YgNd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YgeL false en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(Yep pre en ev rec Data Stack)as St.
assert(L:YoH en ev rec).
{ unfold YoH,Yj;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaM en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yie pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YgeM false en mid ev rec tail root stack C Nest M Arena Fr Sep St L(Ygdj false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
Lemma Ygh1 input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_frame_start)entry ->lower<=clock(snd(evaluate(Yi guestFn_frame_start,entry))) ->YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->YgeK false entry child cr msg ->reached(Yi guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->forall a,w2n cr<=w2n a ->YwM en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo(Rows&Order&_)R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(YaO _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
refine(Yg0X input ctxt s0 k lower en r last child msg D U P(Yn _ _ _ _ _ _ At R)Body ltac:(lia)_ Fr _ _ a ltac:(lia)_).
- change(YF(Yl en)child);now rewrite F.
- change(Yj(Yl en)child 112=panSem.Word msg);now rewrite F.
- destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&Tables&Journal&From&To&A&B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
+exact(Yel entry en _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)F)
(f_equal memaddrs F)(f_equal be F)Tables).
+unfold Yj;rewrite(f_equal globals F:globals en=globals entry),(f_equal memory F:memory en=memory entry);auto.
- rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
End Qbe8.
Module Qbe9.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAS QbAX QjA Qj8 QdG QG Qaf QJ SiteTracker QHG QaT QkT Qag Qaa Qnq QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Import QbAt QbAV QYG QaF QZ QcR QvF QdT QpW QsU QjW Qfb Qag.
Import lemmas.
Theorem Ygh2 input ctxt s0 k p q x args b ls rt ev floor addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yh ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->scratchStart<=w2n floor ->scratchStart<=w2n addr ->(w2n addr<=w2n floor \/w2n ev<=w2n addr) ->
(forall site caller actual,reached prologue p site caller ->YN site(strlit "emit_transfer_log")actual ->YgX caller ev floor) ->reached prologue p q x ->YN q(strlit "emit_transfer_log")args ->entry_call x(strlit "emit_transfer_log")args b ls rt ->Yod addr x b ls.
Proof.
intros D start C Root Ev Fr Low Scratch Above Live At Here Enter.
pose proof(YP _ _ C _ _ Root)as Cp.
refine(YfDI input ctxt s0 k prologue p q x args b ls rt addr D Root At Here(YP _ _ Cp _ _ At)Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(YcD u t _ _ _ _ _ r Cu ProofBatch0084.QpW.append_quiet Entry Run Flow)as(value& ->).
destruct(YfCq p u site xs Cp Visit Called)as(pr&caller&actual&locs&sh&Before&_&Call&E&Inner).
set(en:=set_locals locs(dec_clock caller))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:YgX en ev floor)by exact(Live pr caller actual Before Call).
destruct(YfFi input ctxt s0 k en u site xs ev floor D C(Yn _ _ _ _ _ _ Root To)Fr Fresh Low Inner Called)as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
destruct(ProofBatch0084.QpW.YfTH p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Visit))as Key.
destruct(Ydl u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.QbAt.decl eq_refl eq_refl)as(w& -> &Read&Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(Ydl u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.QbAt.decl eq_refl eq_refl)as(log&_&_&Log).
apply(YcMp(set_locals als(dec_clock u))t ev log l data(n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity)Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.
Import Qac QbS.
Import QaU QjA SiteTracker.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6g Q1j QYG Qw2 QdG QjW Qap QZ QG Qaf QJ Qao Qaa Qj8 QaF QN QT QQ Qbu.
 
Theorem paid_prologue_band input ctxt s0 k p z outcome child floor a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->YgX p child floor ->scratchStart<=w2n floor ->w2n floor<w2n child ->scratchStart<=w2n a ->
(w2n a<=w2n floor \/w2n child<=w2n a) ->evaluate(prologue,p) = (outcome,z) ->Yaf outcome ->lower<=clock z ->
(forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->forall w, (w=a \/w2n floor<w2n w) ->memory y w=memory x w) ->
(forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->memory y a=memory x a) ->memory z a=memory p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->YN site(strlit "emit_transfer_log")args ->YgX x child floor).
{ intros site x args At Call.
apply(YtJ p x child floor Record Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(YfGA p z a lower outcome(YP _ _ Code _ _ Root)Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold YGw,YbMk in Writer.
cbn[existsb]in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as[W| [W| [W|W]]];try discriminate W;apply bool_decide_spec in W;subst f.
- exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
- exact(Ygh2 input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
- exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.
End Qbe9.
Module QbeA.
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
Import Qbd8 QPy Q5T Qbd6 QbVw Qbcq Qbd5 QY QT Qd5 Qqy Qh5 QZ Qap QbV QaF Qaj QaP QbG QbER QQ Qab Qj4 QJ Qac Qaa QN QG QbFF QlO Qi1 Qks QIe Qa5 Qbe8 Qbe9 QjA QbX QbD Qai QdG Qj8 QbBF Qat QkT QU Qag Qcc Qci QgI QbBM QnA Qaf Qao QaU QbS Qbd9 Qbu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma Ygh3 input ctxt s0 k lower(s t:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->reached QG.entry_call(set_clock k s0)(Yi guestFn_frame_start)s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj s child 112=panSem.Word msg ->YgeK false s child cr msg ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return out),t) ->YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,YMU child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->Yj t cr i=Yj s cr i) /\
Yj t child 112=Yj s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->YfI5 child a ->forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=Yn _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yh)by exact(YP _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(YgX(Yl en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(Ygh1 input ctxt s0 k lower s en cr child msg D U P R
ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yh)by exact(YP _ _ Ce _ _ AtY).
assert(Target:b=Yhh)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfIL input ctxt s0 k site y args ls rt child a o v D(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y1O a Above)Eval Good). }
assert(Watch:forall a,YMU child cr a ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a/\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia. }
refine(Y0D s t child cr a out M Em Ev Cur Fr Gap _(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(Y72 child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YSY;[exact(Y72 child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Yfbo s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(Y0D s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
left;left;left;rewrite Yq by lia;lia.
- refine(proj2(Y0D s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem Ygh4 input ctxt s0 k lower(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->reached QG.entry_call(set_clock k s0)Ybo s ->YH ev ->w2n rec+104<=w2n ev ->YoH s ev rec ->YgeL false s t ev rec tail root stack ->YgeQ s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log(entry&final&child&cr&msg&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&Args&_&_&_&_&Tag&Chain&Nest&Up&Output&_).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(Ygh3 input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia)
(Yn _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E&C&Keep&Extra&Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YMU child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yq in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(YpA entry t child cr _ _(proj2(proj2 Chain)) (proj1(YpS _ _ _ _ _ Nest))Same).
- split.
+refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+split.
*refine(YgeA s entry t ev rec Up _).
apply(Ygdb entry t ev rec rec Fr0 Sep(N.le_refl _) (YSs _ _ _ _ Up Log)).
intros a H _;apply High;lia.
*split;[unfold Yj;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i&I& ->)|(i&I& ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yj;rewrite !High by(rewrite Yq by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End QbeA.
Module QbeB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbW0 QbW2 QbW1 QbbN QbbD Q7E Qbe6 Qbe7 QbbM Qbe5 Qbd5 Qx7 QT Qbp QaF Qf1 QaN QQ Qbk Qab QJ Qac Qah Qaa QN Qks.
Import Q5T QbeA Qbe8 Qbd9 Qbd8 Qai Qau FrameIterationWork QG QaV QbV QY Qb0.
Import Qbdc Qbd6.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition Ygh5 bs tx msg fence first y op(h t:S)r:Prop:=let body:=Yi(YaA op)in
remaining_launch bs tx msg fence first y op h t r/\
((op=241 \/op=242) ->exists pre u target ev en mid value,evaluate(before_mark Yb0 body,h)=(None,pre) /\
caller_path Yb0 target u body h/\Yy pre=Yy u/\
YgZJ bs tx msg fence first u/\r=Some(panSem.Return value) /\
reached body h Ybo en/\YF en ev/\Yy en=Yy u/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid/\Yl y=Yl mid/\
YEx u en/\(YgfY u ev ->YgeD en ev) /\YgNd en/\
(exists rec tail root stack,YaM pre ev rec tail/\
YgeL false en mid ev rec tail root stack/\YgeQ en mid ev rec tail) /\
~YgeB pre mid bs tx msg fence first).
Lemma Ygh6 input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YU s ->lower<=clock(snd(evaluate(YU,s))) ->
(forall en,reached YU s Ybo en ->Y8 en) ->mapped s ->Yggy bs pl rows n bo arr tx log buf address msg fence first lo s ->Yx6 s y(Yggw bs tx msg fence first y) ->Yx6 s y(Ygh5 bs tx msg fence first y).
Proof.
intros D start U P Iter Time Arenas M Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Rest _)End))))))))).
intro Op.
destruct(Gap Op)as[(ex&Early&Bad)|(pre&Exec&Cases)].
{ destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Early eq_refl)as(ev&rec&_&_&_&_&_&_&_&Now&_);exact(False_rect _(Bad Now)). }
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)as(ev&rec&Fr&Sep&Old&Stack&_&_&_&Now& (Input&_) &Log& (tail&root&stack&Chain&Nest&_) &_&Recover).
destruct Cases as[NotReady|(u&target&e&Origin&Data&Ready&en&mid&value&Ret&Reach&Act&Eq&Gen&Out&Addresses&Output)].
{ exfalso;apply NotReady;split;[exact Now|exists ev,rec;auto]. }
assert(Y:Yl y=Yl mid).
{ destruct End as[(v&_&F)|(ex&z&v&Err&_)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:YgNd en).
{ refine(YgNi _ _ _ _ _ _ Exec Reach Data(eq_trans Eq(eq_sym Data))Addresses _).
refine(YgNl h pre u ev(YaA(w2n b))target _(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))Fr _ Origin Input).
+destruct Op as[->| ->];[now left|now right].
+change(YF(Yl h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:Yy en=Yy pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:YF en ev).
{ unfold YF;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold YF in Act,A;rewrite A in Act;injection Act as<-.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Reach))as R.
pose proof(Ygh0 pre en mid ev rec tail root stack(path_mapped _ _ _ _ M R) (Arenas en R)Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(YaO _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(Ygh4 input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)Gen(Yn _ _ _ _ _ _ Iter R)Fr Sep _ Opened).
unfold YoH,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj1(proj2(proj2 Rest))).
exact(YgYs bs tx msg fence first mid t Out(Recover mid Sw)).
Qed.
End QbeB.
Module QbeC.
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
Import QmH Qbd9 Qbd8 QbbD Qbd6 QbW5 QbbI QbdA QIy Qb6 Qbcq Qbd5 Qty QY Qxy QZ Qap QbV QQ Qab Qah QoD Qm3 QN QkI Qae QFa QbW0 QRi QaF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma Ygh7(pre en t:S)ev rec tail bs pl rows n bo arr tx log buf msg fence first:Yy pre=Yy en ->YaM pre ev rec tail ->Yj4 bs pl rows n bo arr tx log buf msg fence first pre ->YgNd en ->YgeQ en t ev rec tail ->YgeD en ev ->Ym7 pre t bs tx msg fence first ->YgeB pre t bs tx msg fence first.
Proof.
intros Data Chain Tables(bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &builder&anchor&fence' &first' &sender&recipient&Index&Journal&From&To&_&Key)
(child&cr&cm&Now&Tag&Up&Slot&Args&Low&High&Out)Fits(Pres&Msg&Marks).
destruct(proj1(proj1(proj1 Tables)))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
destruct(proj1 Index)as(hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Other&_).
rewrite(f_equal snd Data:globals pre=globals en),Other in Bs;injection Bs as ->.
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YAI,Ypo,record_words,Yj.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj(proj2(Args sender recipient From To))(conj Key(or_intror _)))).
rewrite Yq by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End QbeC.
Module QbeD.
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
Import QFa QbW0 QPy QeH QY QT Qag QZ Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae Qbo QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma Ygh8(pre en entry:S)cm bs pl rows n bo arr tx log builder msg fence first:mapped en ->Yy en=Yy pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybo en(Yi guestFn_frame_start)entry ->
(forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YgNd en ->Ybv pre bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Ym7 pre entry bs tx msg fence first/\
Ybv entry bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
exists sender recipient,Yj entry cm 16=panSem.Word sender/\Yj entry cm 32=panSem.Word recipient/\
YcL bs sender/\YcL bs recipient.
Proof.
intros M E D B Reach Keys Low Args(bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &builder' &anchor&fence' &first' &sender&recipient&Index&_&From&To&A&C)
(R&Ix&Fld&Links)J.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
destruct(proj1 Index)as(hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Other&_).
rewrite<-(f_equal snd E:globals en=globals pre),Other in Bs;injection Bs as ->.
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I;rewrite(Keys _ I);now rewrite(f_equal snd E:globals en=globals pre). }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a).
{ intros a H;rewrite(Low a ltac:(lia));now rewrite(f_equal fst E:memory en=memory pre). }
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(Yse pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yi0 pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[QaW.tx_rows List.In];tauto.
- split;[exact Tables|split].
+assert(Q:keeps_key(strlit "journal")Ydm Ybo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 M)Q Reach)),
(f_equal snd E:globals en=globals pre);exact J.
+destruct(Args sender recipient From To)as(Snd&Rec).
exists sender,recipient;auto.
Qed.
End QbeD.
Module QbeE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEy Qey QFa QbYk QbYZ QPB QKp QgK QeH QY QT Qag Qav QcR QZ Qap Qbg QaT QaF Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QaU QQ QbS Qa6 Qab Qai Qbl Qc9 QdT QdG QzQ Qaf Qao Qts QJ Qaa QN Qaq QdC QG Qaz Qbv QaW.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
 
Theorem Ygh9 input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->YcL bs sender ->YcL bs recipient ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Ybv t bs pl rows n bo arr tx log builder anchor fence first/\
Ym7 en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Qey.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPB.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
destruct(YgUe input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables&Cov).
split;[exact Tables|].
split.
- intros owns R.
pose proof(YuW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
exact(proj1(proj2(YDK en m t block tx anchor fence first Pre Cov)owns R)).
- split.
+intros i I.
assert(Cell:YB anchor 176(anchor+n2w i)%w).
{ unfold YB;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold Yj;rewrite<-(f_equal fst Same:memory m=memory en).
exact(proj2(YgUH input ctxt s0 k m t v lower _ block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Cell)).
+destruct Tables as(_&_&_&Fields).
split;apply Fields;cbn[QaW.tx_rows List.In];tauto.
Qed.
End QbeE.
Module QI1.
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
Import QFa QbW0 QPy QeH QY QT Qag QZ Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae Qbo QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Definition Yxr(x:S):Prop:=Tables x/\Heap x.
Lemma YO0(x y:S):Yl y=Yl x ->Yxr x ->Yxr y.
Proof.
intros E(Tx&R&K&Links).
pose proof(Yel x y _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)Tx)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(Ya4 x y _ _ _ _ _ E owns(R owns Init)).
- split.
+intros i I;unfold Yj;rewrite(f_equal memory E:memory y=memory x);exact(K i I).
+destruct Ty as(_&_&_&Fields);split;apply Fields;cbn[QaW.tx_rows List.In];tauto.
Qed.
Lemma YghA input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo en ->Yy en=Yy pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybo en(Yi guestFn_frame_start)entry ->
(forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YgNd en ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yj entry child 112=panSem.Word cm ->reached(Yi guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->lower<=clock(snd(evaluate(prologue,p))) ->Yxr p/\
forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Yxr t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Ygh8 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YO0 entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp&R&K&Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(Ygh9 input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)A C site s args body ls rt
Reach Here Enter outcome t Run Good)as(Tt&Rt&Kt&Lt).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
End Prologue.
End QI1.
Module QbeF.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YghB(x y:S)hp stop:Ready x ->table_heap_frame x y hp stop ->Ready y.
Proof.
intros((R&Ix&Fld&Links) &Own&K&_)Frame.
pose proof(Yse x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop R Ix Fld Links Frame)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(Ytw x y _ _ _ _ _ _ _ _(Own owns Init)Frame).
- split.
+intros i I;rewrite<-(K i I).
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&Size&High&_).
destruct Frame as[H _ _ _ _ _ _ _ W].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply W;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Ty as(_&_&_&Fields);split;apply Fields;cbn[QaW.tx_rows List.In];tauto.
Qed.
Lemma YghC input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->YgX x child floor ->Ready x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOd x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YghB x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(YZl input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End QbeF.
Module QbeG.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ Qd2 Qf5 QlO Qgx QbAF QxC QbeF QbG Qe5 Qcc QcZ Q1t QIN Qaf QbD Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YghD(x y:S)ev rec:Ready x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YdAE ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,YeF ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
refine(YghB pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R _).
constructor;first[assumption|idtac].
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yz)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YghE(s t:S)ev rec ret:mapped s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->Ready z) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YTE _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YO0 pre bs pl rows n bo arr tx log builder msg fence first z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YO0 pre bs pl rows n bo arr tx log builder msg fence first u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(YghD st u ev rec(YO0 pre bs pl rows n bo arr tx log builder msg fence first z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YO0 pre bs pl rows n bo arr tx log builder msg fence first last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJV _ _ _ _ R Tail)as(G&W).
refine(YghD before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End QbeG.
Module QbeH.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ QbeF Qe0 Qw2 Q5J Qj8 QYG QkT QjW Qaf QcR QdT Qfb Qci Qbu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YghF:Yeh YGw prologue=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YghG(x y:S):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Ready x ->Ready y.
Proof.
intros E D B Init.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(YghB pre bs pl rows n bo arr tx log builder msg fence first x y hp hp Init _).
constructor;first[assumption|unfold Yo;rewrite G;exact Ptr|exact(conj(N.le_refl _)Lim)|now rewrite G|intros;now rewrite(f_equal fst E:memory y=memory x)].
Qed.
Lemma YghH input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->YgX p child floor ->
(forall w,w2n floor<w2n w ->YwM p w) ->Ready p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Ready t) ->
(forall site args,YN site(strlit "run_precompile")args ->YcF prologue p Ready site(strlit "run_precompile")args) ->Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YghF as Check.
refine(Yux prologue p Ready YghG YGw _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3D f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgX x child floor).
{ apply(YtJ p x child floor Fr Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YghC pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F(YO0 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl Prev)Body).
Qed.
End Prologue.
End QbeH.
Module QbeI.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ Qad Qbd QakO Qd6 Qmj QaQ QlH Qea Qbq Qaq Qa9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YghI(x y:S)hp stop:Ready x ->Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Ready y.
Proof.
intros(((h&old&fresh&warm&L) &Ix&Fld&Links) &Own&K&_)H P Al Span BG TG D B Keep.
pose proof L as(Ptr&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(C:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a A;exact(Keep a(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)). }
assert(Cold:forall a,Yh8 bs tx msg(old++fresh)a ->memory y a=memory x a).
{ intros a A;apply C;exact(YdgL bs tx msg old fresh warm a A). }
pose proof(YdgJ x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm)as Field.
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
assert(Post:forall spec,List.In spec tx_rows ->Yf1 y tx spec).
{ intros spec I.
destruct(Links spec I)as(q&row&Q&Slot&Row).
unfold Yo in Q;rewrite H in Q;injection Q as<-.
destruct(Ybn x tx _ _ spec Tx I)as(_&item&_&_& ((Dom&_) &_)).
destruct(Field false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B Cold)as((_&Slt) &R).
exists stop,row;auto. }
split.
- split.
+exists stop,old,fresh,warm;exact(YqZ x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C).
+split.
*destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Field false(Build_record_table 8 20 24 32)a L(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(proj1 Span)D B Cold)as(As&Ar).
destruct(Field true _ b L Bin ltac:(change(72+8<=80);lia)Sb Rb(proj1 Span)D B Cold)as(Bs&Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))].
*split;[|exact Post].
apply(YhK x y tx Fld);intros spec I;pose proof(Fit spec I).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+intros owns R;exact(YZM x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C owns(Own owns R)).
+split;[|split;apply Post;cbn[tx_rows List.In];tauto].
intros i I;rewrite<-(K i I);apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
End Prologue.
End QbeI.
Module QbeJ.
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
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby QZ Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QbFQ Qan QiF QIK QbFU QJJ.
Local Opaque evaluate.
Import Qq6 Qag QbFV.
Import QbFZ Qbi Qa7 Qm2 QaT QbFa QbFe QY2 QbX QbFh QbFi Qbt QAg QAz QbFn QbFo QbFp QbFu QbFx QbFv QrB QbFy QbG1 QJo QbG8 QbG7 QbB6 QbGF QFq QbGH QbGG QbFb QbGB QbGI.
Import QbGJ Qey QdG Qts.
 
Theorem YghJ input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue s ->reached prologue s Yhh head ->YF head child ->YH child ->FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->Yo head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(Yhh,head)=(r,t) ->Yaf r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Name Ptr High Above Bound Run Flow.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbFa.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Qey.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc4 Yd4 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YfcV input ctxt s0 k st D InitAt)as(base&Bs&Front&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YG4 head(w2n a)).
{ refine(YfcI _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YP _ _ C _ _ Root)as Code.
refine(YfGF head t r(YiE a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yfc0 head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qci.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qci.bodyof name=QgC.bodyof name)by(unfold Qci.bodyof,QgC.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yo z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeQq handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YG4 handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(Yn _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YL5 p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQo input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yi guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc5 head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yhh)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTo input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfcJ head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YD8 head h x pad)by exact RG.
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yi guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfcG head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Ye0(QgC.bodyof b2R)handler a).
{ refine(Yfcr head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfcy name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
destruct(YeQy input ctxt s0 k st _ head D InitAt ToHead)as(ws&digitBase&Ws&Bs' &Fit).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as<-.
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.QbGJ.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfdB YfdF kzg_in head actual als art child a(proj1 kzg_check)YfdG M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdZ head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdl head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQs input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfdx head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfeF head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH4 input ctxt s0 k p head D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head)
(call_child p head _ actual _ als art Called Enter))VisitZ).
- destruct(Yfeg input ctxt s0 k st D InitAt)as(headerBase&Bs' &hdr&Header&Limit).
rewrite Bs in Bs';injection Bs' as<-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yal _ _(YGJ _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfea head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkL;lia. }
assert(Full:Ye0(QgC.bodyof name)handler a).
{ refine(Yfcw head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbeJ.
Module QbeK.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ QbeF Qe0 Qw2 Q5J Qj8 QYG QkT QjW Qaf QcR QdT Qfb Qci Qbu QbeI QbeJ QRP QgI Qcs Qco Qav QfX Qc9 QvJ Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YghK input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->forall site args,YN site(strlit "run_precompile")args ->YcF prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YYn x y(strlit "run_precompile")args Yhh ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:Ygg en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yae _ _ _ D)as Base.
assert(Pure:Yhm Yhh=true)by(vm_compute;reflexivity).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)
(Yhh,en)Hit Pure _ _ Run(YZt r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YghI pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yar _ _(proj1 block_pointer_after_init)(Yhh,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yar _ _(proj1 message_transaction_pointer)(Yhh,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(YghJ input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End QbeK.
Module QbeL.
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
Import QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ Qd2 Qf5 QlO Qgx QbAF QxC QbeF QbG Qe5 Qcc QcZ Q1t QIN Qaf QbD Qad QbeG QbeH QbeK Qbd8 Qbe8 QaV QjW Qbu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YghL input ctxt s0 k lower(en t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo en ->Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybo,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YgNd en ->YgeL false en t ev rec tail root stack ->memaddrs t=memaddrs en ->be t=be en ->Ready t.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&_&_&_&_&_&_&_&_&_&Keys&Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
apply(YghG pre bs pl rows n bo arr tx log builder msg fence first final t End(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(YghE pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(YghA pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(YghH pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move(YghK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(YgX(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Ygh1 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
End QbeL.
Module QbeM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbW0 QbW2 QbW1 QbbN QbbD Q7E Qbe6 Qbe7 QbbM Qbe5 Qbd5 Qx7 QT Qbp QaF Qf1 QaN QQ Qbk Qab QJ Qac Qah Qaa QN Qks.
Import Q5T QbeA Qbe8 Qbd9 Qbd8 Qai Qau FrameIterationWork QG QaV QbV QY Qb0.
Import QbeB QbeC QFa Qbd6 QRi Qae Qbdc QbeL Qar Qaj Qao Qbg.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YghM bs tx msg fence first y op(h t:S)r:Prop:=
(op=240 \/op=245) /\YgZQ bs tx msg fence first y op h t r.
Lemma YghN input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YU s ->lower<=clock(snd(evaluate(YU,s))) ->Yggy bs pl rows n bo arr tx log buf address msg fence first lo s ->Yx6 s y(Ygh5 bs tx msg fence first y) ->Yx6 s y(YghM bs tx msg fence first y).
Proof.
intros D start U P Iter Time Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(proj2 Rest))End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre&u&target&ev&en&mid&value&Exec&Origin&Data&Ready&Ret&Reach&Act&Eq&Gen&Out&Y&Addresses&Output&Rows&Switch&Bad).
destruct Switch as(rec&tail&root&stack&Chain&Entry&Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)as(e&c&_&_&_&Stack&_&_&_&_& (_&Indexed&Journal&Low) &_&
(l&a&j&_&_&hp&_&_&_&_&Tables) &Bound&_).
assert(Same:e=ev).
{ assert(A:YF pre e)by exact(proj1(proj1 Stack)).
unfold YF in A;rewrite(proj1 Chain)in A;now injection A. }
subst e;rewrite Ret in Run.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Reach))as R.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre).
{ rewrite Dp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(proj2(YghL pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
input ctxt s0 k lower en mid ev rec tail root stack D U P(Yn _ _ _ _ _ _ Iter R)
(eq_trans Eq(eq_sym Data))De Be(N.le_trans _ _ _ Time(YaO _ _ _ _ R))Low Indexed Journal
Rows Entry Dt Bt))as Heap.
apply Bad.
exact(Ygh7 pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first(eq_trans Data(eq_sym Eq))Chain Tables Rows Active(Output(Bound target u t value Origin Run))Heap).
Qed.
End QbeM.
Module QbeN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbW0 QbW2 QbW1 QbbN QbbD Q7E Qbe6 Qbe7 QbbM Qbe5 Qbd5 Qx7 QT Qbp QaF Qf1 QaN QQ Qbk Qab QJ Qac Qah Qaa QN Qks.
Import Q5T QbeA Qbe8 Qbd9 Qbd8 Qai Qau FrameIterationWork QG QaV QbV QY Qb0.
Import QbeB QbeC QFa Qbd6 QRi Qae Qbdc QbeL Qar Qaj Qao Qbg.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbeM Q0m.
Definition YghO bs tx msg fence first op(h t:S)r:Prop:=YCj bs tx msg fence first h/\~YCj bs tx msg fence first t/\
((op=240/\creation_trace h t false r) \/ (op=245/\creation_trace h t true r)).
Lemma YghP(s y:S)bs tx msg fence first:mapped s ->Yx6 s y(YghM bs tx msg fence first y) ->Yx6 s y(YghO bs tx msg fence first).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Op&Good&Bad&_) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
refine(conj Good(conj Bad _)).
destruct Op as[Op|Op];rewrite Op in Run.
- left;exact(conj Op(YPv h t false r Mh Flow Run)).
- right;exact(conj Op(YPv h t true r Mh Flow Run)).
Qed.
End QbeN.
Module QbeO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbW0 QbW2 QbW1 QbbN QbbD Q7E Qbe6 Qbe7 QbbM Qbe5 Qbd5 Qx7 QT Qbp QaF Qf1 QaN QQ Qbk Qab QJ Qac Qah Qaa QN Qks.
Import Q5T QbeA Qbe8 Qbd9 Qbd8 Qai Qau FrameIterationWork QG QaV QbV QY Qb0.
Import QbeB QbeC QFa Qbd6 QRi Qae Qbdc QbeL Qar Qaj Qao Qbg.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbeM Q0m.
Import Qbdo QbeN QHs QYH QbZ Qkd QbEZ QaN QaJ FrameIterationWork.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition YghQ(s h t:S)second r:Prop:=exists pre u ls rt mid,evaluate(creation_prefix second,h)=(None,pre) /\Yy pre=Yy u/\
caller_path Yjk(YCd second)u(creation_body second)h/\
QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt/\
reached(creation_body second)h YbF(set_locals ls(dec_clock u)) /\
Y1c u(set_locals ls(dec_clock u))mid t r/\
Ygfz bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.
Definition YghR(s:S)op(h t:S)r:Prop:=YCj bs tx msg fence first h/\~YCj bs tx msg fence first t/\
((op=240/\YghQ s h t false r) \/ (op=245/\YghQ s h t true r)).
Lemma YghS(s y:S):creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->Yx6 s y(YghO bs tx msg fence first) ->Yx6 s y(YghR s).
Proof.
intros Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached YA(Ybk(Ya0 s)pc)(creation_body second)h ->creation_trace h t second r ->YghQ s h t second r).
{ intros second Hit[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Origin&Enter&Root&Outcome)].
- destruct(Setup _ second _ _ _ Site eq_refl Hit E Early eq_refl)as(ev&rec&_&_&_&_&_&_&_&Ok&_).
contradiction.
- exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome(Setup _ second _ _ _ Site eq_refl Hit E Exec Logic.I))))))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Path.
- left;exact(conj Op(Step false Path Trace)).
- right;exact(conj Op(Step true Path Trace)).
Qed.
End Loss.
End QbeO.
Module QbeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZc QbbS QHs Q0m Qbdo QbeO QbbN QbbD QTl Qkd QbD QaF QYH QaN QQ Qbk Qab QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(Ygfz bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YCj bs tx msg fence first).
Definition YghT(s h t:S)second r:Prop:=exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en/\
caller_path Yjk(YCd second)u(creation_body second)h/\
QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt/\
reached(creation_body second)h YbF en/\Y1c u en mid t r/\
Ready s h pre second/\evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ev,YF pre ev ->YgZs en mid ev bs o).
Lemma YghU(s h t:S)second r:mapped h ->~Launch t ->YghQ bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->YghT s h t second r.
Proof.
intros M Bad(pre&u&ls&rt&mid&Exec&_&Path&Entry&Site&Out&Setup).
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yz0 _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_&
(tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YgYs bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- exfalso;apply Bad;exact(YgYs _ _ _ _ _ en t(eq_trans(Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgZt en mid ev msg bs o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
Definition YghV(s:S)op(h t:S)r:Prop:=Launch h/\~Launch t/\
((op=240/\YghT s h t false r) \/ (op=245/\YghT s h t true r)).
Lemma YghW(s y:S):mapped s ->Yx6 s y(YghR bs pl rows n bo arr tx log buf address msg fence first lo s) ->Yx6 s y(YghV s).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
destruct Cases as[(Op&Trace)|(Op&Trace)].
- left;exact(conj Op(YghU s h t false r Mh Bad Trace)).
- right;exact(conj Op(YghU s h t true r Mh Bad Trace)).
Qed.
End Loss.
End QbeP.
Module QbeQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI QZc QT QU Qkd Qax QbU QaO QaN Qbk QJ QN QfY QbRO.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Fixpoint preserves_to(mark:prog 64->bool)k p:bool:=if mark p then true else match p with|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) &&preserves_to mark k q|Seq a b=>framed k a&&preserves_to mark k b|_=>false end.
Lemma path_local mark target(t:S)p s k:caller_path mark target t p s ->preserves_to mark k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First&Rest);rewrite(IH Rest).
- exact(unshadowed[k]name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
- exact(Ybi k a First st mid None Step Logic.I).
- exact(unshadowed[k]name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
Qed.
Definition YghX:=Eval vm_compute in grow_bad gc_m2[]20.
Definition YghY f:=negb(Ydx YghX f).
Lemma YghZ:forallb(YaG gc_m2 YghY)(functions guestAst)=true/\
checked_spine gc_m2 YghY after_sender=true/\gc_m2 gc_t2=true/\
preserves_to gc_m2(strlit "sender_address")after_sender=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygha(x z t:S)ls rt val addr:code x=Yh ->QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
code post=Yh ->reached after_sender post gc_t2 t ->Ya t(strlit "sender_address")addr.
Proof.
intros C(vs&Args&Look&_)Key post Cp To.
destruct YghZ as(Closed&Spine&Mark&Prefix).
pose proof(YUs _ _ Closed _ Spine post t _ Cp To Mark)as Path.
pose proof(path_local _ _ _ _ _ _ Path Prefix)as Keep.
unfold Ya;rewrite Keep;unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(m& -> &L&_).
unfold Ya in Key;cbn[set_locals locals]in Key;rewrite L in Key;injection Key as ->.
cbn[sender_args extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "sender_address"))eqn:W in Args;[injection Args as ->;exact W|discriminate Args].
Qed.
End QbeQ.
Module QB9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QMK QZc QNP QT QU Qkd QaF QCF QQ Qfb Qbk QJ Qac Qbm QN.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition YZW:prog 64:=panLang.Call(Some(None,None))(strlit "increment_nonce")sender_args.
Definition nonce_tail(hit:bool):=if hit then match gc_col with Seq _ q=>q|_=>panLang.Skip end else
match YcT with Dec _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YMS(hit:bool):=Seq YZW(nonce_tail hit).
Lemma Yghb(s t:S):evaluate(gc_col,s)<>(None,t).
Proof.
intro E.
change(evaluate(YMS true,s)=(None,t))in E.
do 4(lazymatch type of E with evaluate(?p,?u)=_=>let a:=fresh in let b:=fresh in
destruct(seq_split _ _ _ _ _ E)as[(a&_&b)|(Bad&_)];[clear E;rename b into E|contradiction]end).
lazymatch type of E with evaluate(_,?u)=_=>change(evaluate(panLang.Return(panLang.Const(n2w 0)),u)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma Yghc(s t:S)r:
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(gc_t2,s)=(r,t) ->
(reached gc_t2 s(YMS true)s/\evaluate(YMS true,s)=(r,t)) \/
(reached gc_t2 s YcT s/\evaluate(YcT,s)=(r,t)).
Proof.
intros F E;rewrite(proj2 gc_cut2)in E|-*.
destruct(seq_split _ _ _ _ _ E)as[(m&Guard&Tail)|(_&Guard)].
- pose proof(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)YcT)s)(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(Yghb s m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-.
right;exact(conj R Tail).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]eqn:C in Guard;try solve[destruct F as[(v& ->)|(v& ->)];discriminate Guard].
destruct(negb _)eqn:B in Guard;[|rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;destruct F as[(v& ->)|(v& ->)];discriminate Guard].
left;split;[|exact Guard].
pose proof(branch_run gc_c2 gc_col panLang.Skip s w C)as Step;rewrite B in Step.
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)YcT)s)(seq_left_run _ _ _))Step).
Qed.
Lemma nonce_route(s t:S)ev r:mapped s ->YF s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(gc_t2,s)=(r,t) ->exists hit u last,reached gc_t2 s(YMS hit)u/\gas_step s u ev/\YZz s u/\
evaluate(YMS hit,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M A F E.
destruct(Yghc _ _ _ F E)as[(Site&Done)|(Site&Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj Done eq_refl))));repeat split;intros;reflexivity. }
set(slot:=match YcT with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcT with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YMS false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YMS false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s(Seq store(YMS false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:Ygaj ev store)by(apply Ygam;vm_compute;reflexivity).
assert(L:YZz s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u&Write&Tail)|(Bad&Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step&Loc).
exists false,u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj Tail eq_refl)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0& ->)|(v0& ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0& ->)|(v0& ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
Lemma Yghd(u last:S)hit addr o:mapped u ->Ya u(strlit "sender_address")addr ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YMS hit,u)=(o,last) ->exists en fin rv after,reached(YMS hit)u(Yi guestFn_increment_nonce)en/\
Yl en=Yl u/\Ya en(strlit "addr")addr/\
evaluate(Yi guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\locals after=locals u/\
reached(YMS hit)u(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,last).
Proof.
intros Mu Key Flow Run;unfold YMS in Run.
destruct(seq_split _ _ _ _ _ Run)as[(after&Call&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold YZW in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(YjE(YZW,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yc5 u after None _ _ Call)as(pc&l&sh&rv&fin& (vs&Args&Lookup&Tick) &Body&Out&Loc).
assert(Enter:QJ.entry_call u(strlit "increment_nonce")sender_args pc l sh)by(exists vs;auto).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mu),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin,rv,after end.
refine(conj _(conj eq_refl(conj eq_refl(conj Body(conj Out(conj Loc(conj _ Tail))))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter].
- eapply reached_child;[apply reached_root|apply seq_right_run;exact Call].
Qed.
End QB9.
Module QbeR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbeQ QbcB Qbbp QMK QZc QB9 Q1z QIy Qar QY QT QU Qap Qm5 QaD QQ Qab QJ Qac Qaa QaR QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yghe(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yi guestFn_increment_nonce)en/\
Ya en(strlit "addr")addr/\YcL bs addr/\
Live ev rec(ev+n2w 112)%w en/\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yi guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\
Ya after(strlit "sender_address")addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem Yghf(x z last:S)ls rt val addr ev rec ca o:code x=Yh ->QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->YcL bs addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygbf s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->Yghe post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(Ygha x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Yghd u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YQP p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj Key(conj Le(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QbeR.
Module QbeS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFa QbYj QbYX Q1z Qyq Qty Qar QT QCZ QU QaJ QZ QCC Qm5 QaD QQ Qa6 QJ QN Qaq QdC QG QaW.
Import Qap Qb0 QkC QFy Qa2 ProtectedGlobal.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Example commit_keys:forallb(fun key=>call_global_check key(preserves_key key 14)
(Yi guestFn_modify_state_commit))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_commit input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_modify_state_commit)u ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->YcL bs addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->Ybv t bs pl rows n bo arr tx log builder msg fence first/\
Yaz t ev rec/\
Ym7 u t bs tx msg fence first/\
(forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After(ws&item&L&_&_&_&_&_&_&Seed)Fr Gap M Arg Key(((_&Stack&_) & ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_)Run.
pose proof(Rows L Seed)as At.
destruct(Y4d u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
destruct At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Range:YoB tx addr).
{ destruct Key as[Low|Hi];[left;lia|now right]. }
destruct(YgUE u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgUc u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)as Cov.
refine(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(YJy u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(YbI key _(Ybx key 14)_(Check key I)u t _(proj1 M)Run).
- destruct(YeX u ev rec Stack)as(sp&_&Low&Cap').
intros q BoundQ;apply High;lia. }
split.
- intros owns R;exact(proj1(proj2 Cov owns R)).
- split.
+intros i I;apply Message;unfold YB;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+split;apply NewLinks;cbn[QaW.tx_rows List.In];tauto.
Qed.
End Loss.
End QbeS.
Module QbeT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QZ QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN Qait.
Import Parameters.
Import QSa QaO.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yi guestFn_increment_nonce).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Y50:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YA8 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YCn a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YA8 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YCn a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.
Local Opaque evaluate Yh.
Theorem Yghg {F}(s t:state 64 F)ret addr:mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached nonce_body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->exists en loaded value u last v hp next,reached nonce_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
reached nonce_body s commit u/\Ya u(strlit "addr")addr/\fresh_output loaded u hp next/\table_heap_frame loaded u hp next/\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros Map Addr Position Run.
rewrite Y50 in Run.
destruct(YRv _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y50;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(QbI.Yd2 _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
destruct(Position _ _ _ ReadAt eq_refl(Arg addr Addr)ReadRun)as(hp&Heap&Align&Cap).
destruct(YaD nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydd2 before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
destruct(YaD nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaD nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Ypj in End;subst finish.
destruct(Yc5 updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yaj updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybi _ nonce_store eq_refl _ _ _ Store Logic.I),
(Ybi(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybi _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yz=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
exists(set_locals ls(dec_clock s)),loaded,value,(set_locals ls'(dec_clock updated)),last,v,hp,(Yab hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj(Arg addr Addr)(conj ReadRun(conj AtCommit(conj(CommitArg addr Addr)(conj _(conj _(conj Body _))))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+exact OldPtr.
+change(Yo updated(Yab hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+exact Al.
+exact Span.
+intros key Ne;change(FLOOKUP(globals updated)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+exact(eq_trans D Domain).
+exact(eq_trans B Byte).
+intros a _ Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
+exact High.
- change(table_heap_frame loaded(set_locals ls'(dec_clock updated))hp(Yab hp(n2w 56))).
constructor.
+exact OldPtr.
+change(Yo updated(Yab hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+exact Al.
+exact Span.
+change(FLOOKUP(globals updated)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+change(FLOOKUP(globals updated)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+exact(eq_trans D Domain).
+exact(eq_trans B Byte).
+intros a Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
- change(Yl saved=Yl last);exact Exit.
Qed.
Theorem Yghh {F}(s t:state 64 F)ret addr:mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached nonce_body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->exists en loaded value u last v hp next,reached nonce_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
reached nonce_body s commit u/\Ya u(strlit "addr")addr/\fresh_output loaded u hp next/\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros M A R Run.
destruct(Yghg s t ret addr M A R Run)as(en&loaded&value&u&last&v&hp&next&Path&E&Arg&Read&Visit&Key&Fresh&_&Body&End).
exists en,loaded,value,u,last,v,hp,next.
exact(conj Path(conj E(conj Arg(conj Read(conj Visit(conj Key(conj Fresh(conj Body End)))))))).
Qed.
End QbeT.
Module QbeU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QkL QCV QSa Qbbt QbbE QbeT QHV Q1z QbbY Qyq Qar QT QU Qb0 Qan Qap Qm5 QaD QgB QQ Qa6 QSw Qai QJ QaV Qac Qah Qaa QaR QN QkC QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem nonce_read input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yi guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->mapped x ->Ya x(strlit "addr")addr ->YcL bs addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yi guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\
Live ev rec a u/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yi guestFn_get_account)g ->Yl g=Yl x ->Ya g(strlit "addr")addr ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\YeT g z bs tx msg fence first/\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
assert(KeyArg:Yd6 g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgTf input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaO _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Yf5 g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y6T input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yghh x t rv addr M Arg _ Run)as Case.
2:destruct Case
as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(Yhg x g bs tx msg fence first owns E R))as(more&Rz&Ext).
exists u,last,v.
refine(conj At(conj Key(conj Finish(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))).
destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QbeU.
Module QbeV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB QbbG QB9 QIy QqV Qb0 QZ Qap QaL QaG QbU Qak QbDI Qqv QQ Qfb Qhy Qrq QN QbDM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example collision_shape:nonce_tail true=Seq(YuF 184 "create_gas")(Seq YpL YIX).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeH YpL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yghi(s t:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(YuF 184 "create_gas",s)=(None,t) ->Yv3 ev rec s t.
Proof.
intros Fr Gap Q Run.
pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj2(Ybl _ _ _ _ Run))as Gl.
pose proof Run as E;unfold YuF in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ya9(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAq[184] (Yfs(strlit "ev")184)
(Op asm.Add[Ya9(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)as(i&scalar& [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbK _ _ _ _ _ _ A V Run)))as Keep.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<=96 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;pose proof(w2n_lt ev);lia).
assert(R:record_words s t rec).
{ intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Ro,Off in Eq by lia;lia. }
refine(conj(conj _ _) (conj _(conj _(conj D(conj B(conj _ _)))))).
- refine(YfYW s t ev rec Fr Gap _ _ _ Q).
+intros;rewrite Gl;reflexivity.
+intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
+intros i I;exact(R i ltac:(lia)).
- intros a([(i&I& ->)|Hi] &_);[exact(R i ltac:(lia))|].
apply Keep;intro Eq;subst a;rewrite Off in Hi by lia;lia.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- intros i I;exact(R i ltac:(lia)).
- now rewrite Gl.
- intros a H;apply Keep;apply Yqj;[exact Fr|lia|lia].
Qed.
Theorem Yghj(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->Yv3 ev rec s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(YuF 184 "create_gas",s)=(None,u) /\
evaluate(YpL,u)=(None,v) /\evaluate(YIX,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaD(YuF 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD YpL _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YFL(YuF 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFL _ _ u t ex(proj1(YQ _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YQ _ _ _ _ A M)as Mu.
pose proof(Yghi s u ev rec Fr Gap St A)as X.
pose proof(YgZ2 ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
refine(YwF ev rec s u t X(YwF ev rec u v t Y _)).
refine(YgYz ev rec Fr Gap YIX v t 2 r reject_push_effect(YQ _ _ _ _ B Mu) (proj1(proj1 Y))C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End QbeV.
Module QbeW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIx QFa QZc QB9 QbeS QbeR QbeU Q1z QIy Qb6 Qyq Qar QY QT QU Qb0 Qan QaJ QZ Qap Qm5 QaD QQ Qa6 Qab Qai QJ Qac Qah Qaa QaR QN QkC QdC QG QbbD QbbG QbeV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yghk(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Yaz after ev rec/\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
Ym7 u after bs tx msg fence first/\
Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\
YcL bs addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem Yghl input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yghe s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->exists hit,Yghk post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&Lu& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A Key Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yy _)E:Yy after=Yy t)as Data.
pose proof(YeO u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yel t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yep t after ev rec Data St)|].
split.
*destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(Ygw t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj Key(conj Next(conj Tail End))))).
Qed.
Lemma noncollision(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(forall u z,Live ev rec(ev+n2w 112)%w u ->record_words post u rec ->
(forall i,i=168 \/i=176 ->Yj u ev i=Yj post ev i) ->Yaz z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory u q) ->Ym7 u z bs tx msg fence first ->YCj bs tx msg fence first z) ->
(forall z,Yaz z ev rec ->YCj bs tx msg fence first z ->Yv3 ev rec z last ->False) ->
(exists hit,Yghk post last ev rec ca o hit) ->Yghk post last ev rec ca o false.
Proof.
intros M Fr Gap Flow Resume Bad([] &Case);[|exact Case].
destruct Case as(u&after&stop&addr&Lu&Rec&Handles&_&_&St&Hi&Heap&_&_&_&Next&Run&End).
exfalso;apply(Bad after St(Resume u after Lu ltac:(intros i I;apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia) (fun i I=>Handles i(or_introl I))St Hi Heap)).
pose proof(Yghj after stop ev rec o(path_mapped _ _ _ _ M Next)Fr Gap St Flow Run)as R.
exact(YwF ev rec after stop last R(YJO ev rec stop last End(proj1(proj1 R)))).
Qed.
End Loss.
End QbeW.
Module QbeX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h QCV QbcJ QbcO QHV QbW5 Q1z QbbY QRi QIy QbbQ QPD QTS Qyq Qar Qx7 QT QU Qkh Qan QZ Qap Qbp QaF Qf1 Qaj Qm5 QaD QgB Qgv Qk3 QQ Qa6 Qab Qai Qao QJ Qac Qaa QN QG Qam Qau Qad QY QbdB QHs QYH QbdC QbbV QZc QbbE Qb0 Qa5 Qkd Q0H.
Import QbdE QbeP QbbS QbbR Q0m QbbN QbbD Qbdo QbVo FrameIterationWork QaJ QbZ QaN.
Import QbcF QbcD Qsq Qae.
Import alignment.
Import QbcG QbbW Qbdt QbbG Qoc QbbH Qbn Qbcn QbEM Qcd Qav Qadl Qby QU7 Qbbo Qbbp Qbbx QbcB Qbcl QbeR QbeW Qbcp QbD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Ygfz bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YCj bs tx msg fence first).
Definition Yghm(h t:S)second r:Prop:=exists pre u ls rt mid o ev rec x ls' z val last,let en:=set_locals ls(dec_clock u)in
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en/\
caller_path Yjk(YCd second)u(creation_body second)h/\
QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt/\
reached(creation_body second)h YbF en/\Y1c u en mid t r/\
Ready s h pre second/\evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YF pre ev/\YH ev/\w2n rec+104<=w2n ev/\Yaz pre ev rec/\
caller_path account_mark QbbS.sender_site x YbF en/\
reached YbF en(Yi guestFn_get_account)(set_locals ls'(dec_clock x)) /\
evaluate(Yi guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\
reached YbF en after_sender post/\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last/\
(Live ev rec(ev+n2w 112)%w post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post/\Yga0 post last o/\
(forall i,(i=168 \/i=176) \/i=88 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\
(exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\
Live ev rec(ev+n2w 112)%w prior/\Yo prior ca/\aligned 3 ca/\
w2n ca+24<=w2n(Yab ca(n2w 24)) /\w2n(Yab ca(n2w 24))<=w2n Yz/\
Ya post(strlit "contract_address")ca/\YIF en x ev/\
Yo pre(Yab ca(n2w 24)) /\Yw7 post(Yaa(memory post)ev 168)ca/\
Yghk s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false).
Definition Yghn op(h t:S)r:Prop:=Launch h/\~Launch t/\
((op=240/\Yghm h t false r) \/ (op=245/\Yghm h t true r)).
Definition Ygho:Prop:=forall y base,YfE base bs pl rows n bo arr tx log buf address msg fence first lo y ->~Launch y ->Yx6 s y(YghV bs pl rows n bo arr tx log buf address msg fence first lo s) ->Yx6 s y Yghn.
Theorem Yghp input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygho.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout y base Head Lost(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Iter Site)Path)as Hit.
assert(Step:forall second,reached YA(Ybk(Ya0 s)pc)(creation_body second)h ->reached main sys(creation_body second)h ->YghT bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Yghm h t second r).
{ intros second Via Handler(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&_&_&_&_&_&_&_&LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Read&Post&Tail&Exit).
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
destruct(Ygeb s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(Rpre:forall i,i<=96 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yj pre rec i).
{ intros i I;apply Record;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(NoRefund:forall a,Yaz a ev rec ->Launch a ->Yv3 ev rec a last ->False).
{ intros a StA GoA Reject.
exfalso;apply Lost.
assert(Fl:YaX r)by(destruct End as[(v& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
pose proof(Ygbu _ _ _ _ _ _ ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
destruct End as[(v&_&Fin)|(ex&w&q&_&Frame&Err&Catch&Fin)].
- exact(YgZ7 base _ y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Head(proj1(proj1 StA)) (proj1(proj2(proj1 StA)))
(YwF ev rec _ t y Back(YJO ev rec t y Fin(proj1(proj1 Back))))GoA).
- exact(YggL base y bs pl rows n bo arr tx log buf address msg fence first lo Head
_ t w q ev rec ex(YQ _ _ _ _ Run Mh)StA Back Frame Err Catch Fin GoA). }
destruct(Ygbt _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ St Go Reject). }
assert(Cap:Yj x ev 216=panSem.Word(n2w 0)).
{ refine(YgdX _ _ _(proj1 Me)_ _ Caller).
- unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj Fields(eq_trans Zero Cap))))))_).
destruct(Ygbs h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yc3 prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start _ YA M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YgdR h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgdV h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(Ygad s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow(YgaF s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
destruct(Ygat s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow Alive)as[(v&Lv&Rec&Handles&Reject)|Done].
2:{ refine(noncollision s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Flow _ NoRefund _).
{ intros a endstate La Ra Ha;refine(Commit a endstate La _ _).
- intros i I;exact(eq_trans(Ra i I)(Rpre i I)).
- intros i I;exact(eq_trans(Ha i I)(Fields i(or_introl I))). }
refine(Yghl s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys(Yn _ _ _ _ _ _ Iter Site)
(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(Yghf s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A Key Mp Fr Gap Before After Flow _).
refine(Ygbg s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(Ygb8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v(proj1(proj2(proj1(proj1 Lv)))) (Resume v Lv _ _)Reject).
- intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros i I;exact(eq_trans(Handles i(or_introl I))(Fields i(or_introl I))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Hit,Path.
- left;exact(conj Op(Step false Path Hit Trace)).
- right;exact(conj Op(Step true Path Hit Trace)).
Qed.
End Loss.
End QbeX.
Module QBp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QB9 QU QWN QyZ QQ Qfb Qbk Qab QJ Qac Qaa QN.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition Yqp(r:option(result 64)):Prop:=
(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex).
Lemma Yghq(x y:S)k sh f args q r:code x=Yh ->YeH f=true ->Yqp r ->evaluate(DecCall k sh f args q,x)=(r,y) ->exists b ls rt z val last,QJ.entry_call x f args b ls rt/\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=sh/\shape_of val=rt/\
evaluate(q,set_var k val(set_locals(locals x)z))=(r,last) /\
Yl y=Yl last.
Proof.
intros C Free[(v& ->)|(ex& ->)]Bind.
- exact(QWN.dcall_ret _ _ _ _ _ _ _ _ Bind).
- destruct(QWN.YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;exact(YjE(b,set_locals ls(dec_clock x))C(Yr4 x _ args b ls rt C Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
Definition Yghr:list(exp 64):=[Var Local(strlit "sender_address");panLang.Const(n2w 0);Var Local(strlit "contract_address");Var Local(strlit "create_gas");Var Local(strlit "reservoir");Var Local(strlit "endowment");Var Local(strlit "empty");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "call_data");Var Local(strlit "msize");panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition YU1:=Seq YhV(panLang.Return(panLang.Const(n2w 1))).
Definition Y5g:=DecCall(strlit "cm")One(strlit "child_message")Yghr YU1.
Definition Yghs:=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]Y5g.
Example creation_tail_shape:nonce_tail false=DecCall(strlit "child_mark")One(strlit "scratch_mark")[]Yghs.
Proof. reflexivity. Qed.
Lemma Yght(s t:S)k f g q r:code s=Yh ->YeH f=true ->FLOOKUP Yh f=Some([],(panLang.Return(Var Global g),One)) ->Yqp r ->evaluate(DecCall k One f[]q,s)=(r,t) ->exists v u last,reached(DecCall k One f[]q)s q u/\
FLOOKUP(globals s)g=Some v/\u=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros C Free Fn Flow Bind.
destruct(Yghq s t _ _ _ _ _ _ C Free Flow Bind)as(b&ls&rt&z&v&last&Entry&Run&Shape&Ty&Tail&End).
exists v,(set_var k v(set_locals(locals s)z)),last;split.
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run];split;[exact E|auto].
Qed.
Theorem Yghu(s t:S)sp fp ca sender r:mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "contract_address")ca ->Ya s(strlit "sender_address")sender ->Yqp r ->evaluate(nonce_tail false,s)=(r,t) ->exists x z,reached(nonce_tail false)s Y5g x/\Yl x=Yl s/\
Ya x(strlit "contract_address")ca/\Ya x(strlit "sender_address")sender/\
Ya x(strlit "child_mark")sp/\Ya x(strlit "child_mem_mark")fp/\
evaluate(Y5g,x)=(r,z) /\Yl t=Yl z.
Proof.
intros M Sp Fp Ca Sender Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(Yght s t(strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr")_ _(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Run)as(a&u&last&At&Read& -> &Body&End).
rewrite Sp in Read;injection Read as<-.
destruct(Yght _ last(strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr")_ _(proj1(path_mapped _ _ _ _ M At))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Body)as(b&x&z&Next&Get& -> &Tail&Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as<-.
eexists;exists z;split;[exact(Yn _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]].
all:unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End QBp.
Module QbeY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBp QkY QT QU Qjz QJ Qac QN QEW QbDM Qay QcJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yghv:=match Ygi with If _ p _=>p|_=>panLang.Skip end.
Definition YTo:=match Yi guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma Yghw(s t:S)m r:code s=Yh ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yqp r ->evaluate(Yi guestFn_start_child,s)=(r,t) ->let u:=set_var(strlit "csnap")(ValWord(n2w 0))s in
exists z last,reached(Yi guestFn_start_child)s Yghv u/\
Ya u(strlit "cm")m/\evaluate(Yghv,u)=(None,z) /\
reached(Yi guestFn_start_child)s YTo z/\
evaluate(YTo,z)=(r,last) /\Yl t=Yl last.
Proof.
intros C Cm Kind Flow Run u.
assert(Body:exists last,evaluate(Seq Ygi YTo,u)=(r,last) /\Yl t=Yl last).
{ rewrite start_child_exn_shape in Run.
destruct Flow as[(v& ->)|(v& ->)].
- destruct(Yd83 false _ _ _ _ _ _ v Run)as(x&last& [= <-] &B& ->);exists last;split;[exact B|reflexivity].
- destruct(Yd83 true _ _ _ _ _ _ v Run)as(x&last& [= <-] &B& ->);exists last;split;[exact B|reflexivity]. }
destruct Body as(last&B&End).
assert(Both:exists z,evaluate(Ygi,u)=(None,z) /\evaluate(YTo,z)=(r,last)).
{ destruct Flow as[(v& ->)|(v& ->)].
- exact(Ydv Ygi _ u last v(fun a b x Bad=>Yiq Ygi eq_refl a b _ Bad)B).
- exact(YFL Ygi _ u last v C ltac:(vm_compute;reflexivity)B). }
destruct Both as(z&Prefix&Rest).
assert(Site:reached(Yi guestFn_start_child)s(Seq Ygi YTo)u).
{ rewrite start_child_exn_shape;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
assert(K:Ya u(strlit "kind")(n2w 2)).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
exists z,last;split.
- eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
unfold Ygi;cbn[Yi guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>exact(branch_run g a b u(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end.
- split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm|].
split.
+rewrite evaluate_eqn in Prefix;cbn[Ygi Yi guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix;exact Prefix.
+exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Prefix))(conj Rest End)).
Qed.
End QbeY.
Module QbeZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeY QkY Qgw QT QU QaO Qpx QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition Y69 {F}(s z:state 64 F):Prop:=
(exists w,Ya z(strlit "csnap")w) /\
forall key,key=strlit "cm" \/key=strlit "kind" \/List.In key YfI ->FLOOKUP(locals z)key=FLOOKUP(locals s)key.
Lemma Yghx {F}(s z:state 64 F):Ya s(strlit "kind")(n2w 2) ->evaluate(Yghv,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,z) ->Y69 s z.
Proof.
intros K E.
set(s0:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(K0:Ya s0(strlit "kind")(n2w 2)).
{ unfold Ya,s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Prefix:evaluate(Ygi,s0)=(None,z)).
{ rewrite evaluate_eqn;cbn[Ygi Yi guestFn_start_child body evaluate_body eval].
rewrite K0;exact E. }
split.
{ pose proof(YbFR(strlit "csnap")Ygi eq_refl s0 z None Prefix Logic.I)as Shape.
unfold YI7,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals z)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals z)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W. }
intros key J.
destruct J as[->|[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals z)?key]=>rewrite(Ybi key Ygi eq_refl _ _ _ Prefix Logic.I)end;unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbeZ.
Module Qbea.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeZ QBp QbeY QkY QY Qgw QU QwH Qak Qfb QIJ QAn QJ Qac QN QEW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Yghy {F} g eid x(u t:state 64 F)r:evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->Yl t=Yl u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;try(rewrite evaluate_eqn;cbn[evaluate_body]);repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;intros E;injection E as _<-;reflexivity.
Qed.
Lemma Yghz {F}(en z last:state 64 F)m o:code z=Yh ->Y69 en z ->Ya en(strlit "cm")m ->Yqp o ->evaluate(YTo,z)=(o,last) ->
(exists x,o=Some(Exception(strlit "EvmErr")x) /\Yl last=Yl z) \/
(exists v depth,o=Some(panSem.Return v) /\Yj z m 128=panSem.Word depth/\w2n depth<=1024/\
reached YTo z YfK z/\evaluate(YfK,z)=(o,last)).
Proof.
intros C(_&Keep)Cm Flow Run.
assert(Shape:YTo=Seq(If YdJt(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq YdJu YmI)))by reflexivity.
rewrite Shape in Run|-*.
destruct Flow as[(v& ->)|(x& ->)].
- right.
assert(M:Ya z(strlit "cm")m)by(unfold Ya;rewrite Keep by auto;exact Cm).
pose proof(YcQu(If YdJt(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)_ _ _ _ eq_refl Run)as Pass.
destruct(YMm _ _ _ _ _ _ _ Run)as(G&Tail).
destruct(Yade _ _ _ M G)as(depth&Cell&Low).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists v,depth;refine(conj eq_refl(conj Cell(conj Low(conj _ Tail)))).
eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pass)]|].
apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity.
- left;exists x;split;[reflexivity|].
destruct(QEW.YJS _ _ _ _ _ Run)as[(r&_&G)|(u&G&Tail)].
+exact(Yghy _ _ _ _ _ _ G).
+exfalso.
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ G);exact C).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
destruct(QEW.YJS _ _ _ _ _ Tail)as[(r&Eq&Open)|(w&Op&Af)].
*injection Eq as<-.
exact(YjE(YdJu,u)Cu ltac:(vm_compute;reflexivity)_ _ Open x eq_refl).
*assert(Cw:code w=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu).
exact(YdBt w last x Cw Af).
Qed.
End Qbea.
Module QQG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qa2 QFy QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YZe {F}(x y:state 64 F):Prop:=forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Lemma Ygi0 {F}(x y:state 64 F)f v:code x=Yh ->
(f=guestFn_destroy_storage \/f=guestFn_mark_account_created \/f=guestFn_modify_state_commit) ->evaluate(Yi f,x)=(Some(panSem.Return v),y) ->YZe x y.
Proof.
intros C Kind Run key In.
assert(A:forallb(fun k=>call_global_check k(preserves_key k 14)(Yi f))frame_keys=true).
{ destruct Kind as[->|[->| ->]];vm_compute;reflexivity. }
rewrite forallb_forall in A.
exact(YbI key _(Ybx key 14)_(A key In)x y _ C Run).
Qed.
End QQG.
Module Qbeb.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QY QjS QT QU QZ QaH QQ QgH QeI QWp Qoy Qbh QaI QbLd Qb34 QN Qaq QdC Qas QaQ Qae Qea QlH QaW QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Ygi1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YIZ hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/Yf1 s tx peer) ->Yf1 t tx peer) /\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(Yf2n s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(stop&target&Stop&Span&_&Address&Size&New&Tables&Keep).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(YqF t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yeq s t hp other Row Domain Byte).
assert(Apart:Yaw(YZ other)r).
{ exact(Yeob s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ykr s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(Yfk _ _))Apart b len Seg)Cell).
Qed.
Theorem Ygi2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yj s(owner_record owner bs tx msg)(record_offset spec)=Word(Yx selected) ->YaP s hp selected ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YIZ hp selected key ->YbZ s bs tx ->
(forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yx row) ->YaP s hp row ->Yaw owns row ->Yaw(YZ row)selected) ->mapped s ->Ya s(strlit "t")(Yx selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\YbZ t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(Yf2n s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)as(stop&target&Next&Span&_&Addr&Width&Done&Tables&Keep).
split;[exact Tables|].
pose proof R as(h&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Ydbu s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents B Wide b len Seg)as(Low&Len&Top).
exact(Ykr s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top((proj1(Yfk _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.
Theorem Ygi3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->record_offset spec<>8 ->Yj s tx(record_offset spec)=Word(Yx row) ->YaP s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YIZ hp row key ->mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a.
Proof.
intros R(Tables&Indexes&Floor&Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yx q) ->YaP s hp q ->Yaw(YS bs pl rows n bo arr tx log builder fence first)q ->Yaw(YZ q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfuT s bs pl rows n bo arr tx log builder msg fence first
hp spec row Tables Ptr Member Other Slot(proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(Ygi2 s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)as(Ready&Reads).
destruct(Ygi1 s t bs pl rows n bo arr tx log builder msg fence first
hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)as(_&Fields&Linked&Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(YhK s t tx Floor);intros peer In;exact(Fields _(transaction_field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End Qbeb.
Module Qbec.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA Qhe QZk Qb6 Qbeb QXe QY QT QFQ QFt QU QaD QaH QQ QgH QQ2 Qab Qbs QJ QeI Qgl Qac Qah Qb9 QiI Qi5 Q0V QaI QTW QbLd Qaq Qas QaQ Qae Qea QlH QaW Qcp.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Ygi4 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
Yb8 s t bs tx msg fence first/\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yx8 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb8 s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgUT s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgVr z bs tx msg fence first ca account_row stop row(Yca s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan z base off(Yx q) ->YaP z stop q ->Yaw(YS bs pl rows n bo arr tx log builder fence first)q ->Yaw(YZ q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfuT z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(Ygi2 z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(Ygi1 z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycm last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdO last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(YhK s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YBi last t tx spec(f_equal(@Yy F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X(proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2p z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2s z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&_).
exact(Ya4 last t _ _ _ _ _ End X(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros a Cell.
assert(OwnMsg:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Within:YB fence(w2n first-w2n fence)a)by(unfold YB in*;lia).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YB in Cell;apply Write;[left;lia|lia].
Qed.
End Qbec.
Module Qbed.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg Qhe Qbec Qb6 QKp QT QbKu QU QaD QQ Qa6 Qab QHS QeI Qac Qah Qew QbLo QbLn QaI QN Qaq Qaz Qbv QaQ Qea QlH QaW QCI.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem Ygi5 {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->Ycb en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
Yb8 en t bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
Yb8 en st bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,YB msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YuW u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Ygi4 en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr(Yca en u _ _ _ _ _ _ Pass CK)Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(YfsO en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgUZ u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))).
Qed.
End Qbed.
Module Qbee.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qeb QaA Qbeb Qbd QY QjS QT QU QnK QZ QgT QbLs QaH QQ QgH Qgl Qac Qah Qb9 QWp Qoy Qbh QaI Qaq QdC Qas QaQ Qae Qea Qbq QlH QXJ QaW QeQ Qcp.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Ygi6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yan s tx 8(Yx row) ->YaP s hp row ->Yau row=20 ->YIZ hp row addr) ->evaluate(YdZ 8 "addr",s)=(None,t) ->R t/\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables& (Read&Block) &Floor&Links).
destruct Read as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&_&_&_&_&_&_&Ts&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Ylk s t 8 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yel s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en tx(record_offset account_reads)=Word(Yx row)).
{ change(Yj(Yl en)tx 8=Word(Yx row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(KeyRange hp row Ptr Slot Linked Width)as Safe.
destruct(Ygi1 en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field(Yib s en hp row Entry Linked)PtrE Align Hi Safe Me T K V Body)as(New&Cells&Kept&Regions).
assert(Layout:Yao t bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycm fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->Yf1 t tx spec).
{ intros spec Member;exact(YBi fin t tx spec(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+exact(YfvB t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+exact(Y6K s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+apply(YhK en t tx OrderE);intros spec Member.
change(Yj(Yl t)tx(record_offset spec)=Yj en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+exact LinksT.
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp item spec peer:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yj s bs 72=Word(Yx item) ->Ybd s hp item ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx peer) ->Ybd s hp peer ->Yaw(YZ peer)item.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Hp Fld BlockItem Member Slot TxItem.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(MemberBlock:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block MemberBlock)as(pre&selected&post&Old& ((_&Cell) &_)).
destruct(Ybn s tx _ fresh spec Tx Member)as(earlier&kept&later&Fresh& ((_&Other) &_)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yj s bs 72=Word(Yx selected))in Cell.
assert(First:selected=item).
{ apply(Ya8 s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Ya8 s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yx old)(map Yx fresh)Unique(Yx item)
(in_map Yx old item Selected)ltac:(rewrite Equal;exact(in_map Yx fresh peer Kept))).
Qed.
Theorem Ygi7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->Yau row=20 ->YIZ hp row addr) ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables& (_&Block) &Floor&Links).
destruct Block as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(YoV s t bs(Yx row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yel s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en bs 72=Word(Yx row)).
{ change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaP en hp row)by(exact(Yib s en hp row Entry Linked)).
assert(MemberBlock:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
pose proof(Supported hp row Ptr Slot Linked Width)as Safe.
destruct(Yf2n en fin bs pl rows n bo arr tx log builder msg fence first
block_fields YaF row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)as(stop&target&Next&Span&_&Address&Size&New&TablesF&Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
assert(Cells:forall off,off+8<=72 ->Yj fin tx off=Yj en tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->Yf1 fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h&peer&H&Peer&Row).
unfold Yo in PtrE,H;rewrite PtrE in H;injection H as<-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(YqF fin hp stop peer(proj1 Span)).
apply(Yeq en fin hp peer Row Domain Byte).
assert(Apart:Yaw(YZ peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base&W&Wide&Contents).
destruct(Ycw en hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ykr en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(Yfk _ _))Apart b len Seg)Cell). }
assert(BlockF:YcG fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep bs 80).
+exact Field.
+left;left;left;split;reflexivity.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yel fin t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(conj TablesF(conj(conj(YfvB fin bs pl rows n bo arr tx log builder msg fence first
TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(YhK en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End Qbee.
Module Qbef.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qbbb Qbee QT QU Qan Qaj QOL QaH QQ QbS Qab Qai QJ Qah Qb9 QWp QnS Qaa QNe Qaq QdC Qas QG Qae Qcp.
Open Scope N_scope.
Local Abbreviation optional:= (Yi guestFn_get_account_optional).
Lemma Ygi8 {F}(s:state 64 F)base off bytes key hp row:Ye6 s base off bytes key ->Yo s hp ->Yan s base off(Yx row) ->YaP s hp row ->Yau row=bytes ->YIZ hp row key.
Proof.
intros(h&other&H&A&T&_&Q)P B R _.
unfold Yo in H,P;rewrite P in H;injection H as<-.
assert(Same:row=other)by(apply(Ya8 s hp hp row other(proj1 R)(proj1 T));pose proof(proj2 A);pose proof(proj2 B);congruence).
now subst row.
Qed.
Theorem Ygi9 input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start optional s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->R s ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Ye6 s tx 8 20 addr ->Ye6 s bs 72 20 addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
set(P:=fun x=>R x/\forall a,YB msg 176 a ->memory x a=memory s a).
assert(Step:forall x y,P x ->R y ->
(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory y a=memory x a) ->P y).
{ intros x y(Ready&Old)New Keep;split;[exact New|].
intros a Cell;rewrite<-Old by exact Cell.
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&_).
apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YB in*;lia]. }
refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first optional s Ms P
_ _ _ _ s t addr ret(reached_root _ _)(proj1 Live)TxKey BlockKey Key Run(conj Live(fun _ _=>eq_refl)))).
- intros x y _ Eq(L&Start);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)L).
+intros a In;rewrite(f_equal memory Eq:memory y=memory x);now apply Start.
- intros x y key _ _ M Q A Mark I.
destruct(Ygi6 x y bs pl rows n bo arr tx log builder msg fence first key
M(proj1 I)A(fun hp row=>Ygi8 x tx 8 20 key hp row Q)Mark)as(New&Frame).
exact(Step x y I New Frame).
- intros x y key val _ _ M Q A Mark I.
destruct(Ygi7 x y bs pl rows n bo arr tx log builder msg fence first key val
M(proj1 I)A(fun hp row=>Ygi8 x bs 72 20 key hp row Q)Mark)as(New&Frame).
exact(Step x y I New Frame).
- intros u v value Witness _ Read(Ready&Old).
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
destruct(YddR input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read)as(New&Keep).
split;[exact(proj1 New)|split;[exact New|intros a In;rewrite Keep by exact In;now apply Old]].
Qed.
End Qbef.
Module QXT.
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
Import Qjh Qhe Qbef QCu Qb6 QZl QT QU Qan Qvc QbS Qai QJ Qah Qaa QN Qaq QdC QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YZd input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yi guestFn_get_account in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Yb8 s t bs tx msg fence first/\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\Yb8 s u bs tx msg fence first/\
forall a,YB msg 176 a ->memory u a=memory s a).
refine(YMa input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(conj(fun _ V=>V)(fun _ _=>eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yel u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
split;[intros X H;exact(Ya4 u w _ _ _ _ _ Frame X(Own X H))|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
split;[exact(Yse u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
split;[intros X H;exact(proj1(Yxy u w bs tx msg fence first hp next F X(Own X H)))|].
intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yo in Ptr,Before;rewrite Before in Ptr;injection Ptr as<-.
apply Keep;unfold YB in In;lia.
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Ylf en bs tx msg fence first ca(Yca s en _ _ _ _ _ _ Own Key)
(proj1(proj2 L)))as(Tx&Bl).
destruct(Ygi9 input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+intros X H;exact(YgaU input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)X(Own X H)).
+intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End QXT.
Module Qbeg.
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
Import Qjh QbI Qbbf QT QU QbS Qc5 Qai Qaf QOQ QJ Qgl QgG QnS Qaa QaI QN Qqq QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgiA input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall key,Ye6 s tx 8 20 key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Cs.
destruct(Yd9T input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite Yv1 in Run1.
assert(R0:reached(Yi guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqz Ygj panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yv1;exact(reached_root _ _)).
destruct(YKa _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(YnK s en tx 8 20 key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(YgaR input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
End Qbeg.
Module Qbeh.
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
Import Qhe QXT QCu Qb6 QT QU Qan Qvc QQ QbS QbEC Qai QJ Qac Qah Qaa QN Qaq QdC QG Qae Qbeg QSa QbeT QS1 Qab QFy Qbo Qsq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Theorem YgiB input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last v,reached nonce s commit u/\Ya u(strlit "addr")ca/\
Tables u/\Ycb u bs tx msg fence first ca/\Yb8 s u bs tx msg fence first/\
(forall a,YB msg 176 a ->memory u a=memory s a) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory u a=memory s a) /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Yb8 s z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory s a) /\
forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory s a).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya4 s g bs tx msg fence first E)as Pass.
pose proof(Yca s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P L Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|split]].
- intros a In;rewrite Words by exact In;now rewrite(f_equal memory E:memory g=memory s).
- intros sp Sp.
assert(G:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp))by(now rewrite(f_equal globals E:globals g=globals s)).
pose proof(path_mapped _ _ _ _ M At)as Mg.
split.
+intros key In;rewrite<-(f_equal globals E:globals g=globals s).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply(Ys7 g z _(proj1 Mg)Get);auto].
rewrite G;exact(YKR g z sp val Mg G Get).
+intros a H Fit;rewrite<-(f_equal memory E:memory g=memory s).
exact(YgiA input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(proj1 L)ca(proj1(Ylf g bs tx msg fence first ca K(proj1(proj2 L))))Arg G Fit H U P Get ltac:(lia)). }
unshelve epose proof(Yghg s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Msg&Scratch).
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Yb8 s u bs tx msg fence first)by(intros X H;exact(proj1(Yxy z u bs tx msg fence first hp top Frame X(Own X H)))).
exists u,last,v.
refine(conj At(conj A(conj New(conj(Yca s u _ _ _ _ _ _ Pass Key)
(conj Pass(conj _(conj _(conj Body End)))))))).
- intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
pose proof(Yc3 z hp h(fresh_old _ _ _ _ Fresh)Ptr)as Eq;subst h.
apply(table_older_words _ _ _ _ Frame);unfold YB in In;lia.
- intros sp Sp;destruct(Scratch sp Sp)as(Names&High);split.
+intros key In;rewrite<-Names by exact In;apply(fresh_globals _ _ _ _ Fresh).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+intros a H Fit;rewrite(fresh_high _ _ _ _ Fresh a H);exact(High a H Fit).
Qed.
End Qbeh.
Module Qyf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYg Qhe Qyq QKp QeH Qar QT Qag QaJ QaT Qmp QCC QaD Qbi QQ Qa6 Qaf QJ Qac QbLn Qaa QN Qaq QdC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Lemma dispatch_journal input ctxt s0 k d p u key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d p u ->Y5t key ->FLOOKUP(globals u)key=FLOOKUP(globals d)key.
Proof.
intros D start Site Later(Stable&Checks).
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yal _ _ Checks _ _ _ _ Cs Stable Full)).
symmetry;exact(proj2(Yal _ _ Checks _ _ _ _ Cs Stable From)).
Qed.
Theorem YgiC input ctxt s0 k d s en t bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_destroy_storage)en ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Ycb en bs tx msg fence first ca ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->evaluate(Yi guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->Ybv t bs pl rows n bo arr tx log builder msg fence first/\
Ycb t bs tx msg fence first ca/\YLu en t bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros D start builder Site Path Eq(ws&item&L&_&_&_&_&_&_&Seed)M(R&Ix&Order&Links)Key SK Before After Run.
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(h&old&fresh&warm&_&_&_&_&_&_&_&_&B&_).
destruct(Ylm input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
pose proof(YgUZ en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y39 en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T&I&F&A&High&Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yca en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End Qyf.
Module Qbei.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBp Qgw QT QU Qbk QxW QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import Q0m QEr Qkd.
Definition YgiD(t:S)r(stop:S) (o:option(result 64)):Prop:=forall(fin:S) (child:option(result 64)),Yl stop=Yl fin ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists v,child=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\child=o) ->Yl t=Yl fin/\
((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child).
Lemma YgiE(s t:S)r:Ya s(strlit "started")(n2w 1) ->evaluate(QEr.after_started,s)=(r,t) ->Yl t=Yl s/\exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[QEr.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- <-;split;[reflexivity|eexists;reflexivity].
Qed.
Lemma YgiF(t u en mid stop:S)r o:Y1c u en mid t r ->evaluate(YbF,en)=(o,mid) ->Yl mid=Yl stop ->YgiD t r stop o.
Proof.
intros Outcome Run Eq fin child End Flow.
destruct Outcome as[(ex&R&G&F)|(v&w&G&Tail&F)];rewrite Run in G;injection G as E.
- rewrite R in E;subst o;split;[exact(eq_trans F(eq_trans Eq End))|].
destruct Flow as[(Bad&_)|(x&X&C)];[discriminate|right;exists x;now rewrite C,R].
- subst o;destruct Flow as[(A&x&X)|(ex&Bad&_)];[|discriminate].
injection A as ->.
destruct(YgiE(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid))_ _ ltac:(unfold Ya,set_var;cbn;try rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(H&y&Y).
split;[refine(eq_trans F(eq_trans H _));exact(eq_trans Eq End)|left;exists x,y;auto].
Qed.
End Qbei.
Module Qbej.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFa Q5T Q1z Qb6 Q8O Qbdn Qbcq QY QZ Qap QN.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgiG(s pre u a:S)ev rec tail:YH ev ->w2n rec+104<=w2n ev ->YoH pre ev rec ->YAI s pre ev rec ->
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) ->Ygfw bs tx msg fence first ev rec tail s ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u ->
(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) ->
(forall i,i=168 \/i=176 \/i=88 ->Yj u ev i=Yj pre ev i) ->
(forall q,w2n rec<=w2n q ->memory a q=memory u q) ->Ym7 u a bs tx msg fence first ->Ygfw bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save((_& (_&ap&bp&Lp) &_&_&_) &_)
(((Reg&_&_&Field) & (_&au&bu&Lu) &_&Msg&High) &_)Band Slots After(Keep&Words&_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->Yj a ev i=Yj u ev i).
{ intros i I;apply After;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ygfx bs tx msg fence first ev rec tail s a Save _(YeO _ _ _ _ _ _ _ _(Y2e _ _ _ _ _ _ _ Reg)Keep)_).
- destruct Up as(_&Records&Logs&Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q(proj1 I))(Band q I)). }
split.
+intros i I;refine(eq_trans _(Records i I));apply Inside.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+split.
*intros l L i I;refine(eq_trans _(Logs l L i I)).
destruct(Between l(eq_trans(Old 88(or_introl eq_refl))L))as(B&T).
apply Inside;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
*intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(YVI pre u ev msg(proj2(proj2 Lp)) (proj2(proj2 Lu))
(fun j J=>Slots j ltac:(lia))i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.
End Qbej.
Module Qbek.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeX Q0m Qhe QB9 Q1z Qar QU Qb0 Qap Qm5 QJ QnS Qaa QN QdC Qbei QbbD Q5T QY Qh5 QZ QbV QaF QbO Qi1 QFa Qb6 Qbdn Qbej.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgiH(a:S)ev rec:Prop:=
(forall y,Yaz y ev rec ->
(forall q,w2n rec<=w2n q ->memory y q=memory a q) ->Ym7 a y bs tx msg fence first ->YCj bs tx msg fence first y) /\
YCj bs tx msg fence first a/\YoH a ev rec/\
Yj a ev 216=panSem.Word(n2w 0) /\
exists tail root stack,YaM a ev rec tail/\nested_frames root stack((ev,rec)::tail) /\
Ygfw bs tx msg fence first ev rec tail a.
 
Theorem YgiI h t second r:Yghm s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after stop o ev rec ca sender,YgiD t r stop o/\
reached(creation_body second)h(nonce_tail false)after/\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
YH ev/\w2n rec+104<=w2n ev/\Yaz after ev rec/\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Ya after(strlit "sender_address")sender/\YcL bs sender/\
Ya after(strlit "contract_address")ca/\Ycb after bs tx msg fence first ca/\
~YcL bs ca/\
(Ye6 after tx 8 20 ca/\Ye6 after bs 72 20 ca) /\
YgiH after ev rec.
Proof.
intros(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&_&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back& (LivePost&Rec&_&_&Log&Zero) &prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&entry&after&stop&sender&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgVp prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(YgiF _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(YgVq after bs tx msg fence first ca Owner)|].
split;[exact(Ylf after bs tx msg fence first ca Owner(proj1(proj2 Tables)))|].
destruct Setup as(p&c&_&_&_&Old&_&_&_&_&_&Between&
(tail&root&stack& (_&_&Chain) &Nest&hp&_&_&_&_&_&Up&Handles&Save) &LivePre&_&_&Commit&_).
pose proof(proj1 Pre)as(E&C&_);pose proof(proj1 Old)as(E' &C' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite C in C';injection C' as<-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->Yj entry rec i=Yj pre rec i).
{ intros i I;apply Band;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->Yj entry ev i=Yj pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy(Ky&My&Links).
destruct Heap as(Ka&Ma&_).
refine(Resume y LiveU Keep Fixed Sy(fun q B=>eq_trans(Hy q B)(High q B))_).
exact(conj(YeO _ _ _ _ _ _ _ _ Ka Ky)
(conj(fun i I=>eq_trans(My i I)(Ma i I))Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros l L;rewrite Hi,Fields,(Log 88(or_intror eq_refl))in L by lia;exact(Between l L).
+split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(YgiG bs pl rows n bo arr tx log buf address msg fence first lo
s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YpA pre after ev rec _ _ Chain(proj1(YpS _ _ _ _ _ Nest))_).
intros q([(i&Small& ->)|Above] &_).
*rewrite High;[apply Keep;lia|rewrite Yq by(pose proof(w2n_lt ev);lia);lia].
*rewrite High by lia.
destruct LivePre as((_&_&_&_&Hpre) &_).
destruct LiveU as((_&_&_&_&Hu) &_).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.
End Qbek.
Module QRw.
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
Import Q2m QBp QuB QkU Qqi QY QT QU QQ Qaw Qbk QJ Qac QN QnT.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Lemma YgiJ(x:S)vs ls rt sender ca:extra.OPT_MMAP(eval x)Yghr=Some vs ->lookup_code Yh(strlit "child_message")vs=Some(Yi guestFn_child_message,(ls,rt)) ->Ya x(strlit "sender_address")sender ->Ya x(strlit "contract_address")ca ->Ya(set_locals ls(dec_clock x))(strlit "caller")sender/\
Ya(set_locals ls(dec_clock x))(strlit "current_target")ca.
Proof.
intros Args Look Caller To.
cbn[Yghr extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
split;reflexivity.
Qed.
Theorem YgiK(x z:S)ev sp fp ca sender r:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->Yqp r ->evaluate(Y5g,x)=(r,z) ->exists m site last,reached Y5g x YU1 site/\
Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\
Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\
memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\
globals site=globals x|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\
Yj site m 152=Yj x ev 168/\Yj site m 160=Yj x ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
evaluate(YU1,site)=(r,last) /\Yl z=Yl last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Flow Run.
destruct(Yghq x z _ _(strlit "child_message")Yghr YU1 r(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&t&val&last&Entry&Body&Shape&Ty&Tail&End).
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJt(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(YgiJ x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd5D en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)as(m& -> &Valid&Low&High&A&B).
destruct(YgNT en t fp sp gas bank sender ca(ValWord m)
(proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YQy en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YWj en t fp sp gas bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last.
split;[exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Tail End)))))))))).
intros a H;apply Outside;unfold Yxi;lia.
Qed.
End QRw.
Module Qbel.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeX Q0m Qhe QB9 Q1z Qar QU Qb0 Qap Qm5 QJ QnS Qaa QN QdC Qbf Qbek QBp QRw Qb6 Qm3 QoD Qbg QQ Qac QY QZ QT Qab Qbei.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgiL h t second r:mapped h ->Yghm s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m site last o,YgiD t r last o/\
reached(creation_body second)h(nonce_tail false)after/\
reached(nonce_tail false)after YU1 site/\
Yqp o/\evaluate(YU1,site)=(o,last) /\
Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\
Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\
globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\
Yj site m 152=Yj after ev 168/\Yj site m 160=Yj after ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
YH ev/\w2n rec+104<=w2n ev/\Yaz after ev rec/\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
YcL bs sender/\Ycb site bs tx msg fence first ca/\
~YcL bs ca/\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
YgiH bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(YgiI s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&NotLow&_&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yghu a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YgiK x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(Yn _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj NotLow(conj Sp(conj Fp Family)))))))))).
refine(Yca a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yi0 a site bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.
End Qbel.
Module Qbem.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBp Qgw QT QU Qbk QxW QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition create_args:list(exp 64):=[Var Local(strlit "cm");panLang.Const(n2w 2);Var Local(strlit "child_mark");Var Local(strlit "child_mem_mark");Var Local(strlit "new_account_charged");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "contract_address")].
Local Example create_call:YU1=Seq(panLang.Call(Some(None,None))(strlit "start_child")create_args)(panLang.Return(panLang.Const(n2w 1))).
Proof. reflexivity. Qed.
Theorem YgiM(s t:S)m sp fp ca r:code s=Yh ->Ya s(strlit "cm")m ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->Ya s(strlit "contract_address")ca ->Yqp r ->evaluate(YU1,s)=(r,t) ->exists en fin o,reached YU1 s(Yi guestFn_start_child)en/\
Yl en=Yl s/\Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "child_mark")sp/\Ya en(strlit "child_mem_mark")fp/\
Ya en(strlit "out_start")(n2w 0) /\Ya en(strlit "out_size")(n2w 0) /\
Ya en(strlit "contract_address")ca/\YiZ en YfI/\
evaluate(Yi guestFn_start_child,en)=(o,fin) /\Yl t=Yl fin/\
((r=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,o=Some(panSem.Return rv)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex) /\o=r).
Proof.
intros C Cm Sp Fp Ca Flow E.
rewrite create_call in E|-*.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
assert(Good:forall e,r=Some e ->(exists v,e=panSem.Return v) \/exists ex,e=Exception(strlit "EvmErr")ex).
{ intros e Eq;destruct Flow as[(v&H)|(ex&H)];rewrite Eq in H;injection H as ->;eauto. }
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(clock s=?0)eqn:Tick;[injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate|].
apply N.eqb_neq in Tick.
assert(Entry:QJ.entry_call s(strlit "start_child")create_args p ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o z]eqn:Body.
pose proof(Yb6H s vs p ls rt C L)as Keys.
cbn[create_args extra.OPT_MMAP eval]in A;rewrite Cm,Sp,Fp,Ca in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))eqn:Charged in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C,Yb6G in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
eexists;exists z,o;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)]. }
do 8(split;[reflexivity|]).
split;[exact Keys|split;[exact Body|]].
destruct Flow as[(value& ->)|(ex& ->)].
- destruct o as[res|];[destruct res|];try discriminate E.
destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- <-;split;[reflexivity|left;split;[reflexivity|eauto]].
- destruct o as[res|];[destruct res|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
+injection E as -> -> <-;split;[reflexivity|right;exists ex;auto].
Qed.
End Qbem.
Module Qben.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeX Q0m Qhe QB9 Q1z Qar QU Qb0 Qap Qm5 QJ QnS Qaa QN QdC Qbf Qbek QBp QRw Qb6 Qm3 QoD Qbg QQ Qac QY QZ QT Qab Qbel Qbem QxW Qgw QAn Qbei.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgiN h t second r:mapped h ->Yghm s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m en fin o,Yl t=Yl fin/\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h(nonce_tail false)after/\
reached(nonce_tail false)after(Yi guestFn_start_child)en/\
Yqp o/\evaluate(Yi guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\
Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiZ en YfI/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\
globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender/\Yj en m 32=panSem.Word ca/\
Yj en m 152=Yj after ev 168/\Yj en m 160=Yj after ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YH ev/\w2n rec+104<=w2n ev/\Yaz after ev rec/\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
YcL bs sender/\Ycb en bs tx msg fence first ca/\
~YcL bs ca/\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
YgiH bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(YgiL s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&Stack&Tables&Key&New&Bad&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YgiM site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(Yn _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yj;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Bad Ptr))))))).
exact(Yca site en bs tx msg fence first ca(Ya4 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qben.
Module QO1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA Qbd QakL Qbg QQ2 QJ Qbh QN QdC Qdv QaQ Qae Qea Qbf QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import ListNotations.
Lemma YgiO {F}(x t:state 64 F)root site bs pl rows n bo arr tx log builder msg fence first(m fp sp:word 64):reached root x site t ->Ybv x bs pl rows n bo arr tx log builder msg fence first ->globals t=globals x|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory t a=memory x a) ->Ybv t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Path(R&Ix&Order&Links)Gl Low Outside.
pose proof(YbD _ _ _ _ Path)as Dom.
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
assert(Keys:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k K;rewrite Gl,FLOOKUP_UPDATE;destruct K as[<-|[<-|[<-|[]]]];reflexivity. }
pose proof R as(hp&_&_&_&H&Al&Hi&BT&_).
assert(P:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory x a).
{ intros;apply Outside;left;change(w2n hp<=scratchStart)in Hi;lia. }
split.
- apply(YVH x t bs pl rows n bo arr tx log builder msg fence first hp hp R H P Al(conj(N.le_refl _)Hi));try assumption;apply Keys;cbn;auto.
- split.
+destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdgC x t bs pl rows n bo arr tx log builder msg fence first hp hp false(Build_record_table 8 20 24 32)a R H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(As&Ar).
destruct(YdgC x t bs pl rows n bo arr tx log builder msg fence first hp hp true _ b R H Bin ltac:(change(72+8<=80);lia)Sb Rb(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(Bs&Br).
split;[exists hp,a;exact(conj P(conj As(conj Ar Wa)))|exists hp,b;exact(conj P(conj Bs(conj Br Wb)))].
+assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YTZ x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a Lo))as(Cells&Transfer).
split.
*apply(YhK x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
*intros spec Member;exact(Transfer spec Member(Links spec Member)).
Qed.
End QO1.
Module Qbeo.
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
Import QNS QSO SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3 Qac Qah Qdu Qag Qay Ql3.
Import Qql QcD QbH QRa Q2W QvL.
Import QbQc QrG Qr0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YgiP {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Ygu e parent ->Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfts e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Ygu ds parent)by(apply(Yftt e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yj ds parent 144=panSem.Word rd)by(unfold Yj;rewrite Mem;exact R144).
assert(R216d:Yj ds parent 216=panSem.Word cp)by(unfold Yj;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfTt ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YIf _ _ _ K Evds)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJg;auto 20)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfTu ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YIf _ _ _ K Evds)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJg;auto 20)),Mem;reflexivity]].
Qed.
Theorem YgiQ {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yi guestFn_finish_child)e Ycs sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16/\Yj mid parent 232=Yj e parent 232) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Yh0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg7x e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid&Hcap).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Ygu x parent)by(apply(Yftt mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YqY x parent prev)by exact(YfU3 mid x parent prev Memx Room).
assert(Csn:code sn=Yh)by(change(code(Yl sn)=Yh);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg84 sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfTz x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YIf _ _ _ K Evx)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJg;auto 20)),Memx;exact Hcap]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydb _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YQ _ _ _ _ Ea Mx)as Ma.
destruct(Yg81 a y parent ew(proj1 Ma)(YIf _ _ _ Ka Evx)Fr(YfTs _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg80 y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfTW x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfTc _ _ _ _(YfTa _ _ _ Pa)Wy a0 H0). }
assert(K:YTO x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfTr _ _ _ Ka Ky k I). }
split;[exact(YIf _ _ _ K Evx)|split;unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJg;auto 20)),Memx;exact Hcap]].
Qed.
Theorem YgiR {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Ygu e parent ->Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yi guestFn_finish_child)e Ycs sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16/\Yj mid parent 232=Yj e parent 232) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Yh0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YgiP e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(YgiQ e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qbeo.
Module QJL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbI QaF QJ Qaf QN QT QP2 QoD Qap QZ QbU QQ ProtectedGlobal Qag Qfb QdT QcR Qbe Qah Qet Qew Qfw QiF QvT Qnr QQ9 Qdu Qcc SiteTracker Qao Qaa Qbu QbX Ql3 QaU QY Qxw.
Import panSem.
Import QiF Qoj QcA Qe0 QOP Q74 QdN QG QhC QpQ Qbg.
Import QxL QRO QQk QHa QMF QPa QDg Qbu Qbn QaU QaF QbD QU QN QT Qaf Qab QQ QoF Qdv QaD QkZ QY QaJ ProtectedGlobal QP2 QoD Qao QaA Qar QbU Qhy Qnr Ql3 QbG Qbe Qae Qad QaH Qac Qap.
Import QPY Qb5F Q9M QO9 QaP QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw Qak QcX QaN Qah QbDB Qfb Qax Qag Qdu Qci Qhr QcR Q0s QJ.
Import SiteTracker Q6h Qaa Q8H Qpz Qjr QaO Q5L QAf.
Import lemmas.
Import QT QN QU Qbk QdL Qi7 Qap QaF Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA.
Import alignment.
Import alist.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT.
Import extra.
Import Q91 Q76 Q86 Qnr Qh5 QMF QhC QQ9 Qqy QoI Qd5.
Import QbQY QQz Qyx QPa Qxw QAK.
Import QNS QSO SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3 Qac Qah Qdu Qag Qay Ql3 QrG.
Import Qql QcD QbH QRa Q2W QvL Qr0 QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qi6 QdI Qj0 QlJ.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QzE QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP QtW Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QdH QbU Qbk QdL Qi7 Qjx.
Import QaG QgA Qlk Qa2 QaL QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY QyS Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qkx Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qd0 QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qv3 QpU SiteTracker QbQJ Qby Qcx QcY QxF ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qrv Qax QPM QdM QQh QhF QAJ.
Import QDx Qew Qfw QdR QBK Qbf Qc8 Qch Qsa Qav.
Import Q77 QRo Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq Qc7 QaV QbQr QbQt Q2W QzV Qu1 Qns Qab Qad QaJ QZ Qdm Qbz Qbx Qcg Qa1 Qaj QpK Qqa Qag Qcc QkA Qaa QaK QbO QbV QP1 Qyu Qa8 QaJu Qjo QaF Qbl Qai QlL QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QdU Qap QxW Qam Qx5 Qgw Qah QQ QET QN8 QbD.
Import Qpz QcZ Qbt QbX Qrx QDm Qkf QSk Qjr QCO QadL QaU Qja QbG.
Import FrameIterationWork Qba Qay QY Qde Qac Qak Qcv QaC QbJ Qe5 QdY QnJ Qje QcW QiD Qeh QJ QN QG Qpy Qy7 QbZ Qat QaE QT Qaf.
Import QoR QL2 Qa0 QaX Qiq QN9 QmY QhU Qhr QIq.
Import ffi.
Import QT QN Qaa QJ QY0 QlJ QqJ QwG Qkx QBK Qaf QaMf QxF QbQu QN4 QXc QQ Qap QbV Qbf Qa8 QaO Qak QaG QqD QY QyS Qjr Qci QzE Qcv QFz Qxd QtW QaZ QjT QcM Qcg QiD QzV QbQc QrG Qr0 Qwe Qbeo QZ5.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma YgiS(fin:state 64 HostMemory.HostMemory)child rec parent prev:YEp fin child rec parent prev ->
(forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232) ->Yg9s fin.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Cr.
exact(Yg9z fin parent sp cap H1 H7 H19 H20 H21 H22(fun q u args L C=>YgiR fin u q args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L C)).
Qed.
End QJL.
Module Qbep.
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
Import QNS QSO SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3 Qac Qah Qdu Qag Qay Ql3.
Import Qql QcD QbH QRa Q2W QvL.
Import QbQc QrG Qr0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YgiT {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Ygu e parent ->Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232/\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfts e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Ygu ds parent)by(apply(Yftt e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yj ds parent 144=panSem.Word rd)by(unfold Yj;rewrite Mem;exact R144).
assert(R216d:Yj ds parent 216=panSem.Word cp)by(unfold Yj;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yo ds hp)by(unfold Yo;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfTt ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YIf _ _ _ K Evds)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJg;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdJg;left;reflexivity)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfTu ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YIf _ _ _ K Evds)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJg;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdJg;left;reflexivity)),Mem;reflexivity]].
Qed.
Theorem YgiU {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yi guestFn_finish_child)e Ycs sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16/\Yj mid parent 232=Yj e parent 232/\Yj mid parent 8=Yj e parent 8) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Yh0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232/\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg7x e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid&Hcap&Hbase).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Ygu x parent)by(apply(Yftt mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YqY x parent prev)by exact(YfU3 mid x parent prev Memx Room).
assert(Csn:code sn=Yh)by(change(code(Yl sn)=Yh);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg84 sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfTz x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YIf _ _ _ K Evx)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJg;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdJg;left;reflexivity)),Memx;exact Hbase]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydb _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YQ _ _ _ _ Ea Mx)as Ma.
destruct(Yg81 a y parent ew(proj1 Ma)(YIf _ _ _ Ka Evx)Fr(YfTs _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg80 y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfTW x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfTc _ _ _ _(YfTa _ _ _ Pa)Wy a0 H0). }
assert(K:YTO x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfTr _ _ _ Ka Ky k I). }
split;[exact(YIf _ _ _ K Evx)|split;[|split];unfold Yj;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdJg;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdJg;left;reflexivity)),Memx;exact Hbase]].
Qed.
Theorem YgiV {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Ygu e parent ->Yj e parent 144=panSem.Word rd ->Yj e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yi guestFn_finish_child)e Ycs sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj e parent 16/\Yj mid parent 232=Yj e parent 232/\Yj mid parent 8=Yj e parent 8) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Yh0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YF u parent/\Yj u parent 16=Yj e parent 16/\Yj u parent 232=Yj e parent 232/\Yj u parent 8=Yj e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YgiT e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(YgiU e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qbep.
Module EndsPush.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Import lemmas.
Import finite_map.
Import SourceSemantics.
Import asm.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QJw QV5 Qk5 QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import Parameters.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qi6 QdI QbB Qj0 QlJ.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qbv QJ1 QB4 QFY QKJ QFs QBQ QhF QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR QmI QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QbF Qcm Qbs Qbh Qb9 Qcp QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QzE QNH Q7y QSK.
Import QtW QGE QBq Q5B QdT Qet Qew Qfw QvT QQ9 Qcc Qxw QiF Qoj QOP Q74 QdN QhC QpQ QxL QRO QQk QHa QDg QoF QaD QkZ Qar QaH QPY Qb5F Q9M QO9 QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw QcX QaN QbDB Qci Q6h Q8H Qpz Qjr QaO Q5L QAf Qi7 Qjx.
Import Qc0 ProtectedGlobal.
Import Qdv Qf5 Qkz QkM QdH Qe0 Qa6 Qe5 Qlv Qka QdZ.
Import Quq Qgk QjV QkX QkP Qa2 Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg QqR QoI QhN QsH QsE Qfb Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QcY QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QqX Qbt Qd0 QsA.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT Q91 Q76 Q86 Qh5 QMF QhC QQ9 Qqy Qd5.
Import QbQY QQz QPa Qxw Qkz Qgk QHa.
Import QSO QDC QBr QdZ Qei QbD Qd3 Qql QcD QbH QRa QdH.
Import QbU Qbk QdL Qi7 Qjx Qeh QaK QaJ FrameIterationWork Qac.
Import QaG Qay Qa0 Qat QaE QgA Qlk Qa2 QaO QaL QcS Q9k Qom Qmk QCW QuW Q8b Qpj QeP QxO QakY Qy7 QyS Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qkx Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qpz Qv3 QU QpU QaF QZ Qap Qbl QY SiteTracker QbQJ QJ QQ QT QN Qaa Qab Qby Qcx QcY QxF ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf QlL Qc8 Qch Qsa Qaj Qav Qai.
Import QbG Qak Qad Q77 QRo Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq Qc7 QaV QbQr QbQt QkA Q2W Qcv QzV.
Import ffi.
Import QT QN Qaa QJ QY0 QlJ QqJ QwG Qkx QBK Qaf QaMf QxF QbQu QN4 QXc QQ Qap QiD QbV Qbf Qa8 QaO Qak QaG QqD QY QyS Qjr Qci QzE Qcv QFz Qxd QtW QaZ.
Import Qag SiteTracker Qa0 QZ5 QaC.
Open Scope N_scope.
 
Fixpoint ends_push(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "stack_push")
|Seq _ b=>ends_push b|If _ a b=>ends_push a&&ends_push b|Dec _ _ _ a=>ends_push a|DecCall _ _ _ _ a=>ends_push a|_=>false end.
Section EndsPush.
Context {F:Type}(root:prog 64)(fin:state 64 F)(parent sp:word 64).
Hypothesis Site:forall u args z,lreach root fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yj z parent 16=panSem.Word(sp+n2w 1)%w.
Theorem YgiW(x:prog 64*state 64 F):lreach root fin(fst x)(snd x) ->ends_push(fst x)=true ->forall w,evaluate x=(None,w) ->Yj w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros R Q w E.
assert(Go:forall q u,lchild p s q u ->ends_push q=true ->forall w',evaluate(q,u)=(None,w') ->Yj w' parent 16=panSem.Word(sp+n2w 1)%w).
{ intros q u C Qq w' Eq;exact(IH(q,u)(YMs _ _ _ _(Yvh _ _ _ _ C))(lrs _ _ _ _ _ _ R C)Qq w' Eq). }
clear IH;destruct p;cbn[ends_push]in Q;try discriminate Q.
all:lazymatch type of E with|evaluate(Dec ?x ?sh ?e ?a,_)=_=>pose proof E as E0;destruct(YdV _ _ _ _ _ _ E)as(val&u&V&Ea& ->);rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite ?fix_clock_evaluate in E0;rewrite V in E0;destruct(bool_decide _)eqn:S in E0;[apply bool_decide_spec in S|discriminate E0];exact(Go a(set_var x val s)(l_dec x sh e a s val V ltac:(first[exact S|exact(eq_sym S)]))Q u Ea)
|evaluate(Seq ?a ?b,_)=_=>destruct(Ya3 _ _ _ _ E)as(m&Ea&Eb);exact(Go b m(l_seqr a b s m Ea)Q w Eb)
|evaluate(If ?g ?a ?b,_)=_=>apply Bool.andb_true_iff in Q as[Qa Qb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;destruct(eval s g)as[[[wd]| | ]|]eqn:G;try discriminate E;pose proof(l_branch g a b s wd G)as C;destruct(negb _)in C,E;[exact(Go a s C Qa w E)|exact(Go b s C Qb w E)]
|evaluate(DecCall ?k ?sh ?f ?args ?a,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E;destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2;destruct(evaluate(a,_))as[r' last]eqn:Body in E;injection E as -> <-;exact(Go a _(l_cont k sh f args a s b ls rt val z(ex_intro _ vs(conj A(conj L Ck)))Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)]))Q last Body)
|evaluate(panLang.Call ?o ?f ?args,_)=_=>destruct o as[[d h]|];[|discriminate Q];destruct d;[discriminate Q|];destruct h;[discriminate Q|];apply bool_decide_spec in Q;subst f;exact(Site s args w R E)end.
Qed.
End EndsPush.
End EndsPush.
Module Qbeq.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QJw QV5 Qk5 QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import Parameters.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qi6 QdI QbB Qj0 QlJ.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qbv QJ1 QB4 QFY QKJ QFs QBQ QhF QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR QmI QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QbF Qcm Qbs Qbh Qb9 Qcp QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QzE QNH Q7y QSK.
Import QtW QGE QBq Q5B QdT Qet Qew Qfw QvT QQ9 Qcc Qxw QiF Qoj QOP Q74 QdN QhC QpQ QxL QRO QQk QHa QDg QoF QaD QkZ Qar QaH QPY Qb5F Q9M QO9 QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw QcX QaN QbDB Qci Q6h Q8H Qpz Qjr QaO Q5L QAf Qi7 Qjx.
Import Qc0 ProtectedGlobal.
Import Qdv Qf5 Qkz QkM QdH Qe0 Qa6 Qe5 Qlv Qka QdZ.
Import Quq Qgk QjV QkX QkP Qa2 Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg QqR QoI QhN QsH QsE Qfb Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QcY QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QqX Qbt Qd0 QsA.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT Q91 Q76.
Import Q86 Ql3 QbX Qnr Qh5 QbD QMF QhC SiteTracker.
Import QQ9 Qdu Qqy QoI Qd5 Qao QbQY QQz QPa Qxw QAK QbQZ Qyx Qkz Qgk Qei QdH QHa QbQb.
Open Scope N_scope.
 
Theorem YgiX {F} (s t:state 64 F)ev base capacity sp ret:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n capacity<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yj t ev 8=panSem.Word base/\Yj t ev 232=panSem.Word capacity/\Yj t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Gap Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u capacity _(YeI x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp/\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S&C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true)by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite S in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(sp=n2w 1024))eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity)in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(YbUT y v ev base sp capacity ret M Fr Ev Base Cap S Gap Room Wid Body)as(Gl&Slot&C' &H).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
split;[exact(eq_trans Globals Gl)|unfold Yj in*;rewrite Mem;auto].
Qed.
 
Lemma YgiY {F}(x z:state 64 F)args body ls rt rv ev base sp cap:mapped x ->YH ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->Yj x ev 8=panSem.Word base ->Yj x ev 16=panSem.Word sp ->Yj x ev 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n ev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->globals z=globals x/\Yj z ev 8=panSem.Word base/\Yj z ev 232=panSem.Word cap/\Yj z ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev B S C Room Lim Gap Enter Run.
destruct(YDe x args body ls rt(proj1 M)Enter)as(-> &Width).
exact(YgiX(set_locals ls(dec_clock x))z ev base cap sp rv M Fr Ev B S C Room Lim Gap Width Run).
Qed.
End Qbeq.
Module Qber.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbI QaF QJ Qaf QN QT QP2 QoD Qap QZ QbU QQ ProtectedGlobal Qag Qfb QdT QcR Qbe Qah Qet Qew Qfw QiF QvT Qnr QQ9 Qdu Qcc SiteTracker Qao Qaa Qbu QbX Ql3 QaU QY Qxw.
Import panSem.
Import QiF Qoj QcA Qe0 QOP Q74 QdN QG QhC QpQ Qbg.
Import QxL QRO QQk QHa QMF QPa QDg Qbu Qbn QaU QaF QbD QU QN QT Qaf Qab QQ QoF Qdv QaD QkZ QY QaJ ProtectedGlobal QP2 QoD Qao QaA Qar QbU Qhy Qnr Ql3 QbG Qbe Qae Qad QaH Qac Qap.
Import QPY Qb5F Q9M QO9 QaP QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw Qak QcX QaN Qah QbDB Qfb Qax Qag Qdu Qci Qhr QcR Q0s QJ.
Import SiteTracker Q6h Qaa Q8H Qpz Qjr QaO Q5L QAf.
Import lemmas.
Import QT QN QU Qbk QdL Qi7 Qap QaF Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA.
Import alignment.
Import alist.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT.
Import extra.
Import Q91 Q76 Q86 Qnr Qh5 QMF QhC QQ9 Qqy QoI Qd5.
Import QbQY QQz Qyx QPa Qxw QAK.
Import QNS QSO SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3 Qac Qah Qdu Qag Qay Ql3 QrG.
Import Qql QcD QbH QRa Q2W QvL Qr0 QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qi6 QdI Qj0 QlJ.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QzE QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP QtW Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QdH QbU Qbk QdL Qi7 Qjx.
Import QaG QgA Qlk Qa2 QaL QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY QyS Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qkx Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qd0 QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qv3 QpU SiteTracker QbQJ Qby Qcx QcY QxF ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qrv Qax QPM QdM QQh QhF QAJ.
Import QDx Qew Qfw QdR QBK Qbf Qc8 Qch Qsa Qav.
Import Q77 QRo Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq Qc7 QaV QbQr QbQt Q2W QzV Qu1 Qns Qab Qad QaJ QZ Qdm Qbz Qbx Qcg Qa1 Qaj QpK Qqa Qag Qcc QkA Qaa QaK QbO QbV QP1 Qyu Qa8 QaJu Qjo QaF Qbl Qai QlL QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QdU Qap QxW Qam Qx5 Qgw Qah QQ QET QN8 QbD.
Import Qpz QcZ Qbt QbX Qrx QDm Qkf QSk Qjr QCO QadL QaU Qja QbG.
Import FrameIterationWork Qba Qay QY Qde Qac Qak Qcv QaC QbJ Qe5 QdY QnJ Qje QcW QiD Qeh QJ QN QG Qpy Qy7 QbZ Qat QaE QT Qaf.
Import QoR QL2 Qa0 QaX Qiq QN9 QmY QhU Qhr QIq.
Import ffi.
Import Qaa QY0 QlJ QqJ QwG Qkx QBK QaMf QxF QbQu QN4 QXc Qbf QqD QyS Qjr Qci QzE Qcv QFz Qxd QtW QaZ QjT QcM Qcg QiD QzV QbQc QrG Qr0 Qbeo.
Import QJ QbX Qaf Qbt ProtectedGlobal.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QJw QV5 Qk5 QbQb.
Import Qag SiteTracker Qa0 QZ5 QaC.
Import QJL Qbep EndsPush Qbeq Qwe.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma YgiZ {F}(s z:state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,s)=(None,z) ->exists vs b ls rt v u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\clock s<>0/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\z=set_locals(locals s)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]u]eqn:Run;[destruct r0 as[| | | |v|tag exn|evt]|];try solve[discriminate E];try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E].
destruct(bool_decide(shape_of v=rt))eqn:Sv in E;cbn[negb]in E;[|discriminate E].
injection E as<-;exists vs,b,ls,rt,v,u;auto.
Qed.
 
Theorem Ygia(fin:state 64 HostMemory.HostMemory)child rec parent prev:YEp fin child rec parent prev ->
(forall sn mid,lreach(Yi guestFn_finish_child)fin Ycs sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8) ->exists sp cap,Yj fin parent 16=panSem.Word sp/\Yj fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\
forall u args z,lreach(Yi guestFn_finish_child)fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yj z parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Cr.
exists sp,cap;split;[exact H19|split;[exact H20|split;[exact H21|]]].
intros u args z L E.
destruct(YgiV fin u _ args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L ltac:(split;reflexivity))as(Act&K16&K232&K8).
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ L))as Mu.
destruct(YgiZ u z _ args E)as(vs&b&ls&rt&v&u' &A&Lk&Ck&Run& ->).
destruct(YgiY u u' args b ls rt v parent base sp cap Mu H7 Act
ltac:(rewrite K8;exact H18)ltac:(rewrite K16;exact H19)ltac:(rewrite K232;exact H20)H21 H22 H23(ex_intro _ vs(conj A(conj Lk Ck)))Run)as(_&_&_&Hh).
exact Hh.
Qed.
End Qber.
Module Qbes.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeY QY QA2 QU QaC Qa0 Qber QJ Qac Qri QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygib:prog 64:=panLang.Call(Some(Some(Local,strlit "csnap"),None))(strlit "state_snapshot")[].
Definition Ygic f:prog 64:=panLang.Call(Some(None,None))f[Var Local(strlit "target")].
Definition Ygid:=Seq(Ygic(strlit "destroy_storage"))
(Seq(Ygic(strlit "mark_account_created"))(Ygic(strlit "increment_nonce"))).
Lemma Ygie(s u:S)m:code s=Yh ->Ya s(strlit "cm")m ->evaluate(Ygib,s)=(None,u) ->Yl u=Yl s/\Ya u(strlit "cm")m.
Proof.
intros C Cm Call.
assert(D:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yh(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite evaluate_eqn in Call;cbn[Ygib evaluate_body OPT_MMAP]in Call;rewrite C,Fn in Call.
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(panLang.Return _,_))as[[r|]z]eqn:Run;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
rewrite(return_state _ _ _ _ Run);split;[reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm.
Qed.
Lemma Ygif(s z:S)m ca:code s=Yh ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->evaluate(Yghv,s)=(None,z) ->exists x last,reached Yghv s Ygid x/\Yl x=Yl s/\
Ya x(strlit "target")ca/\evaluate(Ygid,x)=(None,last) /\Yl z=Yl last.
Proof.
intros C Cm Cell Run.
change(Yghv)with(Seq Ygib(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))Ygid))in*.
destruct(Ya3 _ _ _ _ Run)as(u&Snap&Rest).
destruct(Ygie _ _ _ C Cm Snap)as(Eq&M).
destruct(YdV _ _ _ _ _ _ Rest)as(v&last&Arg&Body& ->).
destruct(YX9 _ _ _ _(Ybe _ _ _(n2w 32)M)Arg)as(w& -> &Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem.
unfold Yj in Cell;rewrite Cell in Mem;injection Mem as<-.
exists(set_var(strlit "target")(ValWord ca)u),last;split.
- eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Snap)]|].
exact(dec_run _ _ _ _ _ _ Arg eq_refl).
- split;[exact Eq|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Body eq_refl)]].
Qed.
Lemma Ygig(s t:S)f key body ca:code s=Yh ->FLOOKUP Yh f=Some([(key,One)],(body,One)) ->Ya s(strlit "target")ca ->evaluate(Ygic f,s)=(None,t) ->exists en last ret,reached(Ygic f)s body en/\Yl en=Yl s/\
Ya en key ca/\evaluate(body,en)=(Some(panSem.Return ret),last) /\
Yl t=Yl last/\Ya t(strlit "target")ca.
Proof.
intros C Fn H Call.
destruct(YgiZ _ _ _ _ Call)as(vs&b&ls&rt&v&u&Args&Lookup&Clock&Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite H in Args;injection Args as<-.
assert(Entry:QJ.entry_call s f[Var Local(strlit "target")]b ls rt).
{ exists[ValWord ca];split;[cbn[OPT_MMAP eval];rewrite H;reflexivity|auto]. }
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
lazymatch type of Lookup with context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T in Lookup end.
injection Lookup as<- <- <-.
eexists _,u,v;split;[eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]|].
split;[reflexivity|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];change(FLOOKUP(FEMPTY|+ (key,ValWord ca))key=Some(ValWord ca));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Run(conj eq_refl H))]].
Qed.
End Qbes.
Module Qbet.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBp QbeY Qbes QY QT QU Qa0 Qaf QJ Qac Qaa QN QbeZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygih(s:S)ca body(u v:S):Prop:=reached(Yi guestFn_start_child)s body u/\Ya u(strlit "addr")ca/\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).
Definition creation_trace(s:S)ca z:Prop:=exists a b c d e f,Yl a=Yl s/\Ygih s ca(Yi guestFn_destroy_storage)a b/\
Yl c=Yl b/\Ygih s ca(Yi guestFn_mark_account_created)c d/\
Yl e=Yl d/\Ygih s ca(Yi guestFn_increment_nonce)e f/\
Yl z=Yl f.
Theorem Ygii(s t:S)m ca r:code s=Yh ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yj s m 32=panSem.Word ca ->Yqp r ->evaluate(Yi guestFn_start_child,s)=(r,t) ->exists z last,Y69 s z/\creation_trace s ca z/\reached(Yi guestFn_start_child)s YTo z/\
evaluate(YTo,z)=(r,last) /\Yl t=Yl last.
Proof.
intros C Cm Kind Cell Flow Run.
destruct(Yghw s t m r C Cm Kind Flow Run)as(z&last&Site&M&Init&Guard&Rest&End).
exists z,last;split;[exact(Yghx _ _ Kind Init)|split;[|auto]].
destruct(Ygif(set_var(strlit "csnap")(ValWord(n2w 0))s)z m ca C M Cell Init)as(x&fin&At&Eq&Target&Writes&Out).
pose proof(Yn _ _ _ _ _ _ Site At)as W.
destruct(Ya3 _ _ _ _ Writes)as(y&Delete&More).
destruct(Ya3 _ _ _ _ More)as(w&Mark&Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(Ygig x y(strlit "destroy_storage")(strlit "addr")(Yi guestFn_destroy_storage)ca(YP _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(Ygig y w(strlit "mark_account_created")(strlit "addr")(Yi guestFn_mark_account_created)ca(YP _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c&d&v' &Q&D&Adr&Mk&E&Tw).
destruct(Ygig w fin(strlit "increment_nonce")(strlit "addr")(Yi guestFn_increment_nonce)ca(YP _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e&f&v'' &R&F&Arg&Inc&G&_).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply Yn;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply Yn;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(Yn _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End Qbet.
Module Qbeu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeX Q0m Qhe Qyf Qben QBp QbeY QO1 Qbet Qb6 Qyq QKp Qar QT QaJ QaD QQ Qa6 Qab QJ Qac Qah Qaa QN Qaq QdC QG Qb0 Qap Qm5 QB9 Qgw QY QU QQG QFy QbeZ Qbek QbbD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).
Lemma Ygij(x y:S)ca:Yl y=Yl x ->Tables x ->Key x ca ->Tables y/\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(Yel x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yca x y bs tx msg fence first ca(Ya4 x y _ _ _ _ _ Eq)K).
Qed.
Definition Ygik(h:S)second(en:S)ca o(last t:S) (r:option(result 64)):Prop:=exists after ev rec sender sp fp m fin,Yl fin=Yl last/\
Yl t=Yl fin/\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
reached(creation_body second)h(nonce_tail false)after/\
reached(nonce_tail false)after(Yi guestFn_start_child)en/\
Yqp o/\evaluate(Yi guestFn_start_child,en)=(o,fin) /\
Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\
Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\
Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\
Ya en(strlit "out_size")(n2w 0) /\YiZ en YfI/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\
globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\
Yj en m 16=panSem.Word sender/\Yj en m 32=panSem.Word ca/\
Yj en m 152=Yj after ev 168/\Yj en m 160=Yj after ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
YH ev/\w2n rec+104<=w2n ev/\Yaz after ev rec/\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
YcL bs sender/\Ycb en bs tx msg fence first ca/\
~YcL bs ca/\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
YgiH bs tx msg fence first after ev rec.
Theorem Ygil input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped h ->Yghm s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca c endmark e f z last o,Ygik h second en ca o last t r/\Y69 en z/\YZe en c/\reached(creation_body second)h(Yi guestFn_start_child)en/\
reached YA d(Yi guestFn_mark_account_created)c/\
mapped c/\Tables c/\Key c ca/\YLu en c bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory c a=memory en a) /\
(forall a,YB msg 176 a ->memory c a=memory en a) /\
Ygih en ca(Yi guestFn_mark_account_created)c endmark/\
Yl e=Yl endmark/\Ygih en ca(Yi guestFn_increment_nonce)e f/\
Yl z=Yl f/\reached(Yi guestFn_start_child)en YTo z/\
Yqp o/\evaluate(YTo,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(YgiN s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)as(x&ev&rec&ca&sender&sp&fp&m&en&fin&o&Facts).
pose proof Facts as(_&_&At&Next&Flow&Run&Cm&Kind&_&_&_&_&_&_&Low&_&_&_&Gl&_&Cell&_&_&Outside&_&_&_&T&_&K&_).
pose proof(YgiO x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At Next)as Reach.
pose proof(Yn _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(Ygii en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc& (a&b&c&v&e&f&A& (Del&_&ret&Done) &B&Mark&E&Inc&F) &Guard&Rest&Exit).
destruct(Ygij en a ca A Te K)as(Ta&Ka).
destruct(YgiC input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Site(Yn _ _ _ _ _ _ Dispatch Del)Eq Layout(path_mapped _ _ _ _ Me Del)Ta Ka SK Before After Done)as(Tb&Kb&Step&High&Msg).
destruct(Ygij b c ca B Tb Kb)as(Tc&Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(Ygi0 a b guestFn_destroy_storage ret(proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl)Done k0 Mem). }
refine(conj Reach(conj(Yn _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark))
(conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(YDK en a c _ _ _ _ _ _(YDK a b c _ _ _ _ _ Step _)).
+exact(YuW en a _ _ _ _ _(f_equal Yy A)(f_equal memaddrs A)(f_equal be A)).
+exact(YuW b c _ _ _ _ _(f_equal Yy B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End Qbeu.
Module Qbev.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QaA QaB Qhe Qb6 Qbeb QXe QY QT QU QQ Qac Qah QiI QzI Qaq QdC Qas QaQ Qae Qbq QaW Qcp Qay Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdZ 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YSP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->Ycb s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->R t/\Yb8 s t bs tx msg fence first/\
(forall a,w2n Yz<=w2n a ->memory t a=memory s a) /\forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypj in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybn s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yx stored))in Stored;change(Yj s tx 56=Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ylk s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yx row))by(change(Yj(Yl en)tx 56=Word(Yx row));rewrite Entry;exact Cell).
pose proof(Yel s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(YhF s en hp row(f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgVr en bs tx msg fence first addr created_row hp row(Yca s en bs tx msg fence first addr(Ya4 s en _ _ _ _ _ Entry)Safe)Member eq_refl Ce Pe(proj1 RowE))as Query.
destruct(Ygi3 en fin bs pl rows n bo arr tx log builder msg fence first
hp created_row row addr(n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi
Query Me T K V Body)as(Last&Frame).
split.
- exact(Yel fin(empty_locals mid)bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)Last).
- split.
+intros X RX.
pose proof(Ya4 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2p en(Yx row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf2s en fin bs tx msg fence first created_row(Yx row)addr(n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post&_).
exact(Ya4 fin(empty_locals mid)bs tx msg fence first Exit X(YdY fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
+split.
{ intros a High;change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry;exact(YLl en fin hp row addr(n2w 1)value(proj1 RowE)Pe Hi Me T K V Body a High). }
intros a Own.
assert(CellIn:YB fence(w2n first-w2n fence)a)by(unfold YB in*;lia).
change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry.
exact(Frame fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))CellIn).
Qed.
End Qbev.
Module Qbew.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeX Q0m Qhe Qyf Qben QBp QbeY QO1 Qbet Qb6 Qyq QKp Qar QT QaJ QaD QQ Qa6 Qab QJ Qac Qah Qaa QN Qaq QdC QG Qbev Qbeu QU QQG QFy QbeZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).
Theorem Ygim input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped h ->Yghm s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca e f z last o,Ygik bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y69 en z/\YZe en e/\
reached(creation_body second)h(Yi guestFn_start_child)en/\
reached YA d(Yi guestFn_increment_nonce)e/\
mapped e/\Tables e/\Key e ca/\Yb8 en e bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory e a=memory en a) /\
(forall a,YB msg 176 a ->memory e a=memory en a) /\
Ya e(strlit "addr")ca/\(exists ret,evaluate(Yi guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\
Yl z=Yl f/\reached(Yi guestFn_start_child)en YTo z/\
Yqp o/\evaluate(YTo,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(Ygil s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Path Eq Layout SK Before After M Loss)as(en&ca&c&v&e&f&z&last&o&Init&Loc&Keys&Reach&_&Mc&Tc&Kc&Step&High&Msg&
(_&Addr&ret&Mark) &E& (Visit&Arg&Run) &F&Guard&Flow&Tail).
destruct(YSP c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&Words).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ygij bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te&Ke).
pose proof(Yn _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(Ygi0 c v guestFn_mark_account_created ret(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem). }
refine(conj Reach(conj(Yn _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce)
(conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(Ya4 v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption||reflexivity.
Qed.
End Entry.
End Qbew.
Module Qbex.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeX Q0m Qhe Qbed Qbeh Qyf Qbeu QBp Qbew QbeY Qb6 Qyq QeH Qar QT Qan QaJ QCC QaD QQ Qa6 Qab Qai QJ QaV Qac Qaa QN Qaq QdC QG QQG QFy QbeZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).
Theorem Ygin input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped h ->Yghm s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o,Ygik bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y69 en z/\YZe en z/\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory en a) /\
reached(creation_body second)h(Yi guestFn_start_child)en/\
Tables z/\Key z ca/\Yb8 en z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory en a) /\
reached(Yi guestFn_start_child)en YTo z/\
Yqp o/\evaluate(YTo,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Ygim s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r
D Site Route Eq Layout SK Before After M Loss)as(entry&ca&e&f&z&last&o&Init&Loc&Keys&Reach&At&Me&Te&Ke&Pass&High&Msg&Arg& (ret&Run) &F&Guard&Flow&Tail).
pose proof(YaO _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(YgiB input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D(Yn _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Message&Scratch&Body&End).
pose proof(Yn _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&B&_).
destruct(Ylm input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(Ygi5 en fin bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)as(New&Idx&Fields&All&Keep&Hi&Words).
pose proof(eq_trans F End)as Final.
destruct(Ygij bs pl rows n bo arr tx log buf msg fence first fin z ca Final(conj New(conj Idx(conj Fields All))) (Yca en fin _ _ _ _ _ _ Keep Kc))as(Tz&Kz).
exists entry,ca,z,last,o.
split;[exact Init|split;[exact Loc|]].
assert(Sp:forall sp,FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp)).
{ intros sp H;rewrite Keys;[exact H|cbn[frame_keys List.map List.In];auto 8]. }
split.
{ destruct Init as(x&ev&rec&sender&sp&fp&m&fin0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Gl&_).
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(apply Sp;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(Ygi0 en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros sp H q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch sp(Sp sp H))q Low Above);exact(High q Low). }
refine(conj Reach(conj Tz(conj Kz(conj _(conj _(conj Guard(conj Flow Tail))))))).
- intros X H;exact(Ya4 fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros a In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption||reflexivity.
Qed.
End Entry.
End Qbex.
Module Qbey.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeX Q0m Qhe Qbea QQG Qbex QbeZ Qbeu QbeY Qb6 Qyq Qar QY Qgw QU Qan QaJ QZ QFy QaD QQ Qa6 Qab Qai QAn QJ Qac Qaa QN Qaq QdC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).
Theorem Ygio input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped h ->Yghm s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o m,Ygik bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\
Y69 en z/\YZe en z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
Ya z(strlit "contract_address")ca/\YiZ z(strlit "csnap"::YfI) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m/\w2n m+176<=dimword 64/\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yj z m 32=panSem.Word ca/\
reached YA d YTo z/\
Tables z/\Key z ca/\Yb8 en z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory en a) /\
Yl t=Yl last/\
((exists x,r=o/\o=Some(Exception(strlit "EvmErr")x) /\Yl last=Yl z) \/
(exists v depth w,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\Yj z m 128=panSem.Word depth/\w2n depth<=1024/\
reached YA d YfK z/\evaluate(YfK,z)=(o,last))).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Ygin s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)as(en&ca&z&last&o&Init&Loc&Keys&Hi&At&T&K&Keep&Words&Guard&Flow&Run).
pose proof Init as(x&ev&rec&sender&sp&fp&m&fin&Back&Out&Result&_&_&_&_&Cm&Kind&Ca&_&_&_&_&Scalars&Low&Start&Room&_&Gl&_&Target&_).
assert(Ptr:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(High:forall a,w2n m<=w2n a ->memory z a=memory en a)by(intros;apply(Hi m Ptr);lia).
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Route At)Guard)as G.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Guard)as Mz.
pose proof Loc as(Snap&Names).
exists en,ca,z,last,o,m.
split;[exact Init|split;[exact Loc|split;[exact Keys|]]].
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfI List.map List.In];auto 8);exact Ca|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
pose proof(w2n_lt sp)as Bound.
split;[lia|split;[lia|split;[exact High|]]].
split.
{ unfold Yj;rewrite High;[exact Target|rewrite Yq by lia;lia]. }
refine(conj G(conj T(conj K(conj Keep(conj Words _))))).
split;[exact(eq_trans Out Back)|].
destruct(Yghz en z last m o(proj1 Mz)Loc Cm Flow Run)as[Bad|(v&dep&Ret&Cell&Depth&Next&Tail)].
- destruct Bad as(x0&Err&Same).
destruct Result as[(v&w&V&_)|(ex&_&R)];[rewrite Err in V;discriminate|].
left;exists x0;auto.
- destruct Result as[(rv&w&_&R)|(ex&X&_)];[|rewrite Ret in X;discriminate].
right;exists v,dep,w;split;[exact R|];exact(conj Ret(conj Cell(conj Depth(conj(Yn _ _ _ _ _ _ G Next)Tail)))).
Qed.
End Entry.
End Qbey.
Module Qbez.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qdr QkY QyC Qgw QT QU QaZ QAn QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ygip {F} root(start caller endcall:state 64 F)m rv:code caller=Yh ->Ya caller(strlit "cm")m ->Ya caller(strlit "kind")(n2w 2) ->reached root start YfK caller ->evaluate(YfK,caller)=(Some(panSem.Return rv),endcall) ->exists en opened frame ready,reached root start(Yi guestFn_frame_open)en/\
Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\Yl en=Yl caller/\
evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start YmI ready/\Yl ready=Yl opened/\locals ready=locals caller/\
evaluate(YmI,ready)=(Some(panSem.Return rv),endcall).
Proof.
intros Cc Cm K At Run.
change(evaluate(Seq(discard "frame_open" Y3G)YmI,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y3G)YmI)caller)in At.
destruct(Yqx _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y3G p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y3G extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,Yadf in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready.
exact(conj Reach0(conj eq_refl(conj eq_refl(conj eq_refl(conj Call(conj(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))(conj eq_refl(conj eq_refl Rest)))))))).
Qed.
End Qbez.
Module Qbf0.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QY Qgw QT QU QQ QJ Qah Qmv QN.
Open Scope N_scope.
 
Theorem creation_resume_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdBc R fs_ok)(s t:state 64 F)rec ret:R YmI s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,R(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall m,Ya s(strlit "contract_address")m ->Yj entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yj entry rec k=Yj s rec k) /\(forall a,~YI1 rec a ->memory entry a=memory s a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YmI in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold Yawv in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YI0,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YI0 ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YI0 List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfI List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YI0)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YI0 u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 88 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
Theorem Ygiq {F} root(start s t:state 64 F)rec ret:reached root start YmI s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall m,Ya s(strlit "contract_address")m ->Yj entry rec 88=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yj entry rec k=Yj s rec k) /\(forall a,~YI1 rec a ->memory entry a=memory s a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof. exact(creation_resume_marks_R(reached root start)(YdBd root start fs_ok)s t rec ret). Qed.
End Qbf0.
Module Qbf1.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qbez Qbf0 QY Qgw QT Qa2 QU QcZ QQ Qmy QAn QJ Qac Qah Qmv QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ygir {F} root(start z t:state 64 F)m ca ev rec sp ret:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->YiZ z(strlit "csnap"::YfI) ->Ya z(strlit "child_mark")sp ->Ya z(strlit "out_start")(n2w 0) ->Ya z(strlit "out_size")(n2w 0) ->Ya z(strlit "contract_address")ca ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->reached root start YfK z ->evaluate(YfK,z)=(Some(panSem.Return ret),t) ->exists en opened child cr entry final out,reached root start(Yi guestFn_frame_open)en/\Yl en=Yl z/\
Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\
evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child/\YiM entry cr ev rec(n2w 2)m/\
Yj entry cr 48=panSem.Word sp/\Yj entry cr 72=panSem.Word(n2w 0) /\
Yj entry cr 80=panSem.Word(n2w 0) /\Yj entry cr 88=panSem.Word ca/\
(forall a,~YI1 cr a ->memory entry a=memory opened a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(Ygip root start z t m ret(proj1 M)Cm Kind Reach Run)as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y3g en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbPg en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YQ _ _ _ _ Open Me)).
assert(Sr:YiZ ready(strlit "csnap"::YfI))by(unfold YiZ,Ya;rewrite L;exact Sc).
destruct(Ygiq root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)as(entry&final&out&Site&Mp&Ge&Sp&O&S&A&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold YiM.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Links j J);unfold Yj;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj(Sp sp _)(conj(O _ _)(conj(S _ _)(conj(A ca _)(conj _(conj Call End)))))).
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qbf1.
Module QOy.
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
Import QFa Qhe QQF QT Qag Qa2 QZ Qvc QQ QoD Qm3 QN QdC Qae Qbo QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YU2(pre opened entry:S)child bs pl rows n bo arr tx log builder msg fence first ca:mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->evaluate(Yi guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->
(forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->Ybv pre bs pl rows n bo arr tx log builder msg fence first ->Ycb pre bs tx msg fence first ca ->Ym7 pre entry bs tx msg fence first/\
Ybv entry bs pl rows n bo arr tx log builder msg fence first/\
Ycb entry bs tx msg fence first ca/\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low(R&Ix&Fld&Links)Key.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C Check].
rewrite G,(Yar key _ C(Yi guestFn_frame_open,pre) (proj1 M)Check _ _ Open);reflexivity. }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a)by(intros;apply Low;lia).
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yo;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(Yse pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yi0 pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[QaW.tx_rows List.In];tauto.
- split;[exact Tables|split].
+refine(Yca pre entry _ _ _ _ _ _ _ Key).
intros owns Rt;exact(Yi0 pre entry _ _ _ _ _ _ Rt D B K L).
+assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite G,(YbI _ _(Ybx _ 10)_ Check pre opened _(proj1 M)Open);reflexivity.
Qed.
End QOy.
Module Qbf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qaj QG2 Qai Qcw QAn QJ QaV Qaa QN QG Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Lemma YXH input ctxt s0 k lower root d z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start root d ->reached root d YfK z ->lower<=clock(snd(evaluate(root,d))) ->Y8 z.
Proof.
intros D start U P R Site Time.
pose proof(YaO _ _ _ _ Site)as End.
destruct(evaluate(YfK,z))as[o last]eqn:Run;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct open_tables as(T1&T2&T3&_).
refine(YkO YdNv start z YfK lower T1 T2 eq_refl eq_refl T3
_ _ _(Yae guestAst _ s0 D)U P eq_refl(Yn _ _ _ _ _ _ R Site)_).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
- lia.
Qed.
End Qbf2.
Module QOz.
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
Import QY QT QU Qcx QcZ QZ QbD Qap QQ QiZ Qgp Qo1 Qmv QiW Qkl QN Qae Qau Qc7 Qxv QjW QjA Qx9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YU3(s opened entry:S)m ca ev rec child cr:mapped s ->Y8 s ->Ybh s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yj s m 32=panSem.Word ca ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~YI1 cr a ->memory entry a=memory opened a) ->YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\
Yj entry child 112=panSem.Word m/\Yj entry m 32=panSem.Word ca/\
(forall a,w2n m<=w2n a ->memory entry a=memory s a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall hp,Yo s hp ->Yo entry hp) /\
Yd8(w2n cr)(globals entry) /\YgX entry child(cr+n2w 103)%w.
Proof.
intros M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaK s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:Yqo s)by(exists rec;exact Prev).
pose proof(YGE s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)Open)as CodeRoom.
destruct(Y5z s opened ev fp m _(proj1 M)Ev Fp Ptr Floor Low Before Fr Open)as(c& [= <-] &Child&_).
pose proof(YG7 s opened _ M(ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom Open Post)as(cc&rc& [= <-] &_&Cur&Bottom&Gap&_).
rewrite G,Cur in C;injection C as<-.
destruct(YTD s opened ev(n2w 2)m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom(Ybp s m 40)(Ybp s m 48)Open)as(ch&Preserve& [= <-] &_&Cut&Cell&_).
destruct(YVm s opened ev(n2w 2)m hp fp m _ M Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ev Cont Kind Msg Open)as(Ho&Heap&_).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yq in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj _(conj High(conj _ _)))))))).
- unfold Yj;rewrite Above;[exact Cell|rewrite Yq by lia;lia].
- unfold Yj;rewrite High;[exact Target|rewrite Yq by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i&I& ->);rewrite Yq in A by lia;lia].
- split.
2:{ split.
- destruct(YbV3 s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite G;exists fp0,sp0;auto.
- destruct(YfTO s opened ev(n2w 2)m fp m(ValWord child)M Ev Cont Kind Msg Fp Ptr
Floor Low ltac:(destruct Ord as(_&_&_&_&Ceiling&_);exact Ceiling)Open)as(ch&cr0& [= <-] &_&C0&_&_&Fresh).
rewrite Cur in C0;injection C0 as<-.
apply(YtJ opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i&I& ->);rewrite !Yq in Later by lia;lia. }
intros q H;unfold Yo in*;rewrite Hp in H;injection H as<-;rewrite G;exact Ho.
Qed.
End QOz.
Module Qbf3.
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
Import Qjh QbYY QbYf Qb6 QT QU Qan Qvc Qm5 QbS Qai QJ Qah Qaa QN Qaq QdC QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Y0x input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yi guestFn_get_account in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->YcL bs ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Yb8 s t bs tx msg fence first/\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
pose proof(YgUY input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first ca
D Site U P Call Time Floor Addr Key I)as Rel.
enough(Tables t/\forall a,YB msg 176 a ->memory t a=memory s a)as(H&W).
{ exact(conj H(conj(fun X V=>proj1(Rel X V))W)). }
set(R:=fun u:S=>Tables u/\
forall a,YB msg 176 a ->memory u a=memory s a).
refine(YMa input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(fun _ _=>eq_refl))_ _ _ _ Call).
- intros u w Frame(L&Msg).
split;[exact(Yel u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Msg)F.
split;[exact(Yse u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yo in Ptr,Before;rewrite Before in Ptr;injection Ptr as<-.
apply Keep;unfold YB in In;lia.
- intros en last rv At Fr Ad(L&Msg)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YgUG input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Key Opt)as(New&Words).
split;[exact New|].
intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End Qbf3.
Module Qbf4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbYj Qhe Qbed QbYX Qb6 QT QCZ QU QaD QQ Qa6 Qab QJ Qaq QdC Qaz Qbv QCI QbLq.
Open Scope N_scope.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Import Parameters.
Theorem Ygis {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YoB tx sender \/Ycb z bs tx msg fence first sender) ->
(YoB tx recipient \/Ycb z bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ Yb8 z t bs tx msg fence first/\
(forall a,scratchStart<=w2n a ->memory t a=memory z a) /\ forall a,YB msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym9 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\
(YoB tx key \/Ycb z bs tx msg fence first key)).
{ destruct(YNd en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgUE z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgUc z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
split;[intros owns Rt;exact(proj1(proj2 Step owns Rt))|exact(conj High Message)].
- destruct(Ygi5 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep(conj High Message))).
Qed.
End Qbf4.
Module Qbf5.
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
Import Qeb QaB QT QU QQ Qn5 QML Qab QJ Qgl Qac Qbm QnS Qaa QaI QN QnQ QaQ Qaid Qaj7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Definition optional_tail_h:=YmT(Yi guestFn_get_account_optional).
Theorem Ygit {F} root(start en result:state 64 F)target rv addr bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached root start(Yi guestFn_get_account_optional)en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Ye6 en tx 8 20 target ->Ya en(strlit "addr")target ->scratchStart<=w2n addr ->YST root start addr ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->memory result addr=memory en addr.
Proof.
intros Ms Visit R Phase Key Floor Witness Run.
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")optional_tail_h en result rv eq_refl Run)as(after&Mark&Tail).
destruct(Yg9Q en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M R Phase Key Mark)as(Ra&Next).
pose proof(Ydc0 en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Yddn en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yw1)by(unfold Yw1;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yi guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yya _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycm after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yg9Q m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M2 Rm(YnK after m tx 8 20 target Fm Next)K2 Write)as(Rz&_).
pose proof(Ydc0 m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Yddn m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yf5Y root start z last target v addr bs pl rows n bo arr tx log builder msg fence first
Ms(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Floor Witness Read)as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qbf5.
