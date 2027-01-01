From Candidate Require Import ProofBatch0095 ProofBatch0096 ProofBatch0097 ProofBatch0098 ProofBatch0090 ProofBatch0054 ProofBatch0084 ProofBatch0006 ProofBatch0000 ProofBatch0070 ProofBatch0058 ProofBatch0067 ProofBatch0034 ProofBatch0007 ProofBatch0022 ProofBatch0018 ProofBatch0036 ProofBatch0001 ProofBatch0035 ProofBatch0089 ProofBatch0057 ProofBatch0055 ProofBatch0045 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0002 ProofBatch0013 ProofBatch0092 ProofBatch0003 ProofBatch0085 ProofBatch0083 ProofBatch0043 ProofBatch0086 ProofBatch0011 ProofBatch0073 ProofBatch0037 ProofBatch0047 ProofBatch0062 ProofBatch0080 ProofBatch0063 ProofBatch0010 ProofBatch0032 ProofBatch0023 ProofBatch0008 ProofBatch0021 ProofBatch0012 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0056 ProofBatch0046 ProofBatch0014 ProofBatch0028 ProofBatch0026 ProofBatch0081 ProofBatch0059 ProofBatch0075 ProofBatch0091 ProofBatch0066 ProofBatch0093 ProofBatch0082 ProofBatch0077 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0072 ProofBatch0040 ProofBatch0044 ProofBatch0064 ProofBatch0065 ProofBatch0078 ProofBatch0087 ProofBatch0088 ProofBatch0069 ProofBatch0053 ProofBatch0051 ProofBatch0049 ProofBatch0076 ProofBatch0030 ProofBatch0074 ProofBatch0019 ProofBatch0029 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0061 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0071.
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
Module Qbdp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbbr Qbd2 QbWk Q7I QbcB QS9 QbdB QPb Qbd3 QFa QVX QI2 QbYd QSu QN5 Qas QZ QT Qao QbE QaE QdH QJ Qab QN QCI Qar Qa6 Qaa QB4 Qbcq Qfs Qbu Qbc8 QbYc Q62 Qjh QnC.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygcs ev rec(x z:S):YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YJP x z ev ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w z/\record_words x z rec.
Proof.
intros Fr Gap Before After(G&D&B&W) ((Wa& ((Rows&Cache) &aa&ak&Linked) &Tx&Saved) &Bf&Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->Yl z ev i=Yl x ev i).
{ intros i Bound N1 N2 N3;unfold Yl;apply W;intros j J Eq.
apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
assert(High:YpI x z ev).
{ intros a A;apply W;intros i I;apply YdDm;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->Yl z ev i=Yl x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ intros i I;unfold Yl;apply W;intros j J Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(w2n_lt ev);pose proof(w2n_lt rec);destruct Fr as(_&Top&_).
change(w2n ev+280<=2965299200)in Top;cbn in J;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);lia. }
split.
2:{ split.
- unfold Yae,Y8 in Bf|-*;unfold Yl in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold YZ,YaI;rewrite G;exact Ga. }
split.
- refine(proj1(YgQu s x bs tx msg fence first ev rec(ev+n2w 112)%w Fr Gap _ x z G D B _(conj Wa(YC7 x x eq_refl)))).
+intros i I Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn[Ykh List.In]in I;lia.
+intros a Away;apply W;intros i I;apply Away;cbn[Ykh List.In]in*;tauto.
- split.
+split.
*split.
-- intros L Seed;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
*exists aa,ak;exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)D B Low Handles).
+split;[exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)D B Low)|].
exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End Qbdp.
Module Qbdq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qae QdH Qv8 Qjm Qadw Qbu Qau QZ.
Open Scope N_scope.
Import Qbc8 Qao Qjh Qa6 Qa8.
Import HostMemory.
Import Parameters.
Import finite_map.
Lemma Ygct {F}(s:state 64 F)hp ev a b:Yfs s hp ev a b ->let tab:=Y8(memory s)ev 168 in tab=Yq a/\Y8(memory s)tab 48=array_order(table_arrays_at a) /\ Y8(memory s)tab 80=n2w(Yc5(table_arrays_at a)).
Proof.
intros(Pa&_&_&_&Ra&_)tab.
destruct(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold tab;rewrite<-Pa;unfold Y8;unfold Yl in Order,Cap;rewrite Order,Cap;repeat split;reflexivity.
Qed.
Lemma Ygcu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b hp stop key:Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ydh t bs pl rows n bo arr tx log builder msg fence first ev a b ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Yx5 s(Y8(memory s)ev 168)key ->Yx5 t(Y8(memory t)ev 168)key.
Proof.
intros(_& (p&R) &_)(_& (q&T) &_)H N Grow(x&X&K).
pose proof(Ydf s hp x H X)as ->.
destruct(Ygct s p ev a b R)as(A&B&C).
destruct(Ygct t q ev a b T)as(D&E&Fld).
exists stop;split;[exact N|].
rewrite B,C,A in K;rewrite E,Fld,D.
destruct K as[[Low|(Hi&Al&Room)]|Outer];[left;now left|left;right;repeat split;auto;lia|now right].
Qed.
Lemma Ygcv(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev a b:YH ev ->YJP s t ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ydh t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Fr(G&D&B&W)Link.
refine(YzV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link ltac:(intros;now rewrite G)D B _ _).
- intros addr Low;apply W;intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia].
- intros i J;unfold Yl;apply W;intros j Small Eq.
apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia.
Qed.
End Qbdq.
Module Qbdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QFG QbWk Q7I QbcB QPb QFa Qbc3 QSu QDp Qas QT QU Qan Qaa Qao Qah Qm2 QaE Qgo Qfs QQ Qa9 Qac Qai QJ Qab QY QN QG QZ QjI QaV Qlz Qbdo QB4 Qbdp Qbc8 QW6 Qbbr QbW Qa6 Qky QS9 Qbdq QbFU Qkl QQM Qadw Qbu Qae Qnl QYK Qjh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygcw input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbU en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YJP en x ev ->reached YbU en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->YcG bs target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in Live ev rec a post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\ (forall i,(i=168 \/i=176) \/i=88 ->Yl post ev i=Yl pre ev i) /\ Yl post ev 216=Yl x ev 216/\ Yfm pre post bs tx msg fence first/\ (forall key,Yx5 pre(Y8(memory pre)ev 168)key ->Yx5 post(Y8(memory post)ev 168)key).
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJP pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJP;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(Ygcs s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(KeyArg:Yem g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpT g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- refine(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z post Fr Gap Clear Before After eq_refl eq_refl eq_refl _).
exact(YgRy input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Run in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Ygr g bs tx target Read KeyArg)as(Kp&Kb).
destruct(Y9u input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run ltac:(lia)St RM Floor target Kp Kb Addr)as(Preserve&High).
split.
+intros q I;transitivity(memory x q).
*change(memory z q=memory g q);apply High;lia.
*apply(proj2(proj2(proj2 Frame)));intros i J Eq.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
subst q;cbn in J;rewrite Yo in I by(change(dimword 64)with 18446744073709551616;lia);lia.
+split.
2:{ split.
{ change(memory z(ev+n2w 216)%w=memory g(ev+n2w 216)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- intros owns R.
assert(Rg:=Yje pre g bs tx msg fence first owns R(proj1(proj2 Frame)) (proj1(proj2(proj2 Frame)))ltac:(intros key _;rewrite<-(proj1 Frame);reflexivity)ltac:(intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia])).
destruct(Preserve owns Rg)as(more&Rz&Ext).
exists more;exact(conj(YhO z post bs tx msg fence first more eq_refl Rz)Ext).
- intros key Safe.
destruct L as((_& (_&aa&ak&Linked) &_) &_).
pose proof(Ygcv pre g bs pl rows n bo arr tx log builder msg fence first ev aa ak Fr Frame Linked)as AtG.
destruct(Yfq g ev rec St)as(sp&Sp&Low&Cap).
destruct(YfZE input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr KeyArg Fr AtG Sp ltac:(lia)Run)as(_&AtZ).
pose proof(proj1 Linked)as(hp&_&_&_&H&_&Hi&_).
assert(Hg:Yn g hp)by(change(Yn x hp);unfold Yn;rewrite(proj1 Frame);exact H).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Path))as Mg.
destruct(YfYO g z(w2n hp)val(proj1 Mg) (ex_intro _ hp(conj Hg(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow&_).
exact(Ygcu pre z _ _ _ _ _ _ _ _ _ _ _ _ ev aa ak hp stop key Linked AtZ H Ptr Grow Safe). }
intros i J;unfold Yl;transitivity(memory x(ev+n2w i)%w).
*change(memory z(ev+n2w i)%w=memory g(ev+n2w i)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia.
Qed.
End Loss.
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
Import QCi Qbd7 Qbd6 Q7I QbcB Qbd3 QbdA QSu Qas QyV QT QdZ Qan Qao QzK Qbo Qfo Qfs Qml QQ Qa9 QeY Qai QbFd Qaq QJ Qab Qaj QN QG QCI Qar QKN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygcx(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\ YeR ev u a/\Ye9 ev u a/\cellP s ev u a(memory s a) /\ (f=strlit "get_account" \/f=strlit "is_account_alive") /\YN site f args/\ reached(before_mark Yb5(Yh f0))h site x/\Live ev u a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "get_account" ->sender_site site=true) /\ ~Live ev u a z.
Theorem Ygcy input ctxt s0 k sys h op ev lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->mapped h ->Yj h=Yj s ->YZ s ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->YgYR s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygcx h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Cold&Site&Bad&Sender&Lost).
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
exfalso.
assert(Mark:price_leaf site=true).
{ destruct Names as[W|[->|N]];[rewrite(proj1(Site W));reflexivity| |contradiction].
unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgaU price_site price_leaf Y4p price_leaf_closed _ _(proj1(Ygaj op Op))h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Yk3 h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E) (conj(YLl bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena(proj1 Cell)Root)Ix)). }
destruct(Ygap op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(Ygat input ctxt s0 k sys h mid x f0 Yb5(Yhu op) (paid_tail op)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order(proj2(Ygaj op Op))Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold(fun Eq _=>Bad Eq)))).
Qed.
End Loss.
End Qbds.
Module Qbdt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Q7I QbcB Qbd3 QSu Qas QyV QT QdZ Qan Qao Qbo Qfs QQ Qa9 Qai Qaq QJ Qab QN QG QCI QY Qac QU QFG QDp Qm2 QkX Qah QaE Qak Qbds QKN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygcz(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\ YeR ev u a/\Ye9 ev u a/\cellP s ev u a(memory s a) /\ (f=strlit "get_account" \/f=strlit "is_account_alive") /\YN site f args/\ reached(before_mark Yb5(Yh f0))h site x/\Live ev u a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "get_account" ->~exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\ YcG bs addr) /\(f=strlit "get_account" ->sender_site site=true) /\ ~Live ev u a z.
Theorem Ygd0 input ctxt s0 k sys h f0 ev lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygcx s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygcz h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Sender&Lost).
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split].
intros -> (target&Addr&Mode);apply Lost.
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(YgRy input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
Qed.
End Loss.
End Qbdt.
Module Qbdu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Q7I QbcB Qbd3 QSu Qas QyV QT QdZ Qao Qbo Qfo Qfs Qml QQ Qaq QJ QN QG QCI Qar QU Qbds Qbdt Qbc3 QbWk QaG QPb Qab QVy.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygd1(h:S)f0 ev:Prop:=exists u a site args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\ YeR ev u a/\Ye9 ev u a/\cellP s ev u a(memory s a) /\ YN site(strlit "is_account_alive")args/\ reached(before_mark Yb5(Yh f0))h site x/\Live ev u a x/\ QJ.entry_call x(strlit "is_account_alive")args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w/\ ~Live ev u a z.
Theorem Ygd2(h:S)op ev: (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YkO bs pl rows n bo arr tx log buf msg fence first s ->Yzo s ev msg bs ->Ygcz s bs pl rows n bo arr tx log buf address msg fence first lo h(Yax op)ev ->Ygd1 h(Yax op)ev.
Proof.
intros Op M Ev E Ga Root Tables Loc(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Bad&Site&Lost).
destruct Names as[->| ->].
- exfalso;apply(Bad eq_refl).
refine(YgXx op h x ev bs site args p ls rt Op M Fr Ev At(Site eq_refl)Here Enter _).
exact(YgMC s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX))))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(YYl op h ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter).
Qed.
End Loss.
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
Import Q7I QbcB Qbd3 QSu Qas QyV QT Qan Qao Qfs QQ Qa9 Qai Qaq QJ Qab QN QG QCI QY Qac QDp QkX Qah QaE Qak Qbds Qbdu Qbd1 Qad Qaa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygd3 input ctxt s0 k sys h f0 ev lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~Ygd1 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout(rec&a&site&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Here&At&LiveX&Enter&Run&Addr&Lost).
apply Lost.
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Loss.
End Qbdv.
Module Qbdw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL Qa1T.
Import backend_common.
Import Qax Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qao QaeN QrP Qq6 Qft.
Local Opaque YT6.
Import Qwj QaeD Qbc.
Example single_quote_read_only:arithmetic_read_only(arithmetic_reader 5)(Yh guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygd4 {F}(s t:state 64 F)key sh es q rv:mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->exists f d(mid last:state 64 F),mapped mid/\Yx mid=Yx s/\ locals mid=locals s|+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\ w2n d<137438953472/\w2n d mod 32=0/\ forall ev cur a b c h i j k l,YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->extra.OPT_MMAP(eval s)es=Some[Yjv a b c h;Yjv i j k l] ->f<>YjW ->Yhy i j k l=n2w 0 \/w2n(Yhy a b c h)+w2n(Yhy i j k l)<=w2n cur+w2n d.
Proof.
intros M Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdFl entry z val(proj1 M)Body)as(f&d& -> &Bound).
destruct(YdGc entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(YdD _(Yb3 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(YI _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur a b c h i j k l Fr Ev Cell A Operands Fin;rewrite Args in Operands;injection Operands as ->.
exact(YdHW entry z ev cur a b c h i j k l f d M Fr Ev Cell A eq_refl eq_refl Body Fin).
Qed.
End Qbdw.
Module Qbdx.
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
Import QN QT Qe7.
Import Ast.
Import QdL Qa1 Qa1T.
Import backend_common.
Import Qet Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import QZ QaG Qao Qc2 Qbm QaI QiF QaeN QrP Qq6.
Local Opaque YT6.
Import Qbdw QaD QaN Qam.
Theorem Ygd5 {F}(s t:state 64 F)ev cur a b c h i j k l fee delta:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->FLOOKUP(locals s)(strlit "s2")=Some(Yjv a b c h) ->FLOOKUP(locals s)(strlit "n2")=Some(Yjv i j k l) ->evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->fee<>YjW ->Yhy i j k l=n2w 0 \/w2n(Yhy a b c h)+w2n(Yhy i j k l)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Roof Al Off Size Run Fin.
destruct(Ygd4 _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&_).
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
destruct(Ygd4 _ _ _ _ _ _ _(YI _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&Cover).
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
specialize(Cover ev(cur+x)%w a b c h i j k l Fr EvV Cell Align).
assert(Args:extra.OPT_MMAP(eval v)[Var Local(strlit "s2");Var Local(strlit "n2")]=Some[Yjv a b c h;Yjv i j k l]).
{ cbn[extra.OPT_MMAP eval];rewrite Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;rewrite Lm,!FLOOKUP_UPDATE;cbn;rewrite Off,Size;reflexivity. }
destruct(Cover Args NZ)as[Z|H];[now left|right];rewrite Add in H;unfold word_add;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbdx.
Module Qbdy.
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
Import QT QN QU Qam Qax Qj4 QbL Qet QdF QfD QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].
Import QaY Qwv Qet QvJ Qvp Qaj QaG.
Definition Ygd6 tail:=DecCall(strlit "need")One(strlit "add_sat") [Var Local(strlit "access_cost");RField 0(Var Local(strlit "x"))] (Seq(discard "charge_gas"[Var Local(strlit "need")])tail).
Theorem Ygd7 {F}(s t:state 64 F)ev gas access fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Ya s(strlit "access_cost")access ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Ygd6 tail,s)=(Some(panSem.Return rv),t) ->fee<>YjW/\exists after:word 64,w2n after+w2n access+w2n fee=w2n gas.
Proof.
intros C Ev Gas Budget X Q Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Add&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,Q in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(YaL1 entry mid access v eq_refl Add)as(need& -> &_).
pose proof(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Tail)as(args&sub&lx&rt&ret&paid&Arg&Lookup&Pay&Rest).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as<-.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,YaTE in Lookup;injection Lookup as<- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(YaeD _ _ _ Pay)as(e&before&Active&Read&Old).
assert(Eu:YF pay ev)by(unfold YF;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YF in Eu;rewrite Eu in Active;injection Active as<-.
unfold Yl in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as<-.
destruct(YX2 pay paid ev gas need ret Eu eq_refl Read Pay)as(after&Cell&Debit).
assert(NZ:ValWord need<>ValWord YjW)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(Y8w entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum&Eq&Total);injection Eq as<-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|exists after;lia].
Qed.
End Qbdy.
Module Qbdz.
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
Import QT QN QU Qa1 Qj4 QaA QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].
Import Qwv Qvp QaG Qbdy Qa53 Qao Qsy Qaj.
Lemma Ygd8 {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Y44 tail,s)=(Some(panSem.Return rv),t) ->fee<>YjW/\w2n fee+100<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
destruct(YdA _ _ _ _ _(QhR.YOe(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yaof eq_refl)Run)as(after&Step&Next).
assert(Data:=@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yaof eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yl after ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ymy(strlit "x")Yaof eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
assert(Access:exists a,Ya after(strlit "access_cost")a/\100<=w2n a).
{ rewrite(evaluate_eqn Yaof)in Step;unfold Yaof at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]| |]|];try discriminate Step;destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[injection Step as<-|discriminate Step].
exists(n2w 3000);split;[unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|change(100<=3000);lia].
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-;exists(n2w 100);split;[unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]. }
destruct Access as(a&A&Floor);destruct(Ygd7 after last ev gas a fee delta tail rv Ca Ea Ga Small A Xa Next)as(Fin&bal&Total);split;[exact Fin|lia].
Qed.
End Qbdz.
Module Qbe0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL Qa1T.
Import backend_common.
Import Qoa QuY.
Local Opaque Yi evaluate.
Import Qao.
Import QaeO QaeD.
Definition Ygd9(cur fee delta:word 64)(gas:N):=let extent:=w2n cur+w2n delta in YVK(extent/32)+(gas-w2n fee)<=200000000/\extent<=10215424.
Lemma YgdA cur fee delta gas:w2n cur mod 32=0 ->w2n delta mod 32=0 ->YVK((w2n cur+w2n delta)/32)=YVK(w2n cur/32)+w2n fee ->YVK(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->Ygd9 cur fee delta gas.
Proof.
intros Al D Price Budget Paid;unfold Ygd9.
assert(B:YVK((w2n cur+w2n delta)/32)<=200000000)by lia.
pose proof(YdHY _ _ B)as Words;rewrite block_memory_words_checked in Words.
assert(A:(w2n cur+w2n delta)mod 32=0)by(rewrite N.add_mod by discriminate;rewrite Al,D;reflexivity).
pose proof(N.div_mod(w2n cur+w2n delta)32 ltac:(discriminate));split;lia.
Qed.
End Qbe0.
Module Qbe1.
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
Import QN QT Qe7.
Import Ast.
Import QdL Qa1 Qa1T.
Import backend_common.
Import Qet Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import QZ QaG Qao Qc2 Qbm QaI QiF QaeN.
Local Opaque YT6.
Import QaD QaN Qam QaeS QaeO Qbe0.
Theorem YgdB {F}(s t:state 64 F)ev cur fee delta gas:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->YVK(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->Ygd9 cur fee delta gas.
Proof.
intros M Fr Ev Len Roof Al Run Budget Paid.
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
apply(YgdA cur(f+g)%w(x+y)%w gas Al Axy);try assumption.
rewrite Add in Py;rewrite Dsum,Fsum,N.add_assoc,Py,Px;lia.
Qed.
End Qbe1.
Module Qbe2.
Import Qab.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL Qa1T.
Import backend_common.
Import Qax Qoa QuY.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qao QaeN QrP Qq6 Qft.
Local Opaque YT6.
Import Qae8 Qbdx Qbdz Qa53 Qh0 Qak1 QaMh Qac3 QCI QaM QeA QJ Qbe1.
Definition YgdC key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2") [Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")] (DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](Y44 tail)).
Definition YgdD(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "extend_memory_cost2")|_=>false end.
Theorem YgdE {F}(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(YgdC key tail,s)=(Some(panSem.Return rv),t) ->exists a b c d i j k l fee delta(u last:state 64 F),FLOOKUP(locals s)(strlit "out_start")=Some(Yjv a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(Yjv i j k l) /\ reached(YgdC key tail)s(Y44 tail)u/\ FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y44 tail,u)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCe[strlit "out_start";strlit "out_size"]s u/\ Yx u=Yx s/\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YgdC key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yht);(strlit "n1",Yht);(strlit "s2",Yht);(strlit "n2",Yht)],(Y94,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFP v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFP v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdFo entry z value C Body)as(f&delta& -> &Limit).
pose proof(YddE entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd6o st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yl u ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygd8 u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YCe[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(YgdB entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(Ygd5 entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End Qbe2.
Module Qbe3.
Import Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRk QLT QoC QT QN QQ Qao QZ Qe8 Qbb Qax QeA QiF Qa3 Qak Qbm Qd5 Qc2 QgS Qa6 QJ.
Open Scope N_scope.
Lemma YgdF {F}(s t:state 64 F)key f args ev cost:YsM f=Some cost ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YyC s t key f args ->globals t=globals s/\forall off,off<232 ->off<>16 ->Yl t ev off=Yl s ev off.
Proof.
intros Check M Fm Ev(vs&b&ls&sh&rv&z&Args&Look&Run& ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YsM in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*;destruct(Yl en ev 16)as[sp]eqn:S.
assert(R:eval en(YgZ 16)=Some(ValWord sp))by(apply(Ye4 en ev 16 sp Ev);[apply(Ycn en ev 16 M Fm);lia|exact S]).
destruct(YFR en z ev sp rv Ev R Run)as(G&_&Other);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply(Other(ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !Qaa.Yo in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxl(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G&Mem);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem(ev+n2w off)%w);left;rewrite YwQ by lia;lia.
Qed.
Theorem YgdG {F} fuel p root(start s t:state 64 F)ev ret tail n:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\globals u=globals s/\ forall off,off<232 ->off<>16 ->Yl u ev off=Yl s ev off.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Site E.
Ltac same_pricing_scan S st last:=injection S as<- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]].
- same_pricing_scan Scan s t.
- destruct p;try solve[same_pricing_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(YsM f)as[cost|]eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YyC s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(YgdF s mid _ f _ ev cost Price M Fm Ev Bind)as(G&Keep).
destruct(IH rest mid last q consumed Next(YI _ _ _ _ Call M)Fm(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))G)Ev)At Body)as(u&final&R&Tail&Exit&Gu&Cells).
exists u,final;split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End Qbe3.
Module Qbe4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QpZ QQ QaI Qam Qao QaD.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import Qae6 QU QT Qa1 Qbe QZ Qbm Qc2 Qmc QiH.
Local Opaque evaluate.
Import Q4X Qsy Qag Qck QaD QaG Qoa QaA.
Theorem YgdH {F}(s t:state 64 F)ev len delta rv:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word len ->Ya s(strlit "expand_by")delta ->evaluate(Ydc,s)=(Some(panSem.Return rv),t) ->Yl t ev 32=panSem.Word(len+delta)%w.
Proof.
intros M Fr Ev L D Run;rewrite expansion_split in Run.
assert(G:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(delta=n2w 0)then n2w 1 else n2w 0)))by(cbn[expand_quantity eval];rewrite D;reflexivity).
destruct(Y7Z s t _(panLang.Return(panLang.Const(n2w 0)))expansion_decls rv eq_refl Run)as(w&Test&Path);rewrite G in Test;injection Test as<-.
destruct(bool_decide(delta=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst delta;rewrite(proj1 WORD_ADD_0).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Path.
apply Yp5 in Path;subst t;exact L.
- change(evaluate(expansion_decls,s)=(Some(panSem.Return rv),t))in Path;unfold expansion_decls in Path.
destruct(returned_decl _ _ _ _ _ _ _ Path)as(v1&u1&R1&B1& ->).
rewrite(Ye4 s ev 32 len Ev(Ycn s ev 32 M Fr ltac:(lia)eq_refl)L)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cs:=st)in R3 end.
assert(CL:Ya cs(strlit "len")len)by(apply Yat;[discriminate|apply YaT]).
assert(CD:Ya cs(strlit "expand_by")delta)by(apply Yat;[discriminate|apply Yat;[discriminate|exact D]]).
change(eval cs(Y7c "len" "expand_by")=Some v3)in R3;rewrite(Y29 _ _ _ _ _ CL CD)in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?st)=_=>set(entry:=st)in B3 end.
assert(New:Ya entry(strlit "nlen")(len+delta)%w)by apply YaT.
unfold capacity_body,YdFb in B3.
destruct(YaE(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(v&Grow&Tail).
destruct(YaE(YGF clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(z&Clear&End).
destruct(YcV _ _ _ _ _ _ End)as(final&Put&Ret);apply Yp5 in Ret;subst u3.
assert(NE:Ya z(strlit "nlen")(len+delta)%w).
{ unfold Ya;rewrite(Ymy(strlit "nlen")(YGF clear_address expand_quantity)eq_refl v z None Clear Logic.I),(Ymy(strlit "nlen")(If expansion_cond growth_arm panLang.Skip)eq_refl entry v None Grow Logic.I);exact New. }
pose proof(Yap(strlit "ev")Ynj(proj1 active_writer_table) ((If expansion_cond growth_arm panLang.Skip),entry) (proj1 M)eq_refl _ _ Grow)as Ev1.
pose proof(Yap(strlit "ev")Ynj(proj1 active_writer_table) (YGF clear_address expand_quantity,v) (eq_trans(evaluate_code_invariant _ _ _ _ Grow)(proj1 M))eq_refl _ _ Clear)as Ev2.
assert(Ez:YF z ev)by(exact(eq_trans Ev2(eq_trans Ev1 Ev))).
exact(proj1(proj2(YbQ z final _(Var Local(strlit "nlen"))_(len+delta)%w(YdJ z _ ev 32 Ez)NE Put))).
Qed.
End Qbe4.
Module Qbe5.
Import Qab QjP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QaY QdL Qa1T.
Import backend_common.
Import Qoa QuY.
Local Opaque Yi evaluate.
Import Qaj Qao QaeN.
Local Opaque YT6.
Import Qa53 Qfo QCI QaM.
Import Qcx Qbo QJ ProtectedGlobal Qa6.
Import Qbe3 QLT Qws QiH QdF QCl Qa5.
Definition Yr3(p:prog 64):=match p with|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "extend_memory") |_=>false end.
Definition YgdI:=[strlit "x";strlit "out_start";strlit "out_size"].
Definition YgdJ op:=Y44(after_access(Yh(Yax op))).
Definition YgdK op:=match prefix_target Yr3 YgdI(YgdJ op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Lemma YgdL op:op=244 \/op=250 ->prefix_target Yr3 YgdI(YgdJ op)=Some(Seq(discard "extend_memory"[Y4t])(YgdK op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem YgdM {F} op(s t:state 64 F)rv fee delta: (op=244 \/op=250) ->code s=Yi ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YgdJ op,s)=(Some(panSem.Return rv),t) ->exists caller en closed next last result,reached(YgdJ op)s(Seq(discard "extend_memory"[Y4t])(YgdK op))caller/\ YCe YgdI s caller/\reached(YgdJ op)s Ydc en/\ Ya en(strlit "expand_by")delta/\evaluate(Ydc,en)=(Some(panSem.Return result),closed) /\ reached(YgdJ op)s(YgdK op)next/\Yx next=Yx closed/\ locals next=locals caller/\ evaluate(YgdK op,next)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\(exists finish,evaluate(before_mark Yr3(YgdJ op),s)=(None,finish) /\Yx finish=Yx en).
Proof.
intros Op C Qu Run.
destruct(Yhd _ _ _ _(YgdL op Op)_ _ _ _ _(reached_root _ s)Run)as(caller&endc&Path&At&Slots&Site).
destruct(Ykr _ _ _ _ _ Path _ _ Site)as(z&Z&Exit);rewrite Run in Z;injection Z as<-.
destruct(YfM _ _ _ _ _ Path)as(finish&Prefix&Data).
destruct(Yrk _ _ _ _ _ _ Site)as(vs&p&ls&rt&result&closed&Args&Look&Body&Rest).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[Y4t]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[Y4t]=Some vs)in Args;unfold Y4t,YdFt in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Cc:code caller=Yi)by(now rewrite(YlT _ _ _ _ At)).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|exists finish;split;[exact Prefix|exact Data]]]]]].
Qed.
End Qbe5.
Module Qbe6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbYZ QFa Qbbs QKN QN5 QbYY QyV QZ QT QdZ Qaa Qao Qb9 Qbo QbE Qfs QVd QDc Qbn QsY QQ Qjy Qac Q3F Qaq QJ QbD QN Qak Qar QS9 QkX Qbe5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Theorem YgdN(e y:state 64 F)f0 r mark: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (mark=sender_site \/mark=Yr3) -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb5(Yh f0))e Inv site f args) ->Inv e ->evaluate(before_mark mark(before_mark Yb5(Yh f0)),e)=(r,y) ->YaZ r ->Inv y.
Proof.
intros Kind M Cut Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgXt o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgRt extra Yni r _ _ M _ _).
- destruct Kind as[->| ->];destruct Cut as[->| ->];vm_compute;reflexivity.
- intros f B;unfold YgRt in B;apply andb_true_iff in B as[B Ne].
unfold YFk,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros q f args Name Call x0 p0 ls0 rt0 rr last R0.
destruct(YgX mark _ _ _ _ _ _ _ _(reached_root _ e)R0 Call)as(site&Full&Here).
assert(W:YcR(before_mark Yb5(Yh f0))e Inv site f args).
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
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHG(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yl;apply Keep;intros j J Eq.
pose proof(YgXr ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;congruence.
Qed.
End Prefix.
End Qbe6.
Module Qbe7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnC Qbc QgS Q73 QCi QNq QN5 QbYY Q1V QBj QZ QT QqB QdZ Qcl Qaa Qao QaI Qb9 Qbo QaG QbE Qfs Qbn QsY Qqh QAe QQ Qjy QfP Qff Qac Qbe5 Qaq QJ QbD Qaj Qbu QlW Qly QN QHJ Qak Qar Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition YgdO p:=before_mark Yr3(Ydw p).
Definition YgdP:=List.map strlit["warm_address";"calculate_delegation_cost";"ext_code_of"].
Definition YgdQ f:=YIQ f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked") ||YdB YgdP f.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Lemma YgdR(x z:state 64 F)dst val r:Ywn[72;184]dst val=true ->YF x ev ->evaluate(panLang.Store dst val,x)=(r,z) ->YaZ r ->Yl z ev 32=Yl x ev 32.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
unfold Yl;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\Yl x ev 32=Yl o ev 32).
Lemma YgdS(e y:state 64 F)code r(extra:mlstring->bool):Yjp Yni(effect_function(fun f=>YgdQ f||extra f)5)code=true ->mapped e -> (forall site f args,(YdB YgdP f=true \/extra f=true) ->YN site f args ->YcR code e Inv site f args) ->Inv e ->evaluate(code,e)=(r,y) ->YaZ r ->Inv y.
Proof.
intros Check M Writers Ie Run Flow.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlS x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXk o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YpI;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact W. }
refine(YBB _ e Inv T0 _(Yp0 _ _ Inv T0(fun f=>YgdQ f||extra f)_ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:(f=strlit "stack_pop" \/f=strlit "charge_gas") ->Yl z ev 32=Yl o ev 32).
{ intros[->| ->];rewrite<-W.
- pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r0 Mx Fr Ev Body Fl 32(or_intror(or_introl eq_refl))).
- exact(YHH x z(strlit "charge_gas")args p ls rt ev r0 ltac:(vm_compute;reflexivity)Mx Ev Enter Body 32(or_intror(or_introl eq_refl))). }
apply orb_true_iff in B as[B|Ex].
2:{ exact(Writers site f args(or_intror Ex)Here x p ls rt r0 z At Full Enter Body Fl). }
unfold YgdQ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;tauto].
*exact(YgQm o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;tauto].
*exact(YgQm o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ rewrite<-W;unfold Yl.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMB o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At(Ix&W0)Body Fl;destruct q;try discriminate Sp.
split.
2:{ rewrite<-W0.
exact(YgdR x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(YfxF x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Lemma length_step(e y:state 64 F)f0 r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,YdB YgdP f=true ->YN site f args ->YcR(YgdO(Yh f0))e Inv site f args) ->Inv e ->evaluate(YgdO(Yh f0),e)=(r,y) ->YaZ r ->Inv y.
Proof.
intros Kind M Writers.
refine(YgdS e y _ r(fun _=>false)_ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros site f args[W|E];[exact(Writers site f args W)|discriminate].
Qed.
End Prefix.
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
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QdF Qa2S QZ QT QU QfD Qam QaG Qsy Qet QhR Qwv Qax QvJ Qvp Qaj QN Qa1 Qa53 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem YgdT {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YaTF tail,s)=(Some(panSem.Return rv),t) ->fee<>YjW/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Budget Q Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Add&Tail&End).
cbn[extra.OPT_MMAP eval YJc]in Args;rewrite Q in Args.
destruct(FLOOKUP(locals s)(strlit "access_cost"))as[[[a]| |]|]in Args;destruct(FLOOKUP(locals s)(strlit "transfer_cost"))as[[[b]| |]|]in Args;try discriminate Args.
change(Some[ValWord(a+(b+n2w 0))%w;ValWord fee]=Some vs)in Args.
set(access:=(a+(b+n2w 0))%w)in*;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(YaL1 entry mid access v eq_refl Add)as(need& -> &_).
pose proof(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Tail)as(args&sub&lx&rt&ret&paid&Arg&Lookup&Pay&Rest).
cbn[YJc extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as<-.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,YaTE in Lookup;injection Lookup as<- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(YaeD _ _ _ Pay)as(e&before&Active&Read&Old).
assert(Eu:YF pay ev)by(unfold YF;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YF in Eu;rewrite Eu in Active;injection Active as<-.
unfold Yl in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as<-.
destruct(YX2 pay paid ev gas need ret Eu eq_refl Read Pay)as(after&Cell&Debit).
assert(NZ:ValWord need<>ValWord YjW)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(Y8w entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum&Eq&Total);injection Eq as<-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|lia].
Qed.
Definition YgdU:=If(Cmp Equal(YJc "vz") (panLang.Const(n2w 0))) (Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip.
Definition Y2e(cc:bool)tail:=Dec(strlit "access_cost")One(panLang.Const(n2w 100)) (Seq Yaof(if cc then DecCall(strlit "vz")One(strlit "u256_is_zero") [YJc "value"] (YaTG tail)else YaTG tail)).
Lemma YgdV {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YaTG tail,s)=(Some(panSem.Return rv),t) ->fee<>YjW/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in*.
destruct(YdA _ _ _ _ _(QhR.YOe(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)YgdU eq_refl)Run)as(after&Step&Next).
assert(Data:=@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)YgdU eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yl after ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ymy(strlit "x")YgdU eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
exact(YgdT after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
Lemma YgdW {F} cc(s t:state 64 F)ev gas fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Y2e cc tail,s)=(Some(panSem.Return rv),t) ->fee<>YjW/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
destruct(YdA _ _ _ _ _(QhR.YOe(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yaof eq_refl)Run)as(after&Step&Next).
assert(Data:=@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yaof eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yl after ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ymy(strlit "x")Yaof eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
destruct cc.
- destruct(Ybc _ _ _ _ _ _ _ _ Next)as(vs&pc&ls&sh&v&mid&fin&Args&L&Body&Tail&End).
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Ca,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl st mid _ Ca Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
refine(YgdV u fin ev gas fee delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Body)Ca)_ _ Small _ Tail).
+unfold YF;rewrite(f_equal snd D:globals u=globals after);exact Ea.
+unfold Yl;rewrite(f_equal fst D:memory u=memory after);exact Ga.
+unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Xa.
- exact(YgdV after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
End Qbe8.
Module Qbe9.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbH Qav QN QT QWD Qbp.
Import words.
Import Qbe5 Qbo Qcx QbS4 Qb9 QY Qa5 Qfo Qly Qaj.
Local Opaque evaluate Yi guestAst.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_sequence_spine b|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f&&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfB _ _ _ _ C Edge)as Cu;cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
Open Scope N_scope.
Import ListNotations.
Definition expansion_bad:=Eval vm_compute in grow_bad Yr3[]20.
Definition YgdX f:=negb(YdB expansion_bad f).
Example expansion_closed:forallb(YaF Yr3 YgdX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_path_checked op:(op=244 \/op=250) ->checked_sequence_spine Yr3 YgdX(Yh(Yax op))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Fixpoint expansion_first(p:prog 64):bool:=if YgC p then false else if Yr3 p then true else match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_first b|_=>false end.
Lemma YgdY p:expansion_first p=true ->before_mark Yr3(Ydw p)=before_mark Yr3 p.
Proof.
unfold Ydw.
induction p;cbn[expansion_first before_mark YgC Yr3];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark Yr3];try(intro H;now rewrite IHp2).
destruct(bool_decide _);[reflexivity|intro H;now rewrite IHp2].
- destruct(bool_decide _);[discriminate|cbn[before_mark Yr3];intro H;now rewrite IHp].
Qed.
Lemma YgdZ {F} op(h site:state 64 F)q: (op=244 \/op=250) ->code h=Yi ->reached(Yh(Yax op))h q site ->Yr3 q=true ->exists z,evaluate(before_mark Yr3(Ydw(Yh(Yax op))),h)=(None,z) /\ Yx z=Yx site.
Proof.
intros Op C R Mark.
pose proof(sequence_spine_path _ _ expansion_closed _(expansion_path_checked op Op)h site q C R Mark)as Path.
rewrite YgdY;[exact(YfM _ _ _ _ _ Path)|destruct Op as[->| ->];reflexivity].
Qed.
Lemma Ygda {F} op(h site paid finish en:state 64 F)q: (op=244 \/op=250) ->code h=Yi ->reached(Yh(Yax op))h(YgdJ op)paid ->reached(YgdJ op)paid q site ->Yr3 q=true ->evaluate(before_mark Yr3(YgdJ op),paid)=(None,finish) ->Yx finish=Yx en ->exists z,evaluate(before_mark Yr3(Ydw(Yh(Yax op))),h)=(None,z) /\ Yx z=Yx en.
Proof.
intros Op C R At Mark Run Data.
assert(Check:checked_sequence_spine Yr3 YgdX(YgdJ op)=true)by(destruct Op as[->| ->];reflexivity).
pose proof(sequence_spine_path _ _ expansion_closed _ Check paid site q(eq_trans(YlT _ _ _ _ R)C)At Mark)as Path.
destruct(YfM _ _ _ _ _ Path)as(z&Body&Eq).
rewrite Run in Body;injection Body as<-.
destruct(YgdZ op h site q Op C(reached_trans _ _ _ _ _ _ R At)Mark)as(t&E&D).
exists t;exact(conj E(eq_trans D(eq_trans(eq_sym Eq)Data))).
Qed.
End Qbe9.
Module QbeA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qbe8 Qbe9 Qcx QdF QjP QCl QT QU QiH Qbo Qfo Qws QaY QaM Qbe5 QaeN QJ Qab Qaj Qa5 QN Qa53.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YT6.
Definition Ygdb op:=Y2e(op=?242) (after_access(Yh(Yax op))).
Definition Y7e op:=match prefix_target Yr3 YgdI(Ygdb op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Lemma Ygdc op:op=241 \/op=242 ->prefix_target Yr3 YgdI(Ygdb op)=Some(Seq(discard "extend_memory"[Y4t])(Y7e op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem Ygdd {F} op(s t:state 64 F)rv fee delta: (op=241 \/op=242) ->code s=Yi ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Ygdb op,s)=(Some(panSem.Return rv),t) ->exists caller en closed next last result,reached(Ygdb op)s(Seq(discard "extend_memory"[Y4t])(Y7e op))caller/\ YCe YgdI s caller/\reached(Ygdb op)s Ydc en/\ Ya en(strlit "expand_by")delta/\evaluate(Ydc,en)=(Some(panSem.Return result),closed) /\ reached(Ygdb op)s(Y7e op)next/\Yx next=Yx closed/\ locals next=locals caller/\ evaluate(Y7e op,next)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\Yx caller=Yx en.
Proof.
intros Op C Qu Run.
destruct(Yhd _ _ _ _(Ygdc op Op)_ _ _ _ _(reached_root _ s)Run)as(caller&endc&Path&At&Slots&Site).
destruct(Ykr _ _ _ _ _ Path _ _ Site)as(z&Z&Exit);rewrite Run in Z;injection Z as<-.
destruct(Yrk _ _ _ _ _ _ Site)as(vs&p&ls&rt&result&closed&Args&Look&Body&Rest).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[Y4t]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[Y4t]=Some vs)in Args;unfold Y4t,YdFt in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Cc:code caller=Yi)by(now rewrite(YlT _ _ _ _ At)).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|reflexivity]]]]].
Qed.
Lemma Ygde {F} op(h site:state 64 F)q: (op=241 \/op=242) ->code h=Yi ->reached(Yh(Yax op))h q site ->Yr3 q=true ->exists z,evaluate(before_mark Yr3(Yh(Yax op)),h)=(None,z) /\ Yx z=Yx site.
Proof.
intros Op C R Mark.
assert(Check:checked_sequence_spine Yr3 YgdX(Yh(Yax op))=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
exact(YfM _ _ _ _ _(sequence_spine_path _ _ expansion_closed _ Check h site q C R Mark)).
Qed.
End QbeA.
Module QbeB.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbc QuQ Qbe7 QKN QbeA Qcx Q4l QyV QZ QT Qao Qam Qbo QaG Qfo QaM Qaq QJ Qa5 QY QN.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import ListNotations.
Fixpoint Ygdf(p:prog 64):bool:=negb(Yb5 p) && (sender_site p||match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>Ygdf q|_=>false end).
Lemma Ygdg {F} target(x:state 64 F)p h:caller_path sender_site target x p h ->Ygdf p=true ->caller_path sender_site(before_mark Yb5 target)x(before_mark Yb5 p)h.
Proof.
intros Path;induction Path.
- intro;destruct target;try discriminate H;apply at_mark;exact H.
- cbn[Ygdf];intro A;eapply after_dec;[reflexivity|exact H0|exact H1|apply IHPath;exact A].
- cbn[Ygdf];rewrite H;intro A;apply andb_true_iff in A as[B A];apply negb_true_iff in B.
cbn[before_mark];rewrite B;eapply after_seq;[reflexivity|exact H0|apply IHPath;exact A].
- cbn[Ygdf];rewrite H;intro A;eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|apply IHPath;exact A].
Qed.
Definition sender_binding op:=match Y7e op with|Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Definition sender_args op:=match sender_binding op with|DecCall _ _ _ args _=>args|_=>[]end.
Definition sender_body op:=match sender_binding op with|DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ygdh:=panLang.Store(YfH(strlit "ev")72)(panLang.Const(n2w 0)).
Lemma Ygdi op:(op=241 \/op=242) ->Y7e op=Dec(strlit "reservoir")One(Ybb(strlit "ev")72) (Seq Ygdh(sender_binding op)) /\ sender_binding op=DecCall(strlit "sender")One(strlit "get_account")(sender_args op)(sender_body op) /\ arithmetic_read_only(arithmetic_reader 12)(before_mark Yb5(sender_body op))=true/\ checked_binding_spine sender_site YgRr(Yh(Yax op))=true/\ Ygdf(Yh(Yax op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Lemma Ygdj {F} target(u x:state 64 F)args q:caller_path Yb5 target u(DecCall(strlit "sender")One(strlit "get_account")args q)x ->exists b ls rt v z,QJ.entry_call x(strlit "get_account")args b ls rt/\ evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\ caller_path Yb5 target u q(set_var(strlit "sender")v(set_locals(locals x)z)).
Proof. intros P;inversion P;subst;[discriminate|do 5 eexists;split;[eassumption|split;eassumption]]. Qed.
Lemma Ygdk {F} target(u next:state 64 F)q ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev ->YF next ev ->caller_path Yb5 target u(Dec(strlit "reservoir")One(Ybb(strlit "ev")72)(Seq Ygdh q))next ->exists x,reached(Dec(strlit "reservoir")One(Ybb(strlit "ev")72)(Seq Ygdh q))next q x/\ caller_path Yb5 target u q x/\Yl x ev 32=Yl next ev 32.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(Ygdh,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];exact(YgdR ev rec Fr Gap st last(YfH(strlit "ev")72) (panLang.Const(n2w 0))None eq_refl Ev E Logic.I)end.
Qed.
Definition Ygdl {F} op(h:state 64 F)ev:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeI op)h ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Yl z ev 32=Yl x ev 32.
Lemma Ygdm {F} op(h next u:state 64 F)ev(rec:word 64)target: (op=241 \/op=242) ->code h=Yi ->YH ev ->w2n rec+104<=w2n ev ->Ygdl op h ev ->reached(Yh(Yax op))h(Y7e op)next ->YF next ev ->caller_path Yb5 target u(Y7e op)next ->Yl u ev 32=Yl next ev 32.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(Ygdi op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(Ygdk _ _ _ _ _ _ Fr Gap Ev Path)as(x&Site&Tail&Len).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(Ygdg _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(Ygdj _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run)as Same.
destruct(YfM _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlT _ _ _ _ At)C)).
pose proof(YdD _(Yb3 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
rewrite<-Len,<-Same;unfold Yl;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QbeB.
Module QbeC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbo QyV Qbe5.
Open Scope N_scope.
Fixpoint expansion_before_funds(p:prog 64):bool:=if Yb5 p then false else if Yr3 p then true else match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_before_funds b|_=>false end.
Lemma Ygdn p:expansion_before_funds p=true ->before_mark Yr3(before_mark Yb5 p)=before_mark Yr3 p.
Proof.
induction p;cbn[expansion_before_funds before_mark Yb5 Yr3];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark Yr3];try(intro H;now rewrite IHp2).
all:repeat match goal with|- context[if ?b then _ else _] =>destruct b;cbn[before_mark Yr3];try discriminate end;first[reflexivity|intro H;now rewrite IHp2].
- intro H;now rewrite IHp.
Qed.
End QbeC.
Module QbeD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnC Q73 QCi QbYZ QNq QFa Qbbs QN5 QbYY QyV QZ QT QdZ Qao Qb9 Qbo QbE Qfs QVd Qbn Qqh QAe QQ Qac Q3F Qaq QJ QbD Qaj QN Qak Qar Qbe7 QS9 QkX Qa6 Qbe5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\Yl x ev 32=Yl o ev 32).
Lemma Ygdo(e y:state 64 F)f0 r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (forall site f args,(YdB YgdP f=true \/f=strlit "is_account_alive") ->YN site f args ->YcR(before_mark Yb5(Yh f0))e Inv site f args) ->Inv e ->evaluate(before_mark Yr3(before_mark Yb5(Yh f0)),e)=(r,y) ->YaZ r ->Inv y.
Proof.
intros Kind M Writers.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlS x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXk o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YpI;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact W. }
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")||bool_decide(f=strlit "u256_is_zero")).
refine(YgdS o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ r extra _ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros q f args Name Call x p ls rt r0 z At Full En Body Flow.
destruct(YgX Yr3 _ _ _ _ _ _ _ _(reached_root _ e)At Call)as(site&R&Here).
destruct Name as[Wr|Ext].
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z R Full En Body Flow).
+unfold extra in Ext;rewrite !orb_true_iff in Ext;destruct Ext as[[A|C]|Z].
*apply bool_decide_spec in A;exact(Writers site f args(or_intror A)Here x p ls rt r0 z R Full En Body Flow).
*apply bool_decide_spec in C;subst f;destruct Full as(Ix&W);split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z R Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHG(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
rewrite<-W;unfold Yl;apply Keep;intros j J Eq.
apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
*apply bool_decide_spec in Z;subst f.
exact(reader_invocation _ e Inv(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)T0 M site args Here x p ls rt r0 z R Full En Body Flow).
Qed.
End Prefix.
End QbeD.
Module QbeE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QuQ Qbbr Qbd2 QbWk Q7I QbcB QS9 QbdB QPb QYM Qbd3 QXm QFa QVX QI2 QbYd QbYe QSu QN5 QDp Qas QyV QZ QT QkX Q0w QDd QbW Qan Qao Qb9 Qbo QaG Qfo QbE Qah QaE Qbn Qqh QdH Qml QQ Qa9 QfP Qac Qai Qaq QJ Qab Qaj QY QN QG QCI Qak QbS4 Qar Qa6 Qbe6 QbeB QKN Qkp Qcx Qbj QbD Qjy QbeC QaU Qaa Qbe7 QbeD Qbe5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygdp input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YgRv s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->Yzo s ev msg bs ->(Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec) /\Ygdl op h ev/\ (forall z,evaluate(before_mark Yr3(Yh f0),h)=(None,z) ->YF z ev/\Yl z ev 32=Yl h ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygaw s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>Ygax input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap)as Lookup.
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(YgaT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->forall x p ls rt v z,reached(before_mark Yb5(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yah v ->Live ev rec a z/\record_words x z rec/\(f<>strlit "extend_memory" ->Yl z ev 32=Yl x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
enough(Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32)as(J0&J1&J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ym0 in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb5(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\Yl z' ev 32=Yl y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGc bs tx(set_locals ls'(dec_clock y)))as Key.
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
+assert(Key:YGu(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRh op h x site args Op Mh Visit Here _).
destruct(wmark(Yhu op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y82 x ev ls Fr(proj2(proj2 I0))).
exact(YgRg op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6N s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgRd x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|exact(conj(YTp x z ev rec(proj1(proj2 Wa))Gap High)(High _ High32))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb5(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y4q en z val(fun y=>Live ev rec a y/\record_words x y rec/\Yl y ev 32=Yl x ev 32)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Len);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split;[intros i I|];unfold Yl;rewrite(f_equal fst E:memory y=memory u);[exact(Ru i I)|exact Len].
*intros u y Fresh(Lu&Ru&Len);split.
-- exact(YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
split;[|exact(eq_trans(Hi _ High32)Len)];exact(Yrd x u y rec Ru(YTp u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp). }
assert(Writers:forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb5(Yh f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz&W&_).
exact(conj Lz(Yrd s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split.
- exact(YgXu s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h pre f0 r Kind Mh Writers InitH Run Flow).
- split.
2:{ intros z Exec.
assert(Cut:before_mark Yr3(before_mark Yb5(Yh f0))=before_mark Yr3(Yh f0))by(apply Ygdn;destruct Kind as[->| ->];vm_compute;reflexivity).
rewrite<-Cut in Exec.
assert(Init32:Yl h ev 32=Yl s ev 32)by(unfold Yl;now rewrite(f_equal memory H:memory h=memory s)).
rewrite Init32.
unshelve epose proof(Ygdo s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h z f0 None Kind Mh _(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz&Len).
- intros site f args Name Here x p ls rt v y At(I0&Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\ (YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ym0 in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|]; (split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne&Ng&F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v y At I0 Enter Body Good)as(Ly&_&L).
exact(conj Ly(eq_trans(L Ne)Lx)).
- exact(conj(proj1(proj1(proj1(proj2(proj1(proj1 Iz))))))Len). }
intros site x args p ls rt val z Path Mark Here Enter Body.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfM _ _ _ _ _ Path)as(y&Exec&Eq).
destruct(YgdN s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h y f0 None sender_site Kind Mh(or_introl eq_refl)Writers InitH Exec Logic.I)as(Iy&_).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YI _ _ _ _ Exec Mh)))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy)as Ix.
exact(proj2(proj2(Accounts Cls Cell site _ args x p ls rt val z(or_introl eq_refl)Here At Ix Enter Body(fun _=>Mark)))).
Qed.
End Loss.
End QbeE.
Module QbeF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU QZO QEZ QFE QDc QaB QeL QJ Qab Qaj QN QnA Q3q QrP Qft Qq6 Qbdj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ygdq {F} root(start s t:state 64 F)key name tail a b c d:code s=Yi ->reached root start(DecCall key One(strlit "sat_word")[Var Local name]tail)s ->FLOOKUP(locals s)name=Some(Yjv a b c d) ->evaluate(DecCall key One(strlit "sat_word")[Var Local name]tail,s)=(None,t) ->exists en last,reached root start tail en/\Yx en=Yx s/\ code en=Yi/\evaluate(tail,en)=(None,last) /\ t=YcU s last key/\locals en=locals s|+ (key,ValWord(Yhy a b c d)).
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
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yht)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of H8 with evaluate(_,?st)=_=>pose proof(YdHT st u a b c d _ eq_refl H8)as Result;pose proof(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_sat_word)ltac:(vm_compute;reflexivity)st u _ C H8)as Data end.
refine(conj Data(conj(eq_trans(evaluate_code_invariant _ _ _ _ H8)C)(conj Rq(conj eq_refl _)))).
cbn[set_var set_locals locals];now rewrite Result.
Qed.
Lemma Ygdr {F} pay(s:state 64 F)vs pc ls rt off size: (pay=cc_pay \/pay=YvP) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->extra.OPT_MMAP(eval s)(call_args(dc_q(dc_q(dc_q(dc_q pay)))))=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(pc,(ls,rt)) ->pc=Yh guestFn_generic_call/\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YdE3;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YdE3;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdE2 in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
injection Look as<- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
Lemma Ygds {F} pay root(start u m:state 64 F)ev a b c d i j k l: (pay=cc_pay \/pay=YvP) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->FLOOKUP(locals u)(strlit "out_start")=Some(Yjv a b c d) ->FLOOKUP(locals u)(strlit "out_size")=Some(Yjv i j k l) -> (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n(theWord(Yl u ev 32))) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFD u en/\YgcY en ev.
Proof.
intros Pay C R Run O Z Fits.
assert(Sh:Yfyb pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yfya _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yfya _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
assert(S3:dc_q(dc_q pay)=DecCall(strlit "os")One(strlit "sat_word")[Var Local(strlit "out_start")](dc_q(dc_q(dc_q pay))))by(destruct Pay as[->| ->];reflexivity).
assert(S4:dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")One(strlit "sat_word")[Var Local(strlit "out_size")](dc_q(dc_q(dc_q(dc_q pay)))))by(destruct Pay as[->| ->];reflexivity).
rewrite S3 in R2,Run2.
destruct(Ygdq _ _ _ _ _ _ _ a b c d C2 R2 ltac:(rewrite Slots2,Slots1 by discriminate;exact O)Run2)as(e3&l3&R3&M3&C3&Run3& -> &L3).
rewrite S4 in R3,Run3.
destruct(Ygdq _ _ _ _ _ _ _ i j k l C3 R3 ltac:(rewrite L3,FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Z)Run3)as(e4&l4&R4&M4&C4&Run4& -> &L4).
rewrite E5 in R4,Run4.
destruct(Ydgz _ _ _ e4 l4 Run4)as(p&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&Args&Look&_);rewrite C4 in Look.
assert(Os:Ya e4(strlit "os")(Yhy a b c d))by(unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;reflexivity).
assert(Oz:Ya e4(strlit "osz")(Yhy i j k l))by(unfold Ya;rewrite L4,FLOOKUP_UPDATE;reflexivity).
destruct(Ygdr pay e4 vs p ls rt _ _ Pay Os Oz Args Look)as(-> &Off&Size).
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YVv \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(YfyY _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite L4,L3,!FLOOKUP_UPDATE in LocalTo;rewrite Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yl;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Mm. }
eexists _,_;refine(conj Off(conj Size _)).
rewrite M3,M2,M1 in M4.
change(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n(theWord(Yl e4 ev 32))).
unfold Yl;rewrite(f_equal fst M4:memory e4=memory u);exact Fits.
}
rewrite !YfXb by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
Definition Ygdt {F}(u:state 64 F)ev:Prop:=exists a b c d i j k l,FLOOKUP(locals u)(strlit "out_start")=Some(Yjv a b c d) /\ FLOOKUP(locals u)(strlit "out_size")=Some(Yjv i j k l) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n(theWord(Yl u ev 32))).
  Lemma Ygdu {F} pay root(start u m:state 64 F)ev: (pay=cc_pay \/pay=YvP) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFD u en/\ (Ygdt u ev ->YgcY en ev).
Proof.
intros Pay C R Run;destruct(classic(Ygdt u ev))as[(a&b&c&d&i&j&k&l&O&Z&Fits)|Bad].
- destruct(Ygds pay root start u m ev a b c d i j k l Pay C R Run O Z Fits)as(en&flag&mid&A&B&G&D&E&H&Fout).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun _=>Fout))))))).
- destruct(Yfyc pay root start u m Pay C R Run)as(en&flag&mid&A&B&G&D&E&H).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun X=>False_rect _(Bad X)))))))).
Qed.
End QbeF.
Module QbeG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qbe8 Qq6 QZ QT Qak1 Qac3 Qao QaG Qh0 Qbdx QaM QQ QaMh Qft Qax Qbe1 QaeO QaeN Qae8 QJ Qab Qaj QrP QN QeA.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YT6.
Definition Ygdv cc key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2") [Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")] (DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](Y2e cc tail)).
Theorem Ygdw {F} cc(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Ygdv cc key tail,s)=(Some(panSem.Return rv),t) ->exists a b c d i j k l fee delta(u last:state 64 F),FLOOKUP(locals s)(strlit "out_start")=Some(Yjv a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(Yjv i j k l) /\ reached(Ygdv cc key tail)s(Y2e cc tail)u/\ FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y2e cc tail,u)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCe[strlit "out_start";strlit "out_size"]s u/\ Yx u=Yx s/\ w2n fee<=w2n gas/\w2n delta<274877906944/\ (QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Ygdv cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yht);(strlit "n1",Yht);(strlit "s2",Yht);(strlit "n2",Yht)],(Y94,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFP v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFP v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdFo entry z value C Body)as(f&delta& -> &Limit).
pose proof(YddE entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd6o st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yl u ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(YgdW cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YCe[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(YgdB entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(Ygd5 entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End QbeG.
Module QbeH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qbe8 QbeG Qa2S Qq6 QZ QT Qao QaG Qfo QhR QaM QQ Qjy Qax QkN Qac QaeO QaeN QJ Qab Qaj Qa5 QY QrP QN QLT Qbe3 Qa1 Qa53 QiF QCI QeA QaA.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YT6.
Definition Ygdx:=match Ypv 241 with|Dec _ _ _(DecCall _ _ _ _(Seq guard _))=>guard|_=>panLang.Skip end.
Definition Ygdy:=match Ypv 242 with|Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition paid_quote op:=Ygdv(op=?242) (Yhu op) (after_access(Yh(Yax op))).
Definition Ygdz op:=if(op=?242)then Dec(strlit "to")One Ygdy(paid_quote op)else DecCall(strlit "vz")One(strlit "u256_is_zero")[YJc "value"] (Seq Ygdx(paid_quote op)).
Example paid_quote_scan op:op=241 \/op=242 ->scan_message_operands 8(Yh(Yax op))= (Dec(strlit "msg")One(YgZ 112)(Ygdz op),7).
Proof. intros[->| ->];reflexivity. Qed.
Lemma Yge0 {F} op root(start s t:state 64 F)rv:code s=Yi ->reached root start(Ygdz op)s ->evaluate(Ygdz op,s)=(Some(panSem.Return rv),t) ->exists u last,reached root start(paid_quote op)u/\ evaluate(paid_quote op,u)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\Yx u=Yx s.
Proof.
intros C At Run;unfold Ygdz in At,Run;destruct(op=?242).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&Body& ->).
destruct(QkN.YTn _ _ _ Read)as([w] & ->).
exists(set_var(strlit "to")(ValWord w)s),z.
exact(conj(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Read eq_refl))(conj Body(conj eq_refl eq_refl))).
- destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Body&Tail&End).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mid At Run Args L Body)as Guard.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl st mid _ C Body)as D end.
destruct(YdA _ _ _ _ _(QhR.YOe(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Ygdx eq_refl)Tail)as(u&Step&Next).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ Guard(seq_right_run _ _ _ _ Step))(conj Next(conj _ _))).
+rewrite End;reflexivity.
+exact(eq_trans(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Ygdx eq_refl(set_var(strlit "vz")v(set_locals(locals s)mid))u _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Step)D).
Qed.
Theorem Yge1 {F} op(s t:state 64 F)ev gas cur rv: (op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let prog:=Yh(Yax op)in let tail:=after_access prog in exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,reached prog s(paid_quote op)at_quote/\ FLOOKUP(locals at_quote)(strlit "out_start")=Some(Yjv a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(Yjv i j k l) /\ reached prog s(Y2e(op=?242)tail)at_payment/\ FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y2e(op=?242)tail,at_payment)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCe[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yl at_payment ev 32=panSem.Word cur/\ w2n fee<=w2n gas/\w2n delta<274877906944/\ (QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(YgdG 8 prog prog s s t ev rv _ 7(paid_quote_scan op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(QkN.YTn _ _ _ Read)as([w] & ->).
set(msgst:=set_var(strlit "msg")(ValWord w)v)in*.
assert(Entry:reached prog s(Ygdz op)msgst)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
destruct(Yge0 op prog s msgst z rv(eq_trans(YlT _ _ _ _ Entry)(proj1 M))Entry Exec)as(u&fin&At&QuoteRun&Close&U).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals v),Globals;exact Ev).
assert(Keep:forall i,List.In i[32;64] ->Yl u ev i=Yl s ev i).
{ intros i[<-|[<-|[]]];unfold Yl;rewrite(f_equal fst U:memory u=memory v);apply Cells;lia. }
destruct(Ygdw(op=?242)u fin ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al QuoteRun)as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yl paid ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yj t=Yj last)by(rewrite Eouter,DeclEnd;exact(eq_trans Close Equote)).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End QbeH.
Module QbeI.
Import Qab.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL Qa1 Qa1T.
Import backend_common.
Import Qoa QuY.
Local Opaque Yi evaluate.
Import QZ QaG Qao QiF QaeN QrP Qq6.
Local Opaque YT6.
Import Qa53 Qfo QCI QaM.
Import Qbe2 QJ ProtectedGlobal QY Qac Qa6.
Import Qbe3 QLT.
Definition Yge2 op:=Dec(strlit "msg")One(YgZ 112) (YgdC(Yhu op)(after_access(Yh(Yax op)))).
Example scanned_to_quote op:op=244 \/op=250 ->scan_message_operands 8(Yh(Yax op))=(Yge2 op,6).
Proof. intros[->| ->];reflexivity. Qed.
Theorem Yge3 {F} op(s t:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let prog:=Yh(Yax op)in let tail:=after_access prog in exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,reached prog s(YgdC(Yhu op)tail)at_quote/\ FLOOKUP(locals at_quote)(strlit "out_start")=Some(Yjv a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(Yjv i j k l) /\ reached prog s(Y44 tail)at_payment/\ FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y44 tail,at_payment)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCe[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yl at_payment ev 32=panSem.Word cur/\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(YgdG 8 prog prog s s t ev rv(Yge2 op)6(scanned_to_quote op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(QkN.YTn _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in*.
assert(At:reached prog s(YgdC(Yhu op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:YF u ev)by(unfold YF;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i[32;64] ->Yl u ev i=Yl s ev i)by(intros i[<-|[<-|[]]];apply Cells;lia).
destruct(YgdE u z ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al Exec)as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yl paid ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yj t=Yj last)by(rewrite Eouter,DeclEnd;exact Equote).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End QbeI.
Module QbeJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL Qa1T.
Import backend_common.
Import Qoa QuY.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qao QaeN.
Local Opaque YT6.
Import QCI QaM.
Import Qbo QJ Qb9 ProtectedGlobal Qa6.
Import Qbe3 QLT Qbe5 QIL Qbc.
Definition price_prefix op:=before_mark Yr3(YgdJ op).
Definition price_leaf(p:prog 64):=arithmetic_read_only(fun _=>false)p||match p with Store a e=>Ywn[184]a e|_=>false end.
Definition length_at {F}(s:state 64 F)ev cur:=YF s ev/\Yl s ev 32=panSem.Word cur.
Lemma Yge4 {F}(s t:state 64 F)ev cur:Yx t=Yx s ->length_at s ev cur ->length_at t ev cur.
Proof. unfold length_at,YF,Yl;intros E;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);auto. Qed.
End QbeJ.
Module QbeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy QbeH QbeA Qq6 QZ QT Qag QiH Qck Qao Qbo QaG Qfo QbE QQ Qac Qbe5 QbeJ QJ Qab Qbu Qbe4 Qa5 QY QrP QN Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Lemma Yge5 {F} op(s t:state 64 F)ev rv: (op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yae s ev ->YZ s ->Yer s ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) -> (forall z,evaluate(before_mark Yr3(Yh(Yax op)),s)=(None,z) ->YF z ev/\Yl z ev 32=Yl s ev 32) ->exists next last a b c d i j k l,reached(Yh(Yax op))s(Y7e op)next/\ evaluate(Y7e op,next)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YF next ev/\ FLOOKUP(locals next)(strlit "out_start")=Some(Yjv a b c d) /\ FLOOKUP(locals next)(strlit "out_size")=Some(Yjv i j k l) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n(theWord(Yl next ev 32))).
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch.
destruct(Yvx s ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
set(cur:=Y8(memory s)ev 32)in*.
set(gas:=Y8(memory s)ev 64)in*.
destruct(Yge1 op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(Ygdd op paid endc rv fee delta Op(eq_trans(YlT _ _ _ _ Pay)(proj1 M))X Body)as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&Snapshot).
pose proof(reached_trans _ _ _ _ _ _ Pay Visit)as Reach.
destruct(Ygde op s site _ Op(proj1 M) (reached_trans _ _ _ _ _ _ Pay Site)eq_refl)as(z&Cut&Before).
pose proof(eq_trans Before Snapshot)as View.
destruct(Watch z Cut)as(A&Cell).
destruct(Yge4 z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active&L).
assert(Length:Yl next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yl;rewrite(f_equal fst Data:memory next=memory closed).
exact(YgdH en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YF next ev).
{ unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yap _ _(proj1 active_writer_table)(Ydc,en) (eq_trans(YlT _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(Yjv a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(Yjv i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(reached_trans _ _ _ _ _ _ Pay After)as Later.
exists next,last,a,b,c,d,i,j,k,l.
refine(conj Later(conj Tail(conj(eq_trans OuterExit InnerExit)(conj Enext(conj O0(conj Z0 _)))))).
rewrite Length;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End QbeK.
Module QbeL.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qav QN QT QWD.
Import words.
Import Qbe5 Qbo QbS4 Qb9 Qfo.
Local Opaque evaluate Yi guestAst.
Import Qbe9 QbeA QbeF QyV QawU QaG Qab.
Import QbeK QQ Qao QbE Qar BBCopy QZ.
Open Scope N_scope.
Import ListNotations.
Definition Yge6:=Eval vm_compute in grow_bad Yb5[]20.
Definition Yge7 f:=negb(YdB Yge6 f).
Example funds_closed:forallb(YaF Yb5 Yge7)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yge8 {F} mark keys p target q(s u:state 64 F):caller_path mark q u p s ->prefix_target mark keys p=Some target ->q=target.
Proof.
intros Path;induction Path.
{ destruct q;cbn[prefix_target];rewrite H;congruence. }
all:cbn[prefix_target];rewrite H.
all:match goal with|-context[if ?c then _ else _]=>destruct c;try discriminate;auto end.
Qed.
Lemma Yge9 {F} op(h next last u:state 64 F)target rv: (op=241 \/op=242) ->code h=Yi ->reached(Yh(Yax op))h(Y7e op)next ->evaluate(Y7e op,next)=(Some(panSem.Return rv),last) ->caller_path Yb5 target u(Yh(Yax op))h ->YCe[strlit "out_start";strlit "out_size"]next u/\ caller_path Yb5 target u(Y7e op)next.
Proof.
intros Op C R Run Path.
set(keys:=[strlit "out_start";strlit "out_size"]).
assert(Check:checked_sequence_spine Yb5 Yge7(Yh(Yax op))=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Cut:exists q,prefix_target Yb5[] (Yh(Yax op))=Some q/\ prefix_target Yb5 keys(Y7e op)=Some q)by(destruct Op as[->| ->];eexists;split;reflexivity).
destruct Cut as(q&A&B).
pose proof(Yge8 _ _ _ _ _ _ _ Path A)as ->.
destruct(Yhd _ _ _ _ B _ _ _ _ _ R Run)as(x&z&P&At&Slots&E).
assert(Mark:Yb5 q=true)by(clear - P;induction P;auto).
pose proof(sequence_spine_path _ _ funds_closed _ Check h x q C At Mark)as P0.
rewrite(Y09 _ _ _ _ _ _ Path P0);auto.
Qed.
Lemma YgeA {F} op(s t u:state 64 F)ev rv target: (op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yae s ev ->YZ s ->Yer s ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) -> (forall z,evaluate(before_mark Yr3(Yh(Yax op)),s)=(None,z) ->YF z ev/\Yl z ev 32=Yl s ev 32) ->caller_path Yb5 target u(Yh(Yax op))s -> (forall next,reached(Yh(Yax op))s(Y7e op)next ->YF next ev ->caller_path Yb5 target u(Y7e op)next ->Yl u ev 32=Yl next ev 32) ->Ygdt u ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch Path After.
destruct(Yge5 op s t ev rv Op M Fr Ev Buf Arena Range Run Watch)as(next&last&a&b&c&d&i&j&k&l&Reach&Tail&Exit&Active&Off&Size&Fits).
destruct(Yge9 op s next last u target rv Op(proj1 M)Reach Tail Path)as(Slots&At).
exists a,b,c,d,i,j,k,l;rewrite(After next Reach Active At).
rewrite(Slots(strlit "out_start")ltac:(cbn;auto)),(Slots(strlit "out_size")ltac:(cbn;auto));auto.
Qed.
End QbeL.
Module QbeM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qbbr Qbd2 QbWk Q7I QbcB QS9 QbdB QPb Qbd3 QFa QVX QI2 QbYd QbYe QSu QN5 Qas QZ QT QkX QbW Qao Qb9 Qbo QbE QaE Qbn Qqh QdH Qml QQ Qac Qaq QJ Qab Qaj QN QG QCI Qar Qa6 QB4 Q49 Qbcq QsY Qjy QbF8 Qff QBj Qbc4 QaM Q4l Qcx Qbdo.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition early:=before_mark account_mark(creation_prefix false).
Definition YgeB f:=(YsJ f&&negb(YdB Yia f)) ||YfY5 f||bool_decide(f=strlit "extend_memory").
Lemma early_checked:Yjp Yni(effect_function YgeB 5)early=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgeC(start h pre:S)r ev rec:code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->mapped h ->Yj h=Yj s ->evaluate(early,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Init Seed.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YgXs s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h pre _ _(fun _=>false)_ r early_checked _ Mh _ _ InitH Run Flow).
- intros f B;unfold YgeB in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+left;apply andb_true_iff in Core;exact(proj1 Core).
+right;left;unfold YfY5 in Rd;rewrite !orb_true_iff in Rd.
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B[W|W]Here x p ls rt v z Visit(I0&Rx)Enter Body Good;[|discriminate W].
assert(Ex:f=strlit "extend_memory").
{ unfold YgeB in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R];[|now apply bool_decide_spec in R].
unfold YfY5 in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W. }
subst f.
destruct(YgX account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)h)Visit Here)as(local&Reach&Call).
{ destruct(YgX YjF _ _ _ _ _ _ _ _ Hit Reach Call)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(Yrd s x z rec Rx);exact(Y6w start x z site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
- intros q Sp Off;congruence.
Qed.
Lemma YgeD(start h x:S)ev rec site args:code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->mapped h ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->Yl x ev 112=Yl s ev 112.
Proof.
intros Cs R M E B A Buf Ga Fr Gap Stack Init Seed At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgXz YPk _(proj1 YgY0)h x site(proj1 M)At Site)as Path.
destruct(YfM _ _ _ _ _ Path)as(t&Run&Same).
pose proof(YgeC start h t None ev rec Cs R M E Run Logic.I B A Buf Ga Fr Gap Stack Init Seed)as((((_&_&_&Slot) &_) &_) &_).
unfold Yl;rewrite<-(f_equal fst Same:memory t=memory x);exact Slot.
Qed.
End Loss.
End QbeM.
Module QbeN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qbcw QFG QbWk Q7I QbcB QPb QFa Qbc3 QSu QDp Qas QT QU QkX Qan Qao Qah Qm2 QaE Qgo Qfs QQ Qa9 Qac Qai Qaq QJ Qab QY QN QG Qak QZ Qbdo QB4 Q49.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgeE input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->YkO bs pl rows n bo arr tx log buf msg fence first s ->Yzo s ev msg bs ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\YcG bs addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(Ygcr h x ev bs site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YgMC s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YjF _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:Yem en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgRy input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YgaM input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End QbeN.
Module QbeO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbbr Qbd2 QbWk Q7I QbcB QS9 QbdB QPb Qbd3 QFa QVX QI2 QbYd QSu QN5 QDp Qas QT QbW Qan Qao QbE Qah QaE Qbn Qml QQ Qa9 QfP Qac Qai QJ Qab QY QN QG QCI Qar Qa6 QB4 QbeM QbeN QbdC Qfs QdZ QCi.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgeF input ctxt s0 k sys lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yj h=Yj s ->evaluate(Qbcq.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YeR ev rec watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yzo s ev msg bs ->Ygay s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target Fresh.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
refine(Ygb0 s bs pl rows n bo arr tx log buf address msg fence first lo start h pre early second r ev rec watch(proj1 M0)Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Fresh _).
intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct Name as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YgeD s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgeE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb watch D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
exact(conj Lz W).
Qed.
End Loss.
End QbeO.
Module QbeP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdE QbdK QbdJ QbeO QB4 QbdD QbWk Q7I QPb QFa QbYd QSu QDp Qas QT Qag Qaw QbW Qan QaF Qao QbE Qah QaE QbEx Qcr Qbn Qml QQ Qa9 Qac Qai QJ Qab QY QlY QN QG Qar Qfs QdZ QCi.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgeG input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yj h=Yj s ->evaluate(Qbcq.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YeR ev rec watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yzo s ev msg bs ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(YgeF s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre early second r ev rec kb watch D Sys(reached_trans _ _ _ _ _ _ Dispatch Handler)U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target _).
refine(Ygb3 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh _).
refine(Ygb6 s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor YgbV YgbX).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yai _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yai _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb6;rewrite A,B;exact Scratch.
Qed.
End Loss.
End QbeP.
Module QbeQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qbbq Qb3 QJD Qbbi QbdT Qbdi Qb0 QZ QfC QbN QaP Qbz Qbu QAc.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section Push.
Context(bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition YgeH(x:S):Prop:=forall t child next,YaH t child next((ev,rec)::tail) ->YBT x t ev rec ->Ycb x t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl x msg i) ->holds(suspended_output ev next)(memory t) ->YpX bs tx msg fence first t.
Lemma YgeI(s x:S):YgeH s ->YBT s x ev rec ->Ycb s x bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl x msg i=Yl s msg i) ->YgeH x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct(YgcV s x t ev rec Up Up') (Yfc s x t _ _ _ _ _ Pres Pres') (fun i I=>eq_trans(Msg' i I)(Msg i I))Out).
Qed.
Lemma YgeJ s root stack:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyV s tail ->Ybh s ev msg ->YcF s ev rec ->Ykq s bs tx msg fence first ev ->YDv bs tx msg fence first s ->YgeH s.
Proof.
intros C N Full Links Packet Log(Loc&_&Saved&_)t child next Ct Up Pres Msg Out.
pose proof Up as(Hi&Keep&_&Slots).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(Ygbt s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(Ygbs s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybh,Y8 in Links|- *;unfold Yl in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yl;rewrite Hi by lia;exact Field.
Qed.
End Push.
End QbeQ.
Module QbeR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlz Qbdl QbWi Qbbq Qqq Qpp Q19 Qbdv QmI QbeE Qbdt QbWk Q7I QbcB Qbdu QPb Qbds QbYl Q8s QDp QbWT Qbdi Qro QcI Qas QZ QT QbW Qan QaF FrameIterationWork Qao QbN QaG Qah Qzy QaE Qos Qbn Qml QQ Qbz Qac Qai QJ Qab QY QN QG Qay Qae QdJ Qar.
Import Qdf BBCopy QaM.
Import QFa QbeP QB4 Qbbr QCi Qfs QdZ Qa6 Qaa QCT Qb3 QbeQ QbdT.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgeK(s h pre:S)second:Prop:=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaC s ev rec/\YaC pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfm s pre bs tx msg fence first/\ YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ YDv bs tx msg fence first pre/\ (QbWi.current_key h pre ev bs/\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\YpD pre ev rec/\ (exists tail root stack,YaH pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YkO bs pl rows n bo arr tx log buf msg fence first pre/\ YBT s pre ev rec/\ (forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i) /\ YgeH bs tx msg fence first ev rec tail s)) /\ Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre/\ (forall prior,evaluate(Qbcq.creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) /\ (forall post,Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->record_words pre post rec -> (forall i,i=168 \/i=176 ->Yl post ev i=Yl pre ev i) ->YDv bs tx msg fence first post) /\ (forall post z,Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->record_words pre post rec -> (forall i,i=168 \/i=176 ->Yl post ev i=Yl pre ev i) ->YaC z ev rec -> (forall q,w2n rec<=w2n q ->memory z q=memory post q) ->Yn9 post z bs tx msg fence first ->YDv bs tx msg fence first z) /\ (forall t,YgcW pre t bs tx msg fence first ->YDv bs tx msg fence first t).
Definition creation_setup(s:S):Prop:=forall d second h pre r,reached YR s Yz d ->Yj d=Yj s ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->Yj h=Yj s ->evaluate(creation_prefix second,h)=(r,pre) ->YaZ r ->YgeK s h pre second.
Lemma YgeL input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->YDv bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->creation_setup(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs d second h pre r LocalSite Frame LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkB(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkO bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->YeR ev rec' watch ->Ye9 ev rec' watch ->cellP(dec_clock x)ev rec' watch(memory(dec_clock x)watch) ->Yfy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\ QFa.record_words(dec_clock x)pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(YgeG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YkM(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(YgcU(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgXD(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4D _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y6F pre bs pl rows n bo arr tx log buf address msg fence first lo L(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(YgMC(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)). }
split;[exact(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9m(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1.
refine(conj Hp1(conj _(conj _(conj Hi1(conj(conj IxPre(conj OrderPre Marks)) (conj Up(conj Handles _)))))));[lia|lia|].
exact(YgeJ bs tx msg fence first ev rec tail(dec_clock x)root stack(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Ys3 x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(YgeG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h prior true second None ev rec kb(ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I Before After Buf Arena Fr Gap(proj1 Xs)Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields.
refine(YgXD(dec_clock x)post ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 St)_(Y4D _ _ _ _ _ _ _ Reg)_ _ Field(fun _=>PostMarks)Old).
- intros q([(i&Small& ->)|Above] &Ne);[|exact(HighPost q Above)].
exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))).
- intros i J;destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YXu pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))). }
split.
{ intros post z(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields Sz HiZ(KeepZ&MsgZ&MarksZ).
refine(YgXD(dec_clock x)z ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Sz)_(Yfc _ _ _ _ _ _ _ _(Y4D _ _ _ _ _ _ _ Reg)KeepZ)_ _ _(fun _=>MarksZ)Old).
- intros q([(i&Small& ->)|Above] &Ne).
+refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+exact(eq_trans(HiZ q ltac:(lia))(HighPost q Above)).
- intros i J;refine(eq_trans(MsgZ i J)_);destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YXu pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- refine(eq_trans(HiZ _ _)Field).
rewrite Yo by(pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
intro t.
exact(YgcX(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Ys3 x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End QbeR.
Module QbeS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCi QI2 QbYc QbYi Qcx QyV QjP QT QU QaF Qbo Qfo QFE QDc QbF6 QRN QaM QQ Qbd Qaz QJ Qab Qaj QgH QN Qap QSE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgeM(f:decl 64) (h t:S)r(ev:word 64) (Fail:S->Prop):Prop:=exists target pre u last,prefix_target Yb5[] (Yh f)=Some target/\ evaluate(before_mark Yb5(Yh f),h)=(None,pre) /\ Yx pre=Yx u/\ caller_path Yb5 target u(Yh f)h/\ reached(Yh f)h target u/\evaluate(target,u)=(r,last) /\ Yj t=Yj last/\ (Fail pre \/ ~YsR pre t ev).
Lemma YgeN(h t:S)f r ev(Fail:S->Prop): (f=guestFn_op_call \/f=guestFn_op_callcode) -> (exists v,r=Some(panSem.Return v)) \/ (exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->evaluate(Yh f,h)=(r,t) -> (forall pre,YsR pre t ev ->Fail pre) -> (exists exn,evaluate(before_mark Yb5(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/YgeM f h t r ev Fail.
Proof.
intros Kind Shape Run Lost.
assert(C:exists target,prefix_target Yb5[] (Yh f)=Some target).
{ destruct Kind as[->| ->];[exists YTU;exact(proj1 call_cut)|exists YTV;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
enough((exists exn,evaluate(before_mark Yb5(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t)) \/exists u last,caller_path Yb5 target u(Yh f)h/\reached(Yh f)h target u/\evaluate(target,u)=(r,last))as[(ex&Early)|(u&last&Path&Site&Bind)].
- left;exists ex;exact(conj Early(Lost t(Y0w t ev))).
- right;destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
exists target,pre,u,last;refine(conj Cut(conj Exec(conj Data(conj Path(conj Site(conj Bind(conj Exit _))))))).
destruct(classic(YsR pre t ev));[left;now apply Lost|now right].
- destruct Shape as[(v& ->)|(ex& ->)].
+destruct(Yhd _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
+destruct(YEM _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
Lemma YgeO(s u y:S)op j ev(Fail:S->Prop): (op=241 \/op=242) ->mapped s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->source_work YE Yz s=Some j ->Yj y=Yj u -> (forall pre,YsR pre y ev ->Fail pre) -> (forall pre t z v exn,YsR pre t ev ->mapped t ->Yj z=Yj t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwR,z)=(None,v) ->Yj y=Yj v ->Fail pre) ->let f:=Yax op in exists h t r,reached Yz s(Yh f)h/\Yj h=Yj s/\ evaluate(Yh f,h)=(r,t) /\ ((exists val,r=Some(panSem.Return val) /\Yj y=Yj t) \/ (exists exn z,r=Some(Exception(strlit "EvmErr")exn) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YwR,z)=(None,u))) /\ ((exists exn,evaluate(before_mark Yb5(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/YgeM f h t r ev Fail).
Proof.
intros Op M Fetch Call W End Loss Caught f.
assert(Kind:f=guestFn_op_call \/f=guestFn_op_callcode)by(unfold f;destruct Op as[->| ->];[now left|now right]).
assert(Four:op=241 \/op=242 \/op=244 \/op=250)by tauto.
pose proof(YiG _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(Yg2 s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfXv _ s _ z op rv Four Cen Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
assert(F:Yj y=Yj t)by(rewrite End;exact HEnd).
exists h,t,(Some(panSem.Return value));refine(conj AtH(conj En(conj HRun(conj(or_introl(ex_intro _ value(conj eq_refl F)))_)))).
refine(YgeN h t f _ ev Fail Kind(or_introl(ex_intro _ value eq_refl))HRun _).
intros pre Tail;apply Loss;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as(C&Path).
exact(conj(watch_frame o t y _ _ _ _ _ _ _ _ F C)(refund_trans _ _ _ Path(YC7 _ _ F))).
- destruct(YfXw _ s _ z op exn Four Cen Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
exists h,t,(Some(Exception(strlit "EvmErr")exn));refine(conj AtH(conj En(conj HRun(conj _ _)))).
+right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z));exact(conj eq_refl(conj HEnd(conj eq_refl Handler))).
+refine(YgeN h t f _ ev Fail Kind(or_intror(ex_intro _ exn eq_refl))HRun _).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
intros pre Rt;exact(Caught pre t(set_var(strlit "err")exn(set_locals(locals s)z))u exn Rt(YI _ _ _ _ HRun Mh)HEnd eq_refl Handler End).
Qed.
End QbeS.
Module QbeT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Q73 QCi QNq QI2 QbYc QfX QT Qpm QU Qao Qbj QFI Q62 Qfs QCS QFE QDc Qbn QbO1 QQ Qff Qac QaB QaZ QJ Qab Qaj QlW QN QaA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Definition YgeP(p:prog 64):=Seq YfxX(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq clear_empty p)).
Example funds_reject_shape:YAd=YgeP(Seq cr_s1 cr_s2) /\YCS=YgeP(Seq cr_s1(Seq cr_s2 cr_if)).
Proof. split;reflexivity. Qed.
Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ylr h x bs tx msg fence first ev rec a/\refund_path initial x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Away:forall i,List.In i Ykh ->a<>(ev+n2w i)%w).
Lemma YgeQ(x z:state 64 F):mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(proj1(proj2(proj1 Q)))as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbM _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9I entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YgQu h initial bs tx msg fence first ev rec a Fr Gap Away x(set_locals(locals x)u)G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Ykh List.In]in*;tauto.
Qed.
Lemma YgeR p(s t:state 64 F)r:Yeh(effect_function YcP 1)p=true ->mapped s ->W s ->evaluate(p,s)=(r,t) ->YaZ r ->W t.
Proof.
intros C M(Q&Path)Run Flow.
split;[exact(watch_stack p h s t ev rec 1 r bs tx msg fence first a C M Fr Gap Clear Run Flow Q)|].
exact(refund_trans initial s t Path(refund_stack p s t ev rec 1 r C M Fr(proj1(proj1(proj2 Q)))Run Flow)).
Qed.
Lemma YgeS(s t:state 64 F)p: (p=YAd \/p=YCS) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=YgeP(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold YgeP in Run.
destruct(Ya2 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgeR YfxX s m1 None Ck M Q Push Logic.I)as Q1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(YdW _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya2 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(YgeQ d m2 M1(watch_move h initial bs tx msg fence first ev rec a m1 d eq_refl Q1)Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya2 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgQv h initial bs tx msg fence first ev rec a Fr Gap Away m2 m3 _ _ W1 Q2 St1)as Q3.
refine(watch_move h initial bs tx msg fence first ev rec a u(YcU m1 u(strlit "empty"))eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YgQv h initial bs tx msg fence first ev rec a Fr Gap Away m3 u _ _ W2 Q3 Rest2).
- destruct(Ya2 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YgQv h initial bs tx msg fence first ev rec a Fr Gap Away m3 m4 _ _ W2 Q3 St2)as Q4.
exact(YgQw h initial bs tx msg fence first ev rec a Fr Gap Away m4 u(YI _ _ _ _ St2(YI _ _ _ _ St1 M2))Q4 IfR).
Qed.
Lemma YgeT(s t:state 64 F)p ex: (p=YAd \/p=YCS) ->mapped s ->W s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfxX q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold YgeP;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YBb _(Yn2 16)_ Safe m t ex(proj1(YI _ _ _ _ Push M))Rest).
- exact(YgeR YfxX s t _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End Rejection.
Lemma funds_entry {F} p q target(h pre u:state 64 F)ev:mapped h ->evaluate(p,h)=(None,pre) ->Yx pre=Yx u ->reached q h target u ->YsR pre u ev.
Proof.
intros M Run Eq R o bs tx msg fence first rec a Fr Gap Cls Away(Regions&Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Heap:YlS pre u).
2:{ exact(conj(conj(YXk o pre u _ _ _ _ _ Heap Regions) (cellP_data pre u ev rec a _(eq_sym Eq)Cell))(refund_memory pre u Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory u);reflexivity.
Qed.
Lemma YgeU {F} (pre m last t:state 64 F)ev r:mapped m ->YsR pre m ev ->Yj t=Yj last -> (last=m \/evaluate(QFI.after_started,m)=(r,last)) ->YaZ r ->YsR pre t ev.
Proof.
intros M Tail Exit End Fl o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
apply(watch_move o pre bs tx msg fence first ev rec a last t Exit).
destruct End as[->|Run];[exact W|].
exact(YgeR o pre bs tx msg fence first ev rec a Fr Gap Cls _ m last r started_tail_checked M W Run Fl).
Qed.
Lemma YgeV {F} (pre u m:state 64 F)ev p r:mapped u ->YsR pre u ev ->(p=YAd \/p=YCS) ->evaluate(p,u)=(r,m) ->(r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YsR pre m ev.
Proof.
intros M Tail Kind Run Exit o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
destruct Exit as[->|(ex& ->)].
- exact(YgeS o pre bs tx msg fence first ev rec a Fr Gap Cls Away u m p Kind M W Run).
- exact(YgeT o pre bs tx msg fence first ev rec a Fr Gap Cls u m p ex Kind M W Run).
Qed.
End QbeT.
Module QbeU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaM Q3q QbeS QbeT QbYc QbYb QbYi QyV QT Ql3 QU QbK Qao Qbo QaG QFI QCS QFE QDc QRN Qbn QQ Qbd Qac QJ Qab Qaj QN Qk5 Qar QcG.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Funds.
Context(f:decl 64) (h pre u last t:S) (ev:word 64).
Local Abbreviation body:=(Yh f).
Hypotheses(M:mapped h) (Prefix:evaluate(before_mark Yb5 body,h)=(None,pre)) (Data:Yx pre=Yx u) (Exit:Yj t=Yj last) (Bad:~YsR pre t ev).
Lemma YgeW en:reached body h Ybl en ->Yx en=Yx u ->YF en ev/\empty_word en.
Proof.
intros R En;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&_) &_).
exfalso;apply N;pose proof(proj1 Sx)as(Ev&_&Empty&_);exact(conj Ev Empty).
Qed.
Definition YgeX(r:option(result 64)):Prop:=exists en mid value,r=Some(panSem.Return value) /\reached body h Ybl en/\ YF en ev/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid/\YFD u en.
Lemma YgeY m r pay: (pay=cc_pay \/pay=YvP) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QFI.after_started,m)=(r,last) ->YaZ r ->YgeX r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybl en/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFD u en).
{ exact(Yfyc _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
destruct(YgeW en Reach En)as(A&empty&Empty).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y4R _ _ _ Key Tail)as(value& ->).
pose proof(QFI.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(YgQt en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
refine(YgeU pre m last t ev r(YI _ _ _ _ Run Mu)_ Exit(or_intror Tail)Flow).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a mid m Frame(YgQx o pre bs tx msg fence first ev rec a Fr Gap Cls Away en mid flag Me(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))Reach o bs tx msg fence first rec a Fr Gap Cls Away Q)Depth)).
Qed.
Lemma YgeZ pay ex: (pay=cc_pay \/pay=YvP) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) -> (forall en,reached body h Ybl en ->YZ en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybl en/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yj last=Yj mid).
{ destruct Pay as[->| ->];[exact(YfXp _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfY2 _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
destruct(YgeW en R En)as(A&Empty).
apply Bad;exact(YgR4 h pre en mid t f _ ev ex M Prefix(eq_trans Data(eq_sym En))R A Empty(Arena en R)Gen(eq_trans Exit Frame)).
Qed.
Lemma Ygea reject pay r: (reject=YAd \/reject=YCS) ->(pay=cc_pay \/pay=YvP) ->let test:=If YAI reject pay in falls_through test=true ->reached body h(Seq test QFI.after_started)u ->evaluate(Seq test QFI.after_started,u)=(r,last) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall en,reached body h Ybl en ->YZ en) ->YgeX r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(funds_entry _ _ _ h pre u ev M Prefix Data Site)as Head.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(YgeU pre m last t ev r(YI _ _ _ _ Test Mu) (YgeV pre u m ev reject None Mu Head Reject Test(or_introl eq_refl))Exit(or_intror Tail)Fl).
+exact(YgeY m r pay Pay Mu Reach Test Tail Fl).
- pose proof(YiD test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(YgeU pre last last t ev _(YI _ _ _ _ Test Mu) (YgeV pre u last ev reject _ Mu Head Reject Test(or_intror(ex_intro _ ex eq_refl)))Exit(or_introl eq_refl)Fl).
+exfalso;exact(YgeZ pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.
Lemma Ygeb f(h pre u last t en:S)ev:mapped h ->evaluate(before_mark Yb5(Yh f),h)=(None,pre) ->Yx pre=Yx u ->Yx en=Yx u ->reached(Yh f)h Ybl en ->Yj t=Yj last ->~YsR pre t ev ->exists rec,YH ev/\w2n rec+104<=w2n ev/\child_arena en rec.
Proof.
intros M Run Data En R _ Bad;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Run(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&_) &_).
exfalso;apply N;exists rec;split;[exact Fr|split;[exact Gap|]].
destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) & (b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto.
Qed.
Theorem Ygec(f:decl 64) (h t:S)r ev: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall en,reached(Yh f)h Ybl en ->YZ en) ->YgeM f h t r ev(fun _=>False) ->exists pre u,evaluate(before_mark Yb5(Yh f),h)=(None,pre) /\ (exists target,caller_path Yb5 target u(Yh f)h) /\ Yx pre=Yx u/\YgeX f h u t ev r/\ (forall en,reached(Yh f)h Ybl en ->Yx en=Yx u ->exists rec,YH ev/\w2n rec+104<=w2n ev/\child_arena en rec).
Proof.
intros Kind M Flow Ga(target&pre&u&last&Cut&Prefix&Data&Path&At&Run&Exit& [Bad|Bad]);[contradiction|].
exists pre,u;refine(conj Prefix(conj(ex_intro _ target Path)(conj Data(conj _ _)))).
2:{ intros en R E;exact(Ygeb f h pre u last t en ev M Prefix Data E R Exit Bad). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Run.
exact(Ygea _ h pre u last t ev M Prefix Data Exit Bad YCS YvP r(or_intror eq_refl)(or_intror eq_refl)Ft At Run Flow Ga).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Run.
exact(Ygea _ h pre u last t ev M Prefix Data Exit Bad YAd cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Run Flow Ga).
Qed.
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
Import QbeT Qbbt QT Qpm QU QbW Qao Q62 QCS QFE QDc QbO1 QQ QaB QaZ QlW QN QaA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma Yged(x z:S):mapped x ->YaC x ev rec ->evaluate(clear_empty,x)=(None,z) ->YwW ev rec x z.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbM _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9I entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YgXJ ev rec Fr Gap x(set_locals(locals x)u)G D B _ Sx).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Ykh List.In]in*;tauto.
Qed.
Lemma Ygee(s t:S)p: (p=YAd \/p=YCS) ->mapped s ->YaC s ev rec ->evaluate(p,s)=(None,t) ->YwW ev rec s t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=YgeP(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold YgeP in Run.
destruct(Ya2 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgXI ev rec Fr Gap YfxX s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(YdW _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya2 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Yged d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya2 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgXK ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
assert(Final:YwW ev rec m3 u).
{ destruct End as[->| ->].
- exact(YgXK ev rec Fr Gap m3 u _ _ W2(proj1(proj1 Q3))Rest2).
- destruct(Ya2 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YgXK ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
exact(YxD ev rec m3 m4 u Q4(YgXL ev rec Fr Gap m4 u(YI _ _ _ _ St2(YI _ _ _ _ St1 M2))(proj1(proj1 Q4))IfR)). }
exact(YxD ev rec s m1(YcU m1 u(strlit "empty"))Q1(YxD ev rec m1 m2 u Q2(YxD ev rec m2 m3 u Q3 Final))).
Qed.
Lemma Ygef(s t:S)p ex: (p=YAd \/p=YCS) ->mapped s ->YaC s ev rec ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->YwW ev rec s t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfxX q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold YgeP;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YBb _(Yn2 16)_ Safe m t ex(proj1(YI _ _ _ _ Push M))Rest).
- exact(YgXI ev rec Fr Gap YfxX s t 1 _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End PaidReject.
End QbeV.
Module QbeW.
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
Import Qbbu Qbbq Qbbt QmI QbeV QbW QaF Qao QaG QQ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidExit.
Context(start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(YDv bs tx msg fence first).
Lemma Ygeg(u last z v:S)ev rec ex:mapped last ->YaC u ev rec ->YwW ev rec u last ->Yj z=Yj last ->FLOOKUP(locals z)(strlit "err")=Some ex ->evaluate(YwR,z)=(None,v) ->Yj y=Yj v ->L u ->L y.
Proof.
intros M Live A Z Err Catch End.
destruct(YgXP start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo M Z Err Catch End Post)as(e&r&E&R&B).
pose proof(proj1(proj1(proj1 A)))as(Ev&Cur&_).
unfold YF in E;rewrite Ev in E;injection E as<-.
rewrite Cur in R;injection R as<-.
exact(YgXQ start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post(proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (YxD ev rec u last y A B)).
Qed.
End PaidExit.
End QbeW.
Module QbeX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG QbeF Qbdj Qbbt Qbby Q3q QbeV QbYb QyV QT QU QbW Qao Qbj QFI QCS QFE QDc QRN Qbn QQ Qbd Qac QJ Qab Qaj QN Qk5 Qar QcG.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition Ygeh(f:decl 64) (h u t:S)ev(r:option(result 64)):Prop:=exists en mid value,r=Some(panSem.Return value) /\reached(Yh f)h Ybl en/\ YF en ev/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid/\ YFD u en/\(Ygdt u ev ->YgcY en ev).
Section Paid.
Context(f:decl 64) (h u last:S) (ev rec:word 64).
Local Abbreviation body:=(Yh f).
Hypotheses(M:mapped h) (Fr:YH ev) (Gap:w2n rec+104<=w2n ev) (Live:YaC u ev rec) (Bad:~YwW ev rec u last).
Lemma paid_seed en:reached body h Ybl en ->Yx en=Yx u ->be en=be u ->memaddrs en=memaddrs u ->YwW ev rec u en.
Proof.
intros R E B D.
refine(YgXJ ev rec Fr Gap u en(f_equal snd E)D B _ Live).
intros a _;now rewrite(f_equal fst E:memory en=memory u).
Qed.
Lemma Ygei m r pay: (pay=cc_pay \/pay=YvP) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QFI.after_started,m)=(r,last) ->YaZ r ->Ygeh f h u last ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybl en/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFD u en/\(Ygdt u ev ->YgcY en ev)).
{ exact(Ygdu _ _ _ _ _ ev Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(paid_seed en Reach En(eq_trans(reached_byte_order _ _ _ _ Reach)(eq_sym(reached_byte_order _ _ _ _ Site))) (eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(proj1(proj1 Base))as Stack.
pose proof(proj1 Stack)as(A&_& (empty&Empty) &_).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y4R _ _ _ Key Tail)as(value& ->).
pose proof(QFI.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj Frame Addresses)))))).
- exfalso;apply Bad.
pose proof(YgQt en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
pose proof(YgXM ev rec Fr Gap en mid flag Me Stack Depth)as W.
pose proof(YLd ev rec mid m Frame(proj1(proj1 W)))as Fm.
pose proof(YgXI ev rec Fr Gap _ m last 1 _ started_tail_checked(YI _ _ _ _ Run Mu)(proj1(proj1 Fm))Tail Flow)as Ft.
exact(YxD ev rec u en last Base(YxD ev rec en mid last W(YxD ev rec mid m last Fm Ft))).
Qed.
Lemma Ygej pay ex: (pay=cc_pay \/pay=YvP) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) -> (forall en,reached body h Ybl en ->YZ en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybl en/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yj last=Yj mid).
{ destruct Pay as[->| ->];[exact(YfXp _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfY2 _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(paid_seed en R En(eq_trans(reached_byte_order _ _ _ _ R)(eq_sym(reached_byte_order _ _ _ _ Site))) (eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(YgXb ev rec Fr Gap en mid ex Me(Arena en R)(proj1(proj1 Base))Gen)as W.
apply Bad;exact(YxD ev rec u en last Base(YxD ev rec en mid last W(YLd ev rec mid last Frame(proj1(proj1 W))))).
Qed.
Lemma Ygek reject pay r: (reject=YAd \/reject=YCS) ->(pay=cc_pay \/pay=YvP) ->let test:=If YAI reject pay in falls_through test=true ->reached body h(Seq test QFI.after_started)u ->evaluate(Seq test QFI.after_started,u)=(r,last) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall en,reached body h Ybl en ->YZ en) ->Ygeh f h u last ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad.
pose proof(Ygee ev rec Fr Gap u m reject Reject Mu Live Test)as W.
exact(YxD ev rec u m last W(YgXI ev rec Fr Gap _ m last 1 _ started_tail_checked(YI _ _ _ _ Test Mu)(proj1(proj1 W))Tail Fl)).
+exact(Ygei m r pay Pay Mu Reach Test Tail Fl).
- pose proof(YiD test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ygef ev rec Fr Gap u last reject ex Reject Mu Live Test).
+exfalso;exact(Ygej pay ex Pay Mu Reach Test Arena).
Qed.
End Paid.
End QbeX.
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
Import QCi Qbe7 QbYf Qbbr QbWk Q7I QbcB QPb QYM Qbd3 QXm QbdY QI2 QbYd QSu QN5 QDp QbYr Qas QZ QT QkX Q0w QDd Qe0 QbW Qan Qaa Qao Qb9 QbE Qah QaE Qbn Qqh QdH Qml Qyl QQ Qa9 QfP QeY Qac Qbe5 Qai Qaq QJ Qab Qaj Qly QY QN QbH0 QG QCI Qak QAR QbS4 Qar Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma length_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YH ev ->w2n rec+104<=w2n ev ->YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->Yl z ev 32=Yl x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YgC _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
unfold Yl;destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Yfd1 input ctxt s0 k sys sys en z target v(ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygel start h pre f0 r ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(YgdO(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YgRv s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygc5 bs pl rows n bo arr tx log buf msg fence first h f0 ev -> (forall site args x p ls rt v z,YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->Yl z ev 32=Yl x ev 32) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\Yl pre ev 32=Yl s ev 32.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
refine(length_step s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(YgX Yr3 _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)as(site0&Site0&Here0).
clear Visit Here site;rename site0 into site,Site0 into Visit,Here0 into Here.
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ym0 in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(Ydw(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\Yl z' ev 32=Yl y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGc bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygc7 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGu(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YfX opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgRX opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhu opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y82 x ev ls Fr(proj2(proj2 I0))).
exact(YgR0 opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6N s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgRd x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|rewrite<-Rx;unfold Yl;apply High;destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydw(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y4q en z val(fun y=>Live ev rec a y/\Yl y ev 32=Yl s ev 32)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact Ru.
*intros u y Fresh(Lu&Ru);split.
-- exact(YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
rewrite<-Ru;unfold Yl;apply Hi;destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly(eq_trans Kp Rx)).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz(eq_trans Kp Rx)).
- split.
2:{ unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbeY.
Module QbeZ.
Import Qab QjP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL Qa1T.
Import backend_common.
Import Qax Qoa QuY.
Local Opaque Yi evaluate.
Import Qaj QaG Qao QaeN QrP Qq6 Qft.
Local Opaque YT6.
Import QCI QaM.
Import Qcx Qbo QJ Qb9 QbA ProtectedGlobal Q7o Qck Qag Qa6.
Import Qbe3 QLT Qjy Qa5 Qbe5 Qly.
Definition Ygem:=[strlit "out_start";strlit "out_size"].
Definition Ygen key name tail:prog 64:=DecCall(strlit key)One(strlit "sat_word")[Var Local(strlit name)]tail.
Definition Ygeo op:=Ygen "os" "out_start"(Ygen "osz" "out_size"(Y6Q(Ypv op))).
Definition Ygep(p:prog 64):=match p with DecCall key _ _ _ _=>bool_decide(key=strlit "os")|_=>false end.
Example after_expansion_converts op:op=244 \/op=250 ->prefix_target Ygep Ygem(YgdK op)=Some(Ygeo op).
Proof. intros[->| ->];reflexivity. Qed.
Import Q7o Qcs Qjy Qav Qaf QEC.
Definition Ygeq op:=before_mark Ygep(YgdK op).
Lemma Yger {F} op(s t:state 64 F)ev: (op=244 \/op=250) ->code s=Yi ->YF s ev ->evaluate(Ygeq op,s)=(None,t) ->YF t ev/\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbRk(Ywn[72])(fun _ _=>false)YIQ(Ygeq op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:Yqo(Ygeq op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")Ynj(Ygeq op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yap _ _(proj1 active_writer_table)(Ygeq op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:Yft(Ygeq op)s addr).
{ apply(YbRl(Ywn[72])(fun _ _=>false)YIQ _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(YeP Y3c YIQ setup_reads_only u f args b ls rt(YJ _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaU Y3c YIQ setup_reads_only _(set_locals ls(dec_clock u))_ st(YJ _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(YBC _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i&w& [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(YhE(Ygeq op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.
Lemma Yges {F} root(start s t:state 64 F)key name tail a b c d rv:code start=Yi ->reached root start(Ygen key name tail)s ->FLOOKUP(locals s)(strlit name)=Some(Yjv a b c d) ->evaluate(Ygen key name tail,s)=(Some(panSem.Return rv),t) ->exists u last,reached root start tail u/\Yx u=Yx s/\locals u=locals s|+ (strlit key,ValWord(Yhy a b c d)) /\evaluate(tail,u)=(Some(panSem.Return rv),last) /\Yj t=Yj last.
Proof.
intros C At V E;destruct(Yzj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&w&z&last&Args&L&B&Call&K&Rest).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yht)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
pose proof L as LocalLook;unfold lookup_code in L;rewrite(YlT _ _ _ _ At),C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YdHT en z a b c d _ eq_refl Call)as ->;pose proof(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_sat_word)ltac:(vm_compute;reflexivity)en z _(eq_trans(YlT _ _ _ _ At)C)Call)as Data end.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs' &pc' &ls' &rt' &w' &z' &last' &A' &L' &B' &R' &Back).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs')in A';cbn[extra.OPT_MMAP eval]in A';rewrite V in A';injection A' as<-.
rewrite LocalLook in L';injection L' as<- <- <-;rewrite Call in B';injection B' as<- <-;rewrite Rest in R';injection R' as<-.
eexists;exists last;split;[exact K|split;[exact Data|split;[reflexivity|split;[exact Rest|rewrite Back;reflexivity]]]].
Qed.
Theorem Yget {F} op(s t:state 64 F)a b c d i j k l rv: (op=244 \/op=250) ->code s=Yi ->FLOOKUP(locals s)(strlit "out_start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "out_size")=Some(Yjv i j k l) ->evaluate(YgdK op,s)=(Some(panSem.Return rv),t) ->exists site last,reached(YgdK op)s(Y6Q(Ypv op))site/\ Ya site(strlit "os")(Yhy a b c d) /\Ya site(strlit "osz")(Yhy i j k l) /\ evaluate(Y6Q(Ypv op),site)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ (forall ev,YF s ev ->YF site ev/\forall addr,addr<>(ev+n2w 72)%w ->memory site addr=memory s addr).
Proof.
intros Op C Off Size Run.
destruct(Yhd _ _ _ _(after_expansion_converts op Op)_ _ _ _ _(reached_root _ s)Run)as(u&z&Path&At&Keys&E).
destruct(Ykr _ _ _ _ _ Path _ _ E)as(endc&Outer&Ez);rewrite Run in Outer;injection Outer as<-.
destruct(Yges _ _ u z "os" "out_start" _ a b c d rv C At(eq_trans(Keys(strlit "out_start")ltac:(cbn;auto))Off)E)as(v&z' &Av&Dv&Lv&E' &Ez').
assert(V:FLOOKUP(locals v)(strlit "out_size")=Some(Yjv i j k l))by(rewrite Lv,FLOOKUP_UPDATE;exact(eq_trans(Keys(strlit "out_size")ltac:(cbn;auto))Size)).
destruct(Yges _ _ v z' "osz" "out_size" _ i j k l rv C Av V E')as(site&last&Visit&Ds&Ls&End&Elast).
exists site,last;split;[exact Visit|];split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE,Lv,FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE;reflexivity|split;[exact End|split;[exact(eq_trans Ez(eq_trans Ez' Elast))|]]]].
intros ev Active;destruct(YfM _ _ _ _ _ Path)as(finish&Prefix&Df).
destruct(Yger op s finish ev Op C Active Prefix)as(Act&Keep).
pose proof(eq_trans Ds(eq_trans Dv(eq_sym Df)))as Data;split.
- unfold YF;rewrite(f_equal snd Data:globals site=globals finish);exact Act.
- intros addr H;rewrite(f_equal fst Data:memory site=memory finish);exact(Keep addr H).
Qed.
End QbeZ.
Module Qbea.
Import Qab.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL QaZ Qa1T.
Import backend_common.
Import Qoa QuY.
Local Opaque Yi evaluate.
Import Qao QaeN.
Local Opaque YT6.
Import QCI QaM.
Import QJ ProtectedGlobal Qa6.
Import Qbe3 QLT Qjy QEZ Qly.
Lemma Ygeu {F} op(s:state 64 F)vs pc ls rt off size: (op=244 \/op=250) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->extra.OPT_MMAP(eval s)(fst(Ylp(Ypv op)))=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(pc,(ls,rt)) ->pc=Yh guestFn_generic_call/\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YdE3;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YdE3;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdE2 in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
injection Look as<- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
End Qbea.
Module Qbeb.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import Qav QaH QG.
Import asm.
Import QbL QhS QaM QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Import asm.
Import QbL QhS QaM QbH Qav QaX Qbp.
Import QLe QAD Qk5 Qfo.
Definition Ygev(p:prog 64):bool:=match p with|Dec k _(Var Global g) (Seq(panLang.Call _ f _) (Dec m _ _ _)) =>bool_decide(k=strlit "empty") &&bool_decide(g=strlit "evm_empty") &&bool_decide(f=strlit "set_retdata") &&bool_decide(m=strlit "msg") |_=>false end.
Definition Ygew f:=negb(existsb(fun g=>bool_decide(f=g))(sys_bad++map strlit["generic_create";"op_create";"op_create2";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_create_message";"process_message";"process_message_call";"process_transaction";"run_frames"])).
Fixpoint unique_generic(p:prog 64):bool:=negb(Ygev p) &&match p with|Seq a b=>excludes_site Ygev Ygew a&&unique_generic b|Dec _ _ _ b=>unique_generic b|DecCall _ _ f _ b=>if bool_decide(f=strlit "generic_call")then excludes_site Ygev Ygew b else Ygew f&&unique_generic b|_=>false end.
Example generic_checks:forallb(YaF Ygev Ygew)(functions guestAst)=true/\ (match Ybl with Dec _ _ _ b=>excludes_site Ygev Ygew b|_=>false end)=true/\ unique_generic(Yh guestFn_op_staticcall)=true/\ unique_generic(Yh guestFn_op_delegatecall)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Lemma Ygex {F} p(s t:state 64 F):code s=Yi ->excludes_site Ygev Ygew p=true ->reached p s Ybl t ->False.
Proof.
intros C X R;pose proof(YaU _ _(proj1 generic_checks)_ _ _ _ C X R)as Bad;discriminate Bad.
Qed.
Lemma Ygey {F}(s t:state 64 F):code s=Yi ->reached Ybl s Ybl t ->s=t.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_&E)|(p&u&Step&More)];[exact E|].
rewrite begin_generic_shape in Step;inversion Step;subst;exfalso.
exact(Ygex _ _ _(YfB _ _ _ _ C Step) (proj1(proj2 generic_checks))More).
Qed.
Local Opaque Ybl.
Lemma Ygez {F} p(s t:state 64 F):Ygev p=false ->reached p s Ybl t ->exists q u,child_run p s q u/\reached q u Ybl t.
Proof.
assert(M:Ygev Ybl=true)by(rewrite begin_generic_shape;reflexivity).
intros B R;destruct(Ya5 _ _ _ _ R)as[(-> &_)|E];[congruence|exact E].
Qed.
Lemma Ygf0 {F} k sh args b(s t:state 64 F):code s=Yi ->excludes_site Ygev Ygew b=true ->reached(DecCall k sh(strlit "generic_call")args b)s Ybl t ->exists ls rt,QJ.entry_call s(strlit "generic_call")args Ybl ls rt/\t=set_locals ls(dec_clock s).
Proof.
intros C X R;destruct(Ygez(DecCall k sh(strlit "generic_call")args b)_ _ eq_refl R)as(q&u&Step&More).
pose proof(YfB _ _ _ _ C Step)as Cu.
inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ ?body _ _|- _=>assert(Eq:body=Ybl)by(destruct E as(vs&_&L&_);rewrite C in L;exact(YapC _ _ _ _ L));subst body end.
do 2 eexists;split;[eassumption|symmetry;exact(Ygey _ _ Cu More)].
- exfalso;exact(Ygex _ _ _ Cu X More).
Qed.
Lemma Ygf1 {F} k sh f args b(s t:state 64 F):code s=Yi ->Ygew f=true ->reached(DecCall k sh f args b)s Ybl t ->exists body ls rt v z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ reached b(set_var k v(set_locals(locals s)z))Ybl t.
Proof.
intros C Fok R;destruct(Ygez(DecCall k sh f args b)_ _ eq_refl R)as(q&u&Step&More).
pose proof(YfB _ _ _ _ C Step)as Cu.
inversion Step;subst.
- exfalso;eapply Ygex;[exact Cu| |exact More].
eapply YeP;[exact(proj1 generic_checks)|exact C|eassumption|exact Fok].
- do 5 eexists;split;[eassumption|split;[eassumption|exact More]].
Qed.
Theorem Ygf2 {F} p:forall(s a b:state 64 F),code s=Yi ->unique_generic p=true ->reached p s Ybl a ->reached p s Ybl b ->a=b.
Proof.
induction p;intros s0 x y C Check R S;cbn[unique_generic]in Check;apply andb_true_iff in Check as[Off H];try discriminate H;apply negb_true_iff in Off.
- destruct(Ygez _ _ _ Off R)as(q&u&Step&More).
destruct(Ygez _ _ _ Off S)as(q' &u' &Step' &More').
pose proof(YfB _ _ _ _ C Step)as Cu.
inversion Step;subst;inversion Step';subst.
eapply IHp;[exact Cu|exact H|exact More|].
match goal with E:eval _ _=Some _,E':eval _ _=Some _|- _=>rewrite E in E';injection E' as<-;exact More' end.
- apply andb_true_iff in H as[X T].
assert(Next:forall z,reached(Seq p1 p2)s0 Ybl z ->exists u,evaluate(p1,s0)=(None,u) /\reached p2 u Ybl z).
{ intros z Z;destruct(Ygez _ _ _ Off Z)as(q&u&Step&More);inversion Step;subst.
- exfalso;exact(Ygex _ _ _ C X More).
- eexists;split;[eassumption|exact More]. }
destruct(Next _ R)as(u&E&M);destruct(Next _ S)as(w&E' &M').
rewrite E in E';injection E' as<-;exact(IHp2 u x y(eq_trans(evaluate_code_invariant _ _ _ _ E)C)T M M').
- match type of H with context[bool_decide(?fn=strlit "generic_call")]=>destruct(bool_decide(fn=strlit "generic_call"))eqn:B end.
+apply bool_decide_spec in B;subst.
destruct(Ygf0 _ _ _ _ _ _ C H R)as(ls&rt&E& ->).
destruct(Ygf0 _ _ _ _ _ _ C H S)as(ls' &rt' &E' & ->).
destruct(Yecz _ _ _ _ _ _ _ _ _ E E')as(_& <- &_);reflexivity.
+apply andb_true_iff in H as[X T].
destruct(Ygf1 _ _ _ _ _ _ _ C X R)as(d&ls1&rt1&v1&z&E&A&M).
destruct(Ygf1 _ _ _ _ _ _ _ C X S)as(d' &ls2&rt2&v2&z' &E' &A' &M').
destruct(Yecz _ _ _ _ _ _ _ _ _ E E')as(<- & <- &_).
rewrite A in A';injection A' as<- <-.
eapply IHp;[|exact T|exact M|exact M'];exact(eq_trans(evaluate_code_invariant _ _ _ _ A)C).
Qed.
Corollary Ygf3 {F} op(s x y:state 64 F):op=244 \/op=250 ->code s=Yi ->reached(Yh(Yax op))s Ybl x ->reached(Yh(Yax op))s Ybl y ->x=y.
Proof.
intros O C;apply(Ygf2(Yh(Yax op))s x y);[exact C|].
destruct generic_checks as(_&_&S&D);destruct O as[->| ->];[exact D|exact S].
Qed.
End Qbeb.
Module Qbec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy Qbe9 Qbe7 Qbdj Qq6 QZ QT Qag QbeZ QiH Qck Qao QaG Qfo Qbea QbE QaM QQ Qjy Qac Qbe5 QbeJ Qbeb QJ Qbu Qly Qbe4 QbeI Qa5 QY QrP QN Qk5 Qar Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Lemma Ygf4 {F} op(s t entry:state 64 F)ev rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yae s ev ->YZ s ->Yer s ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))s Ybl entry -> (forall z,evaluate(YgdO(Yh(Yax op)),s)=(None,z) ->YF z ev/\Yl z ev 32=Yl s ev 32) ->YgcY entry ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R Watch.
destruct(Yvx s ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
set(cur:=Y8(memory s)ev 32)in*.
set(gas:=Y8(memory s)ev 64)in*.
destruct(Yge3 op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(YgdM op paid endc rv fee delta Op(eq_trans(YlT _ _ _ _ Pay)(proj1 M))X Body)as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&finish&Prefix&Snapshot).
pose proof(reached_trans _ _ _ _ _ _ Pay Visit)as Reach.
destruct(Ygda op s site paid finish en _ Op(proj1 M)Pay Site eq_refl Prefix Snapshot)as(z&Cut&View).
destruct(Watch z Cut)as(A&Cell).
destruct(Yge4 z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active&L).
assert(Length:Yl next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yl;rewrite(f_equal fst Data:memory next=memory closed).
exact(YgdH en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YF next ev).
{ unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yap _ _(proj1 active_writer_table)(Ydc,en) (eq_trans(YlT _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(Yjv a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(Yjv i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(reached_trans _ _ _ _ _ _ Pay After)as Later.
clear Site Args Visit Body;rename site into oldsite.
destruct(Yget op next last a b c d i j k l rv Op(eq_trans(YlT _ _ _ _ Later)(proj1 M))O0 Z0 Tail)as(site&fin&Visit&O&Z&E&Middle&Frame).
pose proof(reached_trans _ _ _ _ _ _ Later Visit)as Site.
assert(Actual:Y6Q(Ypv op)=DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Ypv op)))(snd(Ylp(Ypv op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&started&final&z1&Args&Look&Entry&Body&_&TailRun).
pose proof Look as LocalLook.
rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
destruct(Ygeu op site vs pc ls rt _ _ Op O Z Args Look)as(-> &Foff&Fsize).
pose proof(Ygf3 op s _ entry Op(proj1 M)Entry R)as Back.
rewrite<-Back.
eexists _,_;refine(conj Foff(conj Fsize _)).
destruct(Frame ev Enext)as(Act&Keep).
assert(Same:Yl site ev 32=panSem.Word(cur+delta)%w).
{ unfold Yl;rewrite Keep;[exact Length|intro Eq;apply Qa6.YdC in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }
change(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n(theWord(Yl site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qbec.
Module Qbed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlz Qbd8 Qbbr QmI QbYu QbdA QbYl QSu QDp QbWT QcI Qas QZ QT QbW Qan QaF FrameIterationWork Qao QaG Qfo Qah Qzy QaE Qos Qbn QQ Qbz Qac Qai QJ Qab Qly QY QN QG Qay Qar Qa6.
Import QVX Qml QbdZ QbdY Q7I Qbbq Q8s QdJ QbN Qub Q19 Qbdi QbdT Qpp Qqq.
Import Qbe7 QbeY Qbec Qbdj Qbdl Qbdm Qk5 QbE BBCopy Qae.
Import QPb.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Ygf5(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Ydw(Yh(Yax op)),h)=(r,pre) ->YaZ r ->exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaC s ev rec/\YaC pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfm s pre bs tx msg fence first/\ YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ YDv bs tx msg fence first pre/\ YpD pre ev rec/\ (exists tail root stack,YaH pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YkO bs pl rows n bo arr tx log buf msg fence first pre) /\ (forall en t,reached(Yh(Yax op))h Ybl en ->YpD en ev rec ->Ygci en t ev rec tail root stack ->Ygcl en t ev rec tail) /\ (forall en t rv,Yer h ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))h Ybl en ->YgcY en ev)) /\ (forall t,YgcW pre t bs tx msg fence first ->YDv bs tx msg fence first t).
Lemma Ygf6 input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->YDv bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->Ygf5(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygau input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(Ygar(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgRp(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgRZ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkB(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ygc6(dec_clock x)bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h(Yax op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>YgYT input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(Ygc8(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre(Yax op)r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(YgcU(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgXD(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4D _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split;[exact(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9m(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|split].
+destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia.
+split.
*intros en t R Log Entry.
exact(Ygcm input ctxt s0 k en t ev rec tail root stack D(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))Fr Gap Log Entry).
*intros en t rv Range Body R.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
assert(Ah:YF h ev)by(change(YF(Yj h)ev);now rewrite H).
assert(Bh:Yae h ev)by(change(Yae(Yj h)ev);now rewrite H).
assert(Gh:YZ h)by(change(YZ(Yj h));now rewrite H).
refine(Ygf4 op h t en ev rv Op(path_mapped _ _ _ _ M Origin)Fr Ah Bh Gh Range Body R _).
intros z Cut.
pose proof(fun site args st p ls rt v z0=>length_lookup input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z0 ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Fr Gap)as LenLookup.
destruct(Ygel(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h z(Yax op)None ev rec kb Kind Origin H Cut Logic.I Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing LenLookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as(LiveZ&LenZ).
split;[exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveZ))))))|].
unfold Yl;rewrite(f_equal memory H:memory h=memory(dec_clock x));exact LenZ. }
intro t.
exact(YgcX(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Ys3 x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbed.
Module Qbee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbdl QT Qav Qch QbI QQ Qfe Qac Qfj QaS Qcv Qae Qad.
Open Scope N_scope.
Local Opaque evaluate.
Example start_heap_checks:check_marks[] (Yh guestFn_frame_start)=true/\ Yg5(Yh guestFn_frame_start)=true/\ excludes_site YmI YmR(Yh guestFn_frame_start)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygf7(s t:S)ev rec tail root stack hp stop:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yn t stop ->Ygci s t ev rec tail root stack ->w2n hp<=w2n stop.
Proof.
intros M H High End(entry&last&child&cr&cm&out&At&Run&Back&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Keys&_).
assert(Start:YaK(w2n hp)(globals entry)).
{ exists hp;split;[exact(eq_trans(Keys _(or_introl eq_refl))H)|lia]. }
destruct start_heap_checks as(A&B&C).
destruct(Yh2 _ entry last _ out(proj1(path_mapped _ _ _ _ M At))A B C Start Run)as(top&Ptr&Bound).
unfold Yn in End;rewrite(f_equal snd Back:globals t=globals last),Ptr in End.
injection End as<-;lia.
Qed.
End Qbee.
Module Qbef.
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
Import QCT QbXF Qb3 Qro QayX Qaa Qlb QUD QeG QeY Qat QaT Qae QdJ Qa0 Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Ygf8(s:S) (bs tx msg hp:word 64):w2n bs+80<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->Yb8 s tx ->forall p,record_word s tx msg p ->w2n bs<=w2n p.
Proof.
intros BT TM Top Fields p[->|(spec&Kind& [->|(h&r&b&n&H&Slot&Row&Seg&Cell)])].
- rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct Kind as[->| ->];cbn[record_offset];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- assert(I:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn;tauto).
pose proof(Fields spec _ I Slot)as Low.
destruct Row as((_&_&_&_&_&_&_&_& (pos&next&live&slots&Lay&_)) &_).
pose proof(YeND _ _ _ _ _ _ _ _ _ b n Lay Seg)as(L&_).
unfold YC in Cell;lia.
Qed.
Lemma Ygf9(s t:S)bs pl rows n bo arr tx log builder msg fence first hp stop:Ye0 s bs pl rows n bo arr tx log builder msg fence first ->Yb8 s tx ->Ygm s tx ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yn9 s t bs tx msg fence first.
Proof.
intros Ix Fields Marks H P Al Span BG TG D B Keep.
destruct(YB5 s bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L&_).
pose proof L as(Ptr&_&_&BT&TF&FM&Top&FH&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- refine(Y1P s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L P Al Span BG TG D B _).
intros a A;exact(Keep a(YJm s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A) (Yt4 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
- split.
+intros i I;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+refine(proj2(YgMy s t tx msg hp stop H P(proj1 Span)D B _)Marks).
intros a W;exact(Keep a(Ygf8 s bs tx msg hp BT ltac:(lia)ltac:(lia)Fields a W) (YgMx s tx msg hp H ltac:(lia)ltac:(lia)a W)).
Qed.
End Qbef.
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
Import QCT Qbdl Qbee Qbef Qro QZ QT Qao QaG QQ QeY Qac Qacs Qjr QJ Qaj QN Qk5 Qae QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgfA(en t:S) (bs:word 64):Prop:=exists entry last child cm cr out a hp,reached Ybl en(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),last) /\ Yx t=Yx last/\YF entry child/\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yl entry child 112=panSem.Word cm/\YiQ entry cm/\ ~Yd8h entry cm/\Yn entry hp/\w2n hp<=scratchStart/\ w2n bs<=w2n a/\w2n a+8<=w2n hp/\memory last a<>memory entry a/\ FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs).
Lemma YgfB(pre en t:S)bs pl rows n bo arr tx log builder msg fence first ev rec tail root stack:mapped en ->Yx pre=Yx en ->memaddrs t=memaddrs pre ->be t=be pre ->Ye0 pre bs pl rows n bo arr tx log builder msg fence first ->Yb8 pre tx ->Ygm pre tx ->Ye0 t bs pl rows n bo arr tx log builder msg fence first ->Ygci en t ev rec tail root stack ->~Yn9 pre t bs tx msg fence first ->YgfA en t bs.
Proof.
intros M E D B Ix Fields Marks End Entry Bad.
pose proof(proj1(proj1 Ix))as(hp&_&_&_&H&_&Hi&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 End))as(stop&_&_&_&P&Al&Max&_&_&_&_&_&Bs' &Ts' &_).
assert(He:Yn en hp)by(unfold Yn;rewrite<-(f_equal snd E:globals pre=globals en);exact H).
pose proof(Ygf7 en t ev rec tail root stack hp stop M He Hi P Entry)as Le.
destruct Entry as(entry&last&child&cr&cm&out&At&Run&Back&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low).
change(w2n hp<=scratchStart)in Hi.
assert(Change:exists a,w2n bs<=w2n a/\w2n a+8<=w2n hp/\memory last a<>memory entry a).
{ apply NNPP;intro No;apply Bad.
refine(Ygf9 pre t bs pl rows n bo arr tx log builder msg fence first hp stop Ix Fields Marks H P Al(conj Le Max) (eq_trans Bs'(eq_sym Bs)) (eq_trans Ts'(eq_sym Ts))D B _).
intros a A Hole;rewrite(f_equal fst Back:memory t=memory last),(f_equal fst E:memory pre=memory en),<-(Low a ltac:(lia)).
apply NNPP;intro N;apply No;exists a;auto. }
destruct Change as(a&A&Hole&Diff).
exists entry,last,child,cm,cr,out,a,hp.
refine(conj At(conj Run(conj Back(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Q _)))))))))).
split.
- intros(_&addr&Slot&Miss);apply Diff.
pose proof(Yd8i entry last child cm addr out(path_mapped _ _ _ _ M At)Ev Ptr Q Slot Miss Run)as Eq.
now rewrite(f_equal fst Eq:memory last=memory entry).
- refine(conj(eq_trans(Keys _(or_introl eq_refl))He)(conj Hi(conj A(conj Hole(conj Diff _))))).
rewrite(Keys _(or_intror(or_introl eq_refl))),<-(f_equal snd E:globals pre=globals en).
exact Bs.
Qed.
End Qbeg.
Module Qbeh.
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
Import QCT Qbdl Qbee Qbef QZ QT Qao QQ Qac QJ QN Qk5 Qbeg QbGu QbFw QbJ QG Qah QY Qbu Qfo Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgfC input ctxt s0 k op h en t bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh(Yax op))h -> (op=244 \/op=250) ->reached(Yh(Yax op))h Ybl en -> ~YgfA en t bs.
Proof.
intros D Site Op Path(entry&last&child&cm&cr&out&a&hp&At&Run&_&Active&Cur&Fr&Lo&Gap&Ptr&Q&_&Hp&Hi&Above&Below&Diff&Name).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeV input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yfcv input ctxt s0 k(Yax op)h entry child bs hp a D Site Kind Reach Active Fr Name Hp Hi Above Below)as Keep.
apply Diff.
assert(Link:Y8(memory entry)child 112=cm).
{ unfold Y8;unfold Yl in Ptr;rewrite Ptr;reflexivity. }
refine(YfaC entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbeh.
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
Import QbbM QT FrameIterationWork Qfo QQ Qbd QJ Qab QN.
Import Qbdl QhM QbN QZ Qac QbdX Q19 QbW Qar QY Qbdi Qbed Qbc0 Qbbq Qbbz Qly Qk5 Qqp Qbn Qaj Qbbv QaG.
Import QCT Qbdm Qep Qbdj BBCopy QjS.
Import Qbeg QSx QeY Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition switch_gap bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=let body:=Yh(Yax op)in YDv bs tx msg fence first h/\~YDv bs tx msg fence first t/\ ((op=244 \/op=250) ->exists value pre en mid,r=Some(panSem.Return value) /\ evaluate(Ydw body,h)=(None,pre) /\Yx pre=Yx en/\ reached body h Ybl en/\Ymv en/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj y=Yj mid/\YgXc bs tx msg fence first en/\ ~YDv bs tx msg fence first mid/\~YgcW pre mid bs tx msg fence first/\ exists ev rec tail root stack pm,Yl en ev 112=panSem.Word pm/\YgXS en ev pm/\ YaC en ev rec/\YaH pre ev rec tail/\ Ygci en mid ev rec tail root stack/\ Ygcl en mid ev rec tail/\YgcY en ev/\ ~Yn9 pre mid bs tx msg fence first/\YmL mid/\YgfA en mid bs).
Lemma YgfD(origin s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Yln origin ->Yj s=Yj origin ->Ye0 y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->(forall en,reached YR s Ybl en ->YZ en) ->Ygf5 bs pl rows n bo arr tx log buf address msg fence first lo s ->Yza s y(YgXj bs tx msg fence first y) ->Yza s y(switch_gap bs tx msg fence first y).
Proof.
intros M Meter Tick Post Arenas Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Old(conj Bad _));intro Op.
assert(Ready:forall pre result,evaluate(Ydw(Yh(Yax(w2n b))),h)=(result,pre) ->YaZ result ->YgXc bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)as(ev&rec&Fr&Sep&_&Stack&_&_&_&New&_).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct(Gap Op)as[(v&Ret&pre&en&mid&flag&Pre&Data&R&Call&Recipient&Args&Loss)| (exn&_& [(Early&Fail)|(pre&en&mid&Pre&_&_&_&_&_&Fail)])].
- destruct Loss as[Fail|(-> &Eq&Good&Lost)];[exact(False_rect _(Fail(Ready _ _ Pre Logic.I)))|].
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Pre Logic.I)as(ev&rec&Fr&Sep&Stack0&Stack&Slot&_&_&Prior&Log& (tail&root&stack&Chain&Nest& (hp&Hp&Tx&Msg&Hi&IxPre&OrderPre&Marks) &Start&Room) &Recover).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R))as Here.
pose proof(YeB pre en ev rec(eq_sym Data)Stack)as St.
assert(L:YpD en ev rec).
{ unfold YpD,Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact Log. }
pose proof(Ygc4 en mid ev rec(proj1(path_mapped _ _ _ _ M Here)) (Arenas en Here)Fr Sep St L Args Call)as Push.
assert(C:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(eq_sym(f_equal fst Data)) (proj2(proj2 Chain))))). }
pose proof(Ygcj en mid ev rec tail root stack C Nest(path_mapped _ _ _ _ M Here) (Arenas en Here)Fr Sep St L Push)as Entry.
exists v,pre,en,mid;refine(conj Ret(conj Pre(conj Data(conj R(conj Args(conj Call(conj Eq(conj Good(conj Lost(conj(fun Sw=>Lost(Recover mid Sw))_)))))))))).
assert(Ev:YF h ev).
{ change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm&Ptr&To).
assert(Pm:Yl en ev 112=panSem.Word pm).
{ unfold Yl in Slot,Ptr|- *;rewrite<-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v(proj1(YrF origin h Meter(eq_trans E Tick))) (eq_trans Run(f_equal(fun a=>(a,t))Ret))R)as Fits.
exists ev,rec,tail,root,stack,pm.
refine(conj Pm(conj To(conj St(conj Chain(conj Entry(conj Active(conj Fits _))))))).
assert(BadHeap:~Yn9 pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(Ygco pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep(proj1(proj1 Good)ev(proj1(proj1 St)))Pm To Active Fits Heap). }
split;[exact BadHeap|].
destruct(evaluate_invariants _ _ _ _ Pre)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Call)as(D1&_&B1&_).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qbj.reached_byte_order _ _ _ _ R). }
split.
+exact(Ygcp pre en mid ev rec tail root stack bs tx msg fence first hp(path_mapped _ _ _ _ M Here)Data D B Hp Tx Msg Hi Marks Entry BadHeap).
+exact(YgfB pre en mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec tail root stack(path_mapped _ _ _ _ M Here)Data D B IxPre OrderPre Marks(YMG y mid _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Post)Entry BadHeap).
- exfalso;exact(Fail(Ready _ _ Early eq_refl)).
- exfalso;exact(Fail(Ready _ _ Pre Logic.I)).
Qed.
Import Qbeh QG.
Definition remaining_launch bs tx msg fence first y op h t r:= (op=240 \/op=245 \/op=241 \/op=242) /\YgXj bs tx msg fence first y op h t r.
Lemma YgfE input ctxt s0 k(s y:S)bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YR s ->Yza s y(switch_gap bs tx msg fence first y) ->Yza s y(remaining_launch bs tx msg fence first y).
Proof.
intros D Iter(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad&Gap) &End).
assert(NotQuiet:~(w2n b=244 \/w2n b=250)).
{ intro Q.
destruct(Gap Q)as(v&pre&en&mid&_&_&_&R&_&_&_&_&_&_&ev&rec&tail&root&stack&pm&_&_&_&_&_&_&_&_&_&Change).
exact(YgfC input ctxt s0 k(w2n b)h en mid bs D(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path))Q R Change). }
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
split;[clear - Kind NotQuiet;lia|].
refine(conj Old(conj Bad _));intro Q;exact(False_rect _(NotQuiet Q)).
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
Import SourceSemantics Parameters.
Import QbeS QbeU Qbbu Qbbq Qbbt QmI QbeW QbeX Qbbz QyV QT QaF Qbj Qbo QFE QDc QRN QaM QQ Qbd Qac QJ Qab Qaj QN Qk5 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Gap.
Context(bs tx msg fence first:word 64).
Local Abbreviation L:=(YDv bs tx msg fence first).
Local Abbreviation Ready:=(YgXc bs tx msg fence first).
Definition YgfF(f:decl 64) (h t:S) (r:option(result 64)):Prop:=let body:=Yh f in let prefix:=before_mark Yb5 body in(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/ (exists pre,evaluate(prefix,h)=(None,pre) /\ (~Ready pre \/exists u target ev,caller_path Yb5 target u body h/\ Yx pre=Yx u/\Ready u/\Ygeh f h u t ev r)).
Lemma YgfG(start h t y:S)f r pl rows n bo arr log buf address lo: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->evaluate(Yh f,h)=(r,t) -> ((exists val,r=Some(panSem.Return val) /\Yj y=Yj t) \/ (exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(YwR,z)=(None,v) /\Yj y=Yj v)) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached(Yh f)h Ybl en ->YZ en) -> ~L t ->~L y ->YgfF f h t r.
Proof.
intros Kind M Run End Post Arena Lost Bad.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(YgeN h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Exec&Data&Path&At&Bind&Exit&_)].
{ left;exists ex;auto. }
right;exists pre;split;[exact Exec|].
destruct(classic(Ready pre))as[Ok|No];[right|now left].
pose proof(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YgXd bs tx msg fence first pre u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old&ev&rec&Fr&Gap&Stack).
exists u,target,ev;refine(conj Path(conj Data(conj(conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack)))))_))).
assert(No:~YwW ev rec u last).
{ intro W;apply Bad.
destruct End as[(v&_&Eq)|(ex&z&v&_&Z&Err&Catch&Fin)].
- exact(YgXQ start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack))) (YxD ev rec u last y W(YLd ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))Old).
- exact(Ygeg start y bs pl rows n bo arr tx log buf address msg fence first lo Post u last z v ev rec ex(YI _ _ _ _ Bind Mu)Stack W(eq_trans Z Exit)Err Catch Fin Old). }
enough(Ygeh f h u last ev r)as(en&mid&val&Eq&Reach&A&G&Gen&E&Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
exact(Ygek _ h u last ev rec M Fr Gap Stack No YCS YvP r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(Ygek _ h u last ev rec M Fr Gap Stack No YAd cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
End Gap.
Import Qbei Qbc0 Qfo FrameIterationWork QY.
Definition YgfH bs tx msg fence first y op h t r:=remaining_launch bs tx msg fence first y op h t r/\ ((op=241 \/op=242) ->YgfF bs tx msg fence first(Yax op)h t r).
Lemma YgfI(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR s Ybl en ->YZ en) -> ~YDv bs tx msg fence first y ->Yza s y(remaining_launch bs tx msg fence first y) ->Yza s y(YgfH bs tx msg fence first y).
Proof.
intros M Post Arena Bad(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run&Gap&End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Gap _)End))))))))).
intro Op.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as At.
refine(YgfG bs tx msg fence first start h t y(Yax(w2n b))r pl rows n bo arr log buf address lo _(path_mapped _ _ _ _ M At)Run End Post(fun en R=>Arena en(reached_trans _ _ _ _ _ _ At R)) (proj1(proj2(proj2 Gap)))Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qbej.
Module Qbek.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlz Qbdl QbWi Qbbq Qqq Qpp Q19 Qbdv QmI QbeE Qbdt QbWk Q7I QbcB Qbdu QPb Qbds QbYl Q8s QDp QbWT Qbdi Qro QcI Qas QyV QZ QT QbW Qan QaF FrameIterationWork Qao QbN Qbo QaG Qfo Qah Qzy QaE Qos Qbn Qml QQ Qbz Qac Qai QJ Qab QY QN QG Qay Qae QdJ Qar.
Import Qdf QbeB QbeL QbeF BBCopy QaM QbE.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgfJ(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh(Yax op)),h)=(r,pre) ->YaZ r ->exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaC s ev rec/\YaC pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfm s pre bs tx msg fence first/\ YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ YDv bs tx msg fence first pre/\ (YgM1 h pre ev/\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\YpD pre ev rec/\ (exists tail root stack,YaH pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\YkO bs pl rows n bo arr tx log buf msg fence first pre)) /\ (forall target u t rv,caller_path Yb5 target u(Yh(Yax op))h ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->Ygdt u ev) /\ (forall t,YgcW pre t bs tx msg fence first ->YDv bs tx msg fence first t).
Lemma YgfK input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->YDv bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first -> (forall h,Yj h=Yj x ->Yer h) ->YgfJ(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs Range d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkB(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkO bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygd3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygd2(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op Mh Eh H Arena Init Seed Target).
apply(Ygd0(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygcy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(Ygdp(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(YgcU(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgXD(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4D _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y6F pre bs pl rows n bo arr tx log buf address msg fence first lo L(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first.
exact(conj Tables(conj Journal(YgMC(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)))). }
split;[exact(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9m(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia. }
split.
{ intros target u t rv Path Run.
refine(YgeA op h t u ev rv target Op Mh Fr Eh _ _(Range h H)Run Watch Path _).
- change(Yae(Yj h)ev);rewrite H;exact Buf.
- change(YZ(Yj h));rewrite H;exact Arena.
- intros next;exact(Ygdm op h next u ev rec target Op(proj1 Mh)Fr Gap Sender). }
intro t.
exact(YgcX(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Ys3 x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbek.
Module Qbel.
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
Import Qbdl QbdX QbWg Q19 QHM QZ QT QbW Qao QbN QaG QQ Qbz QhM Qai Qjz QdC QJ QaV Qab Qaj QY QN Qdf QG Qk5 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgfL(pre en mid:S)ev rec tail root stack:mapped en ->YZ en ->Yx en=Yx pre ->YH ev ->w2n rec+104<=w2n ev ->YaC pre ev rec ->YaH pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YpD pre ev rec ->YgLv en ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Ygcg false en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(YeB pre en ev rec Data Stack)as St.
assert(L:YpD en ev rec).
{ unfold YpD,Yl;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(Ygch false en mid ev rec tail root stack C Nest M Arena Fr Sep St L(Ygc3 false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
Lemma YgfM input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->lower<=clock(snd(evaluate(Yh guestFn_frame_start,entry))) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->Ygcf false entry child cr msg ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->forall a,w2n cr<=w2n a ->YxF en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo(Rows&Order&_)R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(YaP _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
refine(Yfyi input ctxt s0 k lower en r last child msg D U P(reached_trans _ _ _ _ _ _ At R)Body ltac:(lia)_ Fr _ _ a ltac:(lia)_).
- change(YF(Yj en)child);now rewrite F.
- change(Yl(Yj en)child 112=panSem.Word msg);now rewrite F.
- destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&Tables&Journal&From&To&A&B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
+exact(Yef entry en _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)F) (f_equal memaddrs F)(f_equal be F)Tables).
+unfold Yl;rewrite(f_equal globals F:globals en=globals entry),(f_equal memory F:memory en=memory entry);auto.
- rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
End Qbel.
Module Qbem.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbB1 QiS Qjz QdC QG Qaf QJ SiteTracker QjX Qag QY QqD QT QN Qao.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QbBN QbAz Q1c QaG Qaa QcF Qys QdK Qnr QvY Qjf Qag.
Import lemmas.
Theorem YgfN input ctxt s0 k p q x args b ls rt ev floor addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->scratchStart<=w2n floor ->scratchStart<=w2n addr ->(w2n addr<=w2n floor \/w2n ev<=w2n addr) -> (forall site caller actual,reached prologue p site caller ->YN site(strlit "emit_transfer_log")actual ->Yhw caller ev floor) ->reached prologue p q x ->YN q(strlit "emit_transfer_log")args ->entry_call x(strlit "emit_transfer_log")args b ls rt ->Ypg addr x b ls.
Proof.
intros D start C Root Ev Fr Low Scratch Above Live At Here Enter.
pose proof(YJ _ _ C _ _ Root)as Cp.
refine(YfBO input ctxt s0 k prologue p q x args b ls rt addr D Root At Here(YJ _ _ Cp _ _ At)Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(YcN u t _ _ _ _ _ r Cu ProofBatch0084.Qnr.append_quiet Entry Run Flow)as(value& ->).
destruct(YfAw p u site xs Cp Visit Called)as(pr&caller&actual&locs&sh&Before&_&Call&E&Inner).
set(en:=set_locals locs(dec_clock caller))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:Yhw en ev floor)by exact(Live pr caller actual Before Call).
destruct(YfDo input ctxt s0 k en u site xs ev floor D C(reached_trans _ _ _ _ _ _ Root To)Fr Fresh Low Inner Called)as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
destruct(ProofBatch0084.Qnr.YfRT p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Visit))as Key.
destruct(Ydv u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.QbBN.decl eq_refl eq_refl)as(w& -> &Read&Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(Ydv u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.QbBN.decl eq_refl eq_refl)as(log&_&_&Log).
apply(YcNF(set_locals als(dec_clock u))t ev log l data(n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity)Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.
Import Qab QbM.
Import QaU QiS SiteTracker.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6X Q3c Q1c QzE QdC Qjf Qao Qaa QG Qaf QJ Qaq QY Qjz QaG QN QT.
  Theorem paid_prologue_band input ctxt s0 k p z outcome child floor a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->Yhw p child floor ->scratchStart<=w2n floor ->w2n floor<w2n child ->scratchStart<=w2n a -> (w2n a<=w2n floor \/w2n child<=w2n a) ->evaluate(prologue,p) = (outcome,z) ->Yah outcome ->lower<=clock z -> (forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yah r ->lower<=clock y ->forall w, (w=a \/w2n floor<w2n w) ->memory y w=memory x w) -> (forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yah r ->lower<=clock y ->memory y a=memory x a) ->memory z a=memory p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->YN site(strlit "emit_transfer_log")args ->Yhw x child floor).
{ intros site x args At Call.
apply(Yuy p x child floor Record Fresh).
intros w Later.
refine(YYX input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(YfEG p z a lower outcome(YJ _ _ Code _ _ Root)Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold YHv,YbNE in Writer.
cbn[existsb]in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as[W| [W| [W|W]]];try discriminate W;apply bool_decide_spec in W;subst f.
- exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
- exact(YgfN input ctxt s0 k p site x args b ls rt child floor a D Code Root Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
- exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.
End Qbem.
Module Qben.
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
Import Qbdl Q19 QbWc QbdT Qbdi QZ QT Qd5 Qub Qhw Qaa Qao QaG Qah QaP QbJ QbF2 QQ Qac QJ Qab QY QN QG QbFq Qk2 Qio Qk5 Qa6 Qbel Qbem QiS Qai QdC Qjz QbBj QjX Qag Qcf QfZ QbBq Ql2 Qaf QaU QbM Qbdm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YgfO input ctxt s0 k lower(s t:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl s child 112=panSem.Word msg ->Ygcf false s child cr msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ (forall a,YOJ child cr a ->memory t a=memory s a) /\ (forall i,i=72 \/i=80 ->Yl t cr i=Yl s cr i) /\ Yl t child 112=Yl s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->YfGB child a ->forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya8 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YJ _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yo by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(Yhw(Yj en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(YgfM input ctxt s0 k lower s en cr child msg D U P R ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YJ _ _ Ce _ _ AtY).
assert(Target:b=YhR)by(rewrite(Qcf.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfGR input ctxt s0 k site y args ls rt child a o v D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y37 a Above)Eval Good). }
assert(Watch:forall a,YOJ child cr a ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a/\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i&I& ->)|Hi];[rewrite Yo by lia|];lia. }
refine(Y2U s t child cr a out M Em Ev Cur Fr Gap _(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(Ydz6 child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YUS;[exact(Ydz6 child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Yfa1 s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(Y2U s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yo in Eq by lia;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
+apply Protect;[rewrite Yo by lia;lia|rewrite Yo by lia;lia|].
left;left;left;rewrite Yo by lia;lia.
- refine(proj2(Y2U s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
+apply Protect;[rewrite Yo by lia;lia|rewrite Yo by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
Theorem YgfP input ctxt s0 k lower(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->reached QG.entry_call(set_clock k s0)Ybl s ->YH ev ->w2n rec+104<=w2n ev ->YpD s ev rec ->Ygcg false s t ev rec tail root stack ->Ygcl s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log(entry&final&child&cr&msg&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&Args&_&_&_&_&Tag&Chain&Nest&Up&Output&_).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(YgfO input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia) (reached_trans _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E&C&Keep&Extra&Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YOJ child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yo in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(Yqt entry t child cr _ _(proj2(proj2 Chain)) (proj1(YqG _ _ _ _ _ Nest))Same).
- split.
+refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt child);lia);lia.
+split.
*refine(YgcV s entry t ev rec Up _).
apply(Ygbv entry t ev rec rec Fr0 Sep(N.le_refl _) (YUn _ _ _ _ Up Log)).
intros a H _;apply High;lia.
*split;[unfold Yl;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i&I& ->)|(i&I& ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt child);lia);lia.
+rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yl;rewrite !High by(rewrite Yo by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End Qben.
Module Qbeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbWg QbWi QbWh Qbc0 Qbbq Q3q Qbej Qbek Qbbz Qbei Qbdi QyV QT Qbo QaG Qfo QaM QQ Qbd Qac QJ Qab Qaj QY QN Qk5.
Import Q19 Qben Qbel Qbdm Qbdl Qai Qar FrameIterationWork QG QaV QbN QZ.
Import QbeF Qbdj.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YgfQ bs tx msg fence first y op(h t:S)r:Prop:=let body:=Yh(Yax op)in remaining_launch bs tx msg fence first y op h t r/\ ((op=241 \/op=242) ->exists pre u target ev en mid value,evaluate(before_mark Yb5 body,h)=(None,pre) /\ caller_path Yb5 target u body h/\Yx pre=Yx u/\ YgXc bs tx msg fence first u/\r=Some(panSem.Return value) /\ reached body h Ybl en/\YF en ev/\Yx en=Yx u/\ evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj t=Yj mid/\Yj y=Yj mid/\ YFD u en/\(Ygdt u ev ->YgcY en ev) /\YgLv en/\ (exists rec tail root stack,YaH pre ev rec tail/\ Ygcg false en mid ev rec tail root stack/\Ygcl en mid ev rec tail) /\ ~YgcW pre mid bs tx msg fence first).
Lemma YgfR input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YR s ->lower<=clock(snd(evaluate(YR,s))) -> (forall en,reached YR s Ybl en ->YZ en) ->mapped s ->YgfJ bs pl rows n bo arr tx log buf address msg fence first lo s ->Yza s y(YgfH bs tx msg fence first y) ->Yza s y(YgfQ bs tx msg fence first y).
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
assert(Y:Yj y=Yj mid).
{ destruct End as[(v&_&F)|(ex&z&v&Err&_)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:YgLv en).
{ refine(YgM0 _ _ _ _ _ _ Exec Reach Data(eq_trans Eq(eq_sym Data))Addresses _).
refine(YgM3 h pre u ev(Yax(w2n b))target _(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))Fr _ Origin Input).
+destruct Op as[->| ->];[now left|now right].
+change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:Yx en=Yx pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:YF en ev).
{ unfold YF;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold YF in Act,A;rewrite A in Act;injection Act as<-.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(YgfL pre en mid ev rec tail root stack(path_mapped _ _ _ _ M R) (Arenas en R)Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(YaP _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(YgfP input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)Gen(reached_trans _ _ _ _ _ _ Iter R)Fr Sep _ Opened).
unfold YpD,Yl;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj1(proj2(proj2 Rest))).
exact(YgXB bs tx msg fence first mid t Out(Recover mid Sw)).
Qed.
End Qbeo.
Module Qbep.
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
Import QnC Qbdm Qbdl Qbbq Qbdj QbWk QFa QbdT Qbdi QZ Qaa Qao QbN Qaj QN QCT QbWg QPb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YgfS(pre en t:S)ev rec tail bs pl rows n bo arr tx log buf msg fence first:Yx pre=Yx en ->YaH pre ev rec tail ->YkO bs pl rows n bo arr tx log buf msg fence first pre ->YgLv en ->Ygcl en t ev rec tail ->YgcY en ev ->Yn9 pre t bs tx msg fence first ->YgcW pre t bs tx msg fence first.
Proof.
intros Data Chain Tables(bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &builder&anchor&fence' &first' &sender&recipient&Index&Journal&From&To&_&Key) (child&cr&cm&Now&Tag&Up&Slot&Args&Low&High&Out)Fits(Pres&Msg&Marks).
destruct(proj1(proj1(proj1 Tables)))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
destruct(proj1 Index)as(hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Other&_).
rewrite(f_equal snd Data:globals pre=globals en),Other in Bs;injection Bs as ->.
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YBT,YpI,record_words,Yl.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj(proj2(Args sender recipient From To))(conj Key(or_intror _)))).
rewrite Yo by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End Qbep.
Module Qbeq.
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
Import QCT QbWg QJL Qez QZ QT Qag Qaa Quh Qa7 Qm2 QQ QJ Qaj Qpz Qnl QN Qdf Qk5 Qae Qbs Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YgfT(pre en entry:S)cm bs pl rows n bo arr tx log builder msg fence first:mapped en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybl en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YgLv en ->Ybu pre bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Yn9 pre entry bs tx msg fence first/\ Ybu entry bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\ exists sender recipient,Yl entry cm 16=panSem.Word sender/\Yl entry cm 32=panSem.Word recipient/\ YcG bs sender/\YcG bs recipient.
Proof.
intros M E D B Reach Keys Low Args(bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &builder' &anchor&fence' &first' &sender&recipient&Index&_&From&To&A&C) (R&Ix&Fld&Links)J.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
destruct(proj1 Index)as(hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Other&_).
rewrite<-(f_equal snd E:globals en=globals pre),Other in Bs;injection Bs as ->.
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I;rewrite(Keys _ I);now rewrite(f_equal snd E:globals en=globals pre). }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a).
{ intros a H;rewrite(Low a ltac:(lia));now rewrite(f_equal fst E:memory en=memory pre). }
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
- split;[exact Tables|split].
+assert(Q:keeps_key(strlit "journal")Ydx Ybl=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 M)Q Reach)), (f_equal snd E:globals en=globals pre);exact J.
+destruct(Args sender recipient From To)as(Snd&Rec).
exists sender,recipient;auto.
Qed.
End Qbeq.
Module Qber.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBJ Qdw QCT QbZN QbZC QHM QEj Qf7 Qez QZ QT Qag Qaw QcF Qaa Qao Qbj QaW QaG Qah Qa7 Qm2 QaE QwL Qcg Qbg QaU QQ QbM Qa9 Qac Qai Qbm Qdh QdK QdC Qyt Qaf Qaq QsE QJ QY QN Qat Qdf QG Qay Qby Qa0.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem YgfU input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log builder anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient ->YcG bs sender ->YcG bs recipient ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ybu t bs pl rows n bo arr tx log builder anchor fence first/\ Yn9 en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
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
destruct(YFw input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YzB start st M(Yac _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlI;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QHM.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y2n en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycn en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yef en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Move Whole Run)).
destruct(YgSw input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables&Cov).
split;[exact Tables|].
split.
- intros owns R.
pose proof(YtW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
exact(proj1(proj2(YEN en m t block tx anchor fence first Pre Cov)owns R)).
- split.
+intros i I.
assert(Cell:YC anchor 176(anchor+n2w i)%w).
{ unfold YC;rewrite Yo by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold Yl;rewrite<-(f_equal fst Same:memory m=memory en).
exact(proj2(YgSa input ctxt s0 k m t v lower _ block pl rows n bo arr tx j builder anchor fence first sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Cell)).
+destruct Tables as(_&_&_&Fields).
split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
Qed.
End Qber.
Module QEk.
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
Import QCT QbWg QJL QZ QT QQ QJ Qaj Qpz QN Qdf Qk5 Qbs Qa0 Qac Qah Qas Qbeq Qber Qb3 Qao QaU Qai QdC Qab Qaq QY QG QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Definition Yys(x:S):Prop:=Tables x/\Heap x.
Lemma YQW(x y:S):Yj y=Yj x ->Yys x ->Yys y.
Proof.
intros E(Tx&R&K&Links).
pose proof(Yef x y _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)Tx)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(Ya4 x y _ _ _ _ _ E owns(R owns Init)).
- split.
+intros i I;unfold Yl;rewrite(f_equal memory E:memory y=memory x);exact(K i I).
+destruct Ty as(_&_&_&Fields);split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
Qed.
Lemma YgfV input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybl en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YgLv en ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yj p=Yj entry ->lower<=clock(snd(evaluate(prologue,p))) ->Yys p/\ forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Yys t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YgfT pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YQW entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(YgfU input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)A C site s args body ls rt Reach Here Enter outcome t Run Good)as(Tt&Rt&Kt&Lt).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
End Prologue.
End QEk.
Module Qbes.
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
Import QCT QbWg QT Quh QQ QJ QN Qdf Qae Qa0 Qac Qas Qbeq Qao Qab QG QaG QEk QbXC QbXE QiS Qa2 QxJ Qbs Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YgfW(x y:S)hp stop:Ready x ->table_heap_frame x y hp stop ->Ready y.
Proof.
intros((R&Ix&Fld&Links) &Own&K&_)Frame.
pose proof(Ysm x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop R Ix Fld Links Frame)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(Yt7 x y _ _ _ _ _ _ _ _(Own owns Init)Frame).
- split.
+intros i I;rewrite<-(K i I).
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&Size&High&_).
destruct Frame as[H _ _ _ _ _ _ _ W].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply W;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Ty as(_&_&_&Fields);split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
Qed.
Lemma YgfX input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhw x child floor ->Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMv x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YgfW x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbN _ _(YbK(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbN _ _(YbK(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(Y1q input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yo by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End Qbes.
Module Qbet.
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
Import QCT QbWg QT Qag QQ QJ QN Qdf Qae Qas Qbeq Qao QaU QdC Qab QaG QEk QiS Qbs Qaa QdZ Qhy Qk2 QfN QbAj QAb Qbes QbJ Qf6 Qck QbK Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YgfY(x y:S)ev rec:Ready x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yd8j ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,Ye9 ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
refine(YgfW pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R _).
constructor;first[assumption|idtac].
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgfZ(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Ready z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVu _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YQW pre bs pl rows n bo arr tx log builder msg fence first z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yie handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(Yiq z(strlit "evm_empty")).
refine(YtR _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YMF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YQW pre bs pl rows n bo arr tx log builder msg fence first u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(YgfY st u ev rec(YQW pre bs pl rows n bo arr tx log builder msg fence first z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YQW pre bs pl rows n bo arr tx log builder msg fence first last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLn _ _ _ _ R Tail)as(G&W).
refine(YgfY before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qbet.
Module Qbeu.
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
Import QCT QbWg QT Qag QQ QJ Qaj QN Qdf Qae Qac Qah Qas Qbeq Qao QaU QdC Qab Qaq QY QG QaG QEk QiS Qbs Qbes QfX QzE QbBu Qjz Q1c QjX Qjf Qaf QcF QdK Qcf QbD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygfa:Yeh YHv prologue=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygfb(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ready x ->Ready y.
Proof.
intros E D B Init.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(YgfW pre bs pl rows n bo arr tx log builder msg fence first x y hp hp Init _).
constructor;first[assumption|unfold Yn;rewrite G;exact Ptr|exact(conj(N.le_refl _)Lim)|now rewrite G|intros;now rewrite(f_equal fst E:memory y=memory x)].
Qed.
Lemma Ygfc input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->Yhw p child floor -> (forall w,w2n floor<w2n w ->YxF p w) ->Ready p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ready t) -> (forall site args,YN site(strlit "run_precompile")args ->YcR prologue p Ready site(strlit "run_precompile")args) ->Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygfa as Check.
refine(Yvj prologue p Ready Ygfb YHv _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y53 f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhw x child floor).
{ apply(Yuy p x child floor Fr Fresh).
intros w Later.
refine(YYX input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcN x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YgfX pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F(YQW pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl Prev)Body).
Qed.
End Prologue.
End Qbeu.
Module Qbev.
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
Import QCT QbWg QT QJ QN Qdf Qae Qa0 Qas Qbeq Qb3 Qao Qab QEk QiS Qbs Qaa Qad Qbl Qaki QeG Qlb QaT Qkh QdJ QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygfd(x y:S)hp stop:Ready x ->Yn x hp ->Yn y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Ready y.
Proof.
intros(((h&old&fresh&warm&L) &Ix&Fld&Links) &Own&K&_)H P Al Span BG TG D B Keep.
pose proof L as(Ptr&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(C:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a A;exact(Keep a(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A) (Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)). }
assert(Cold:forall a,YiJ bs tx msg(old++fresh)a ->memory y a=memory x a).
{ intros a A;apply C;exact(YdeW bs tx msg old fresh warm a A). }
pose proof(YdeU x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm)as Field.
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
assert(Post:forall spec,List.In spec tx_rows ->Ygy y tx spec).
{ intros spec I.
destruct(Links spec I)as(q&row&Q&Slot&Row).
unfold Yn in Q;rewrite H in Q;injection Q as<-.
destruct(Ybq x tx _ _ spec Tx I)as(_&item&_&_& ((Dom&_) &_)).
destruct(Field false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B Cold)as((_&Slt) &R).
exists stop,row;auto. }
split.
- split.
+exists stop,old,fresh,warm;exact(YrX x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C).
+split.
*destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Field false(Build_record_table 8 20 24 32)a L(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(proj1 Span)D B Cold)as(As&Ar).
destruct(Field true _ b L Bin ltac:(change(72+8<=80);lia)Sb Rb(proj1 Span)D B Cold)as(Bs&Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))].
*split;[|exact Post].
apply(Yih x y tx Fld);intros spec I;pose proof(Fit spec I).
apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split.
+intros owns R;exact(Y1P x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C owns(Own owns R)).
+split;[|split;apply Post;cbn[tx_rows List.In];tauto].
intros i I;rewrite<-(K i I);apply Keep;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
End Prologue.
End Qbev.
Module Qbew.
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
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import QaG Qab QY.
Import QbFx Q8B QaP QfZ QrX QaU Qaq Qf2 QMf Qaf Qae Qcf.
Import QbG1 Qan Qko QL6 QbG5 QMW.
Local Opaque evaluate.
Import Qvk Qag QbG6.
Import QbGA Qbg QnX QaW QbGB QbGF QZj Qcs QbGI QbGJ QbA QbGO QbGP QbGV QbGY Qwc QbGc QMG QbGj QbBa QbGq QIB QbGs QbGr QbGC QbGm.
Import QbGu Qdw QdC QsE.
  Theorem Ygfe input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue s ->reached prologue s YhR head ->YF head child ->YH child ->FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(YhR,head)=(r,t) ->Yah r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Name Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGB.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Qdw.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yea _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yfah input ctxt s0 k st D InitAt)as(base&Bs&Front&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YHZ head(w2n a)).
{ refine(YfaV _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YJ _ _ C _ _ Root)as Code.
refine(YfEL head t r(Yja a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(YfaD head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qcf.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qcf.bodyof name=Qf2.bodyof name)by(unfold Qcf.bodyof,Qf2.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yn z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeOi handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHZ handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YNT p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOg input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf2.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaI head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YhR)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRg input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfaW head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YFa head h x pad)by exact RG.
assert(B:Qf2.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfaT head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yft(Qf2.bodyof b2R)handler a).
{ refine(Yfb3 head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof b2R,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(YfbA name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
destruct(YeOq input ctxt s0 k st _ head D InitAt ToHead)as(ws&digitBase&Ws&Bs' &Fit).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as<-.
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(Qf2.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0086.QbGu.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfbN YfbR kzg_in head actual als art child a(proj1 kzg_check)YfbS M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yfbl head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfbx head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOk input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfc9 head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfcR head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFA input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head) (call_child p head _ actual _ als art Called Enter))VisitZ).
- destruct(Yfcs input ctxt s0 k st D InitAt)as(headerBase&Bs' &hdr&Header&Limit).
rewrite Bs in Bs';injection Bs' as<-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yai _ _(YHI _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfcm head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YlA;lia. }
assert(Full:Yft(Qf2.bodyof name)handler a).
{ refine(Yfb8 head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhE _ handler _ Code Full(Qf2.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qbew.
Module Qbex.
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
Import QCT QbWg QT Qag QQ QJ QN Qdf Qah Qas Qbeq Qao QdC Qab Qaq QY QG QaG QEk QiS Qbs Qbes Qjz QjX Qjf Qaf QcF Qcf QbD Qbev Qbew QVs QfZ Qcj Qch Qaw Qg0 Qdh Qyo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygff input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->forall site args,YN site(strlit "run_precompile")args ->YcR prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhR)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(Y0e x y(strlit "run_precompile")args YhR ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgH en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yac _ _ _ D)as Base.
assert(Pure:Yg5 YhR=true)by(vm_compute;reflexivity).
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base) (YhR,en)Hit Pure _ _ Run(Y1y r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Ygfd pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yap _ _(proj1 block_pointer_after_init)(YhR,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yap _ _(proj1 message_transaction_pointer)(YhR,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(Ygfe input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End Qbex.
Module Qbey.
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
Import QCT QbWg QT QQ QJ Qaj QN Qdf Qk5 Qac Qah Qas Qbeq Qao Qai Qab QY QG Qbj QaG QEk QiS Qbs Qaa Qbes QbJ Qbet Qbeu Qbex Qbdl Qbel QaV Qjf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Yn9 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yys pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygfg input ctxt s0 k lower(en t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl en ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybl,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YgLv en ->Ygcg false en t ev rec tail root stack ->memaddrs t=memaddrs en ->be t=be en ->Ready t.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&_&_&_&_&_&_&_&_&_&Keys&Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeV input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
apply(Ygfb pre bs pl rows n bo arr tx log builder msg fence first final t End(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(YgfZ pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(YgfV pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Ygfc pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move(Ygff pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(Yhw(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YgfM input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
End Qbey.
Module Qbez.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbWg QbWi QbWh Qbc0 Qbbq Qbej Qbek Qbbz Qbei Qbdi QT QaG QaM QQ Qbd Qac QJ Qab QY QN.
Import Q19 Qben Qbel Qbdm Qbdl Qai FrameIterationWork QG QaV.
Import Qbeo Qbep QCT QPb Qbey Qas Qah Qbj.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition Ygfh bs tx msg fence first y op(h t:S)r:Prop:= (op=240 \/op=245) /\YgXj bs tx msg fence first y op h t r.
Lemma Ygfi input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YR s ->lower<=clock(snd(evaluate(YR,s))) ->YgfJ bs pl rows n bo arr tx log buf address msg fence first lo s ->Yza s y(YgfQ bs tx msg fence first y) ->Yza s y(Ygfh bs tx msg fence first y).
Proof.
intros D start U P Iter Time Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(proj2 Rest))End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre&u&target&ev&en&mid&value&Exec&Origin&Data&Ready&Ret&Reach&Act&Eq&Gen&Out&Y&Addresses&Output&Rows&Switch&Bad).
destruct Switch as(rec&tail&root&stack&Chain&Entry&Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)as(e&c&_&_&_&Stack&_&_&_&_& (_&Indexed&Journal&Low) &_& (l&a&j&_&_&hp&_&_&_&_&Tables) &Bound&_).
assert(Same:e=ev).
{ assert(A:YF pre e)by exact(proj1(proj1 Stack)).
unfold YF in A;rewrite(proj1 Chain)in A;now injection A. }
subst e;rewrite Ret in Run.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre).
{ rewrite Dp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(proj2(Ygfg pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k lower en mid ev rec tail root stack D U P(reached_trans _ _ _ _ _ _ Iter R) (eq_trans Eq(eq_sym Data))De Be(N.le_trans _ _ _ Time(YaP _ _ _ _ R))Low Indexed Journal Rows Entry Dt Bt))as Heap.
apply Bad.
exact(YgfS pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first(eq_trans Data(eq_sym Eq))Chain Tables Rows Active(Output(Bound target u t value Origin Run))Heap).
Qed.
End Qbez.
Module Qbf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbWg QbWi QbWh Qbc0 Qbbq Qbej Qbek Qbbz Qbei Qbdi QT QaM QQ Qbd Qac QJ Qab QN.
Import Q19 Qben Qbel Qbdm Qbdl FrameIterationWork.
Import Qbeo Qbep QCT QPb Qbey Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import Qbez QXM.
Definition Ygfj bs tx msg fence first op(h t:S)r:Prop:=YDv bs tx msg fence first h/\~YDv bs tx msg fence first t/\ ((op=240/\creation_trace h t false r) \/ (op=245/\creation_trace h t true r)).
Lemma Ygfk(s y:S)bs tx msg fence first:mapped s ->Yza s y(Ygfh bs tx msg fence first y) ->Yza s y(Ygfj bs tx msg fence first).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Op&Good&Bad&_) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
refine(conj Good(conj Bad _)).
destruct Op as[Op|Op];rewrite Op in Run.
- left;exact(conj Op(YRy h t false r Mh Flow Run)).
- right;exact(conj Op(YRy h t true r Mh Flow Run)).
Qed.
End Qbf0.
Module Qbf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbWg QbWi QbWh Qbc0 Qbbq Qbej Qbek Qbbz Qbei Qbdi QT QaM Qbd QJ Qab Qaj QN.
Import Q19 Qben Qbel Qbdm Qbdl FrameIterationWork QG.
Import Qbeo Qbep QCT QPb Qbey Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import Qbez QXM.
Import QbeR Qbf0 QB4 Q49 QbT Qky QaM QaF FrameIterationWork.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition Ygfl(s h t:S)second r:Prop:=exists pre u ls rt mid,evaluate(creation_prefix second,h)=(None,pre) /\Yx pre=Yx u/\ caller_path YjF(YDn second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt/\ reached(creation_body second)h YbU(set_locals ls(dec_clock u)) /\ Y3p u(set_locals ls(dec_clock u))mid t r/\ YgeK bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.
Definition Ygfm(s:S)op(h t:S)r:Prop:=YDv bs tx msg fence first h/\~YDv bs tx msg fence first t/\ ((op=240/\Ygfl s h t false r) \/ (op=245/\Ygfl s h t true r)).
Lemma Ygfn(s y:S):creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->Yza s y(Ygfj bs tx msg fence first) ->Yza s y(Ygfm s).
Proof.
intros Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached Yz(Ybj(YaX s)pc)(creation_body second)h ->creation_trace h t second r ->Ygfl s h t second r).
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
End Qbf1.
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
Import QW6 Qbc5 QB4 QXM QbeR Qbf1 Qbc0 Qbbq QRA Qky QbK QaG Q49 QaM QQ Qbd Qac QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(YgeK bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YDv bs tx msg fence first).
Definition Ygfo(s h t:S)second r:Prop:=exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in evaluate(creation_prefix second,h)=(None,pre) /\Yj pre=Yj en/\ caller_path YjF(YDn second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt/\ reached(creation_body second)h YbU en/\Y3p u en mid t r/\ Ready s h pre second/\evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ev,YF pre ev ->YgYB en mid ev bs o).
Lemma Ygfp(s h t:S)second r:mapped h ->~Launch t ->Ygfl bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Ygfo s h t second r.
Proof.
intros M Bad(pre&u&ls&rt&mid&Exec&_&Path&Entry&Site&Out&Setup).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yj pre=Yj en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YgXB bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY6 en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- exfalso;apply Bad;exact(YgXB _ _ _ _ _ en t(eq_trans(Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgYC en mid ev msg bs o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
Definition Ygfq(s:S)op(h t:S)r:Prop:=Launch h/\~Launch t/\ ((op=240/\Ygfo s h t false r) \/ (op=245/\Ygfo s h t true r)).
Lemma Ygfr(s y:S):mapped s ->Yza s y(Ygfm bs pl rows n bo arr tx log buf address msg fence first lo s) ->Yza s y(Ygfq s).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
destruct Cases as[(Op&Trace)|(Op&Trace)].
- left;exact(conj Op(Ygfp s h t false r Mh Bad Trace)).
- right;exact(conj Op(Ygfp s h t true r Mh Bad Trace)).
Qed.
End Loss.
End Qbf2.
Module Qbf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbw QW6 QT QU Qky Qav Qb9 QaO QaM Qbd QJ QN Qhf QbS4.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Fixpoint preserves_to(mark:prog 64->bool)k p:bool:=if mark p then true else match p with|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) &&preserves_to mark k q|Seq a b=>framed k a&&preserves_to mark k b|_=>false end.
Lemma path_local mark target(t:S)p s k:caller_path mark target t p s ->preserves_to mark k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First&Rest);rewrite(IH Rest).
- exact(unshadowed[k]name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
- exact(Ybf k a First st mid None Step Logic.I).
- exact(unshadowed[k]name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
Qed.
Definition Ygfs:=Eval vm_compute in grow_bad gc_m2[]20.
Definition Ygft f:=negb(YdB Ygfs f).
Lemma Ygfu:forallb(YaF gc_m2 Ygft)(functions guestAst)=true/\ checked_spine gc_m2 Ygft after_sender=true/\gc_m2 gc_t2=true/\ preserves_to gc_m2(strlit "sender_address")after_sender=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygfv(x z t:S)ls rt val addr:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in code post=Yi ->reached after_sender post gc_t2 t ->Ya t(strlit "sender_address")addr.
Proof.
intros C(vs&Args&Look&_)Key post Cp To.
destruct Ygfu as(Closed&Spine&Mark&Prefix).
pose proof(YWj _ _ Closed _ Spine post t _ Cp To Mark)as Path.
pose proof(path_local _ _ _ _ _ _ Path Prefix)as Keep.
unfold Ya;rewrite Keep;unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(m& -> &L&_).
unfold Ya in Key;cbn[set_locals locals]in Key;rewrite L in Key;injection Key as ->.
cbn[sender_args extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "sender_address"))eqn:W in Args;[injection Args as ->;exact W|discriminate Args].
Qed.
End Qbf3.
Module Qy3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFV QW6 QGM QT QU Qky QaG QCS QQ QfP Qbd QJ Qab Qbk QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition Y14:prog 64:=panLang.Call(Some(None,None))(strlit "increment_nonce")sender_args.
Definition nonce_tail(hit:bool):=if hit then match gc_col with Seq _ q=>q|_=>panLang.Skip end else match Yc4 with Dec _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YOI(hit:bool):=Seq Y14(nonce_tail hit).
Lemma Ygfw(s t:S):evaluate(gc_col,s)<>(None,t).
Proof.
intro E.
change(evaluate(YOI true,s)=(None,t))in E.
do 4(lazymatch type of E with evaluate(?p,?u)=_=>let a:=fresh in let b:=fresh in destruct(seq_split _ _ _ _ _ E)as[(a&_&b)|(Bad&_)];[clear E;rename b into E|contradiction]end).
lazymatch type of E with evaluate(_,?u)=_=>change(evaluate(panLang.Return(panLang.Const(n2w 0)),u)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma Ygfx(s t:S)r: ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(gc_t2,s)=(r,t) -> (reached gc_t2 s(YOI true)s/\evaluate(YOI true,s)=(r,t)) \/ (reached gc_t2 s Yc4 s/\evaluate(Yc4,s)=(r,t)).
Proof.
intros F E;rewrite(proj2 gc_cut2)in E|-*.
destruct(seq_split _ _ _ _ _ E)as[(m&Guard&Tail)|(_&Guard)].
- pose proof(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)Yc4)s)(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(Ygfw s m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-.
right;exact(conj R Tail).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]eqn:C in Guard;try solve[destruct F as[(v& ->)|(v& ->)];discriminate Guard].
destruct(negb _)eqn:B in Guard;[|rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;destruct F as[(v& ->)|(v& ->)];discriminate Guard].
left;split;[|exact Guard].
pose proof(branch_run gc_c2 gc_col panLang.Skip s w C)as Step;rewrite B in Step.
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)Yc4)s)(seq_left_run _ _ _))Step).
Qed.
Lemma nonce_route(s t:S)ev r:mapped s ->YF s ev -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(gc_t2,s)=(r,t) ->exists hit u last,reached gc_t2 s(YOI hit)u/\gas_step s u ev/\Y1F s u/\ evaluate(YOI hit,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M A F E.
destruct(Ygfx _ _ _ F E)as[(Site&Done)|(Site&Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj Done eq_refl))));repeat split;intros;reflexivity. }
set(slot:=match Yc4 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match Yc4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YOI false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YOI false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s(Seq store(YOI false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:YgZ3 ev store)by(apply YgZ6;vm_compute;reflexivity).
assert(L:Y1F s x).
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
Lemma Ygfy(u last:S)hit addr o:mapped u ->Ya u(strlit "sender_address")addr -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YOI hit,u)=(o,last) ->exists en fin rv after,reached(YOI hit)u(Yh guestFn_increment_nonce)en/\ Yj en=Yj u/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\locals after=locals u/\ reached(YOI hit)u(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,last).
Proof.
intros Mu Key Flow Run;unfold YOI in Run.
destruct(seq_split _ _ _ _ _ Run)as[(after&Call&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold Y14 in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(Yj1(Y14,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Ydi u after None _ _ Call)as(pc&l&sh&rv&fin& (vs&Args&Lookup&Tick) &Body&Out&Loc).
assert(Enter:QJ.entry_call u(strlit "increment_nonce")sender_args pc l sh)by(exists vs;auto).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mu),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin,rv,after end.
refine(conj _(conj eq_refl(conj eq_refl(conj Body(conj Out(conj Loc(conj _ Tail))))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter].
- eapply reached_child;[apply reached_root|apply seq_right_run;exact Call].
Qed.
End Qy3.
Module Qbf4.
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
Import Qbf3 Qbco QbcS QFV QW6 Qy3 Q7I QFa Qas QZ QT QU Qao Qm2 QaE QQ Qac QJ Qab QY QaQ QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygfz(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\YcG bs addr/\ Live ev rec(ev+n2w 112)%w en/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl en ev i=Yl post ev i) /\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem Ygg0(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->YcG bs addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgZz s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->Ygfz post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(Ygfv x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Ygfy u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YSO p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj Key(conj Le(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qbf4.
Module Qbf5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCT QbZM QbZA Q7I QDp Qro Qas QT QEd QU QaF Qaa Qzm Qm2 QaE QQ Qa9 QJ QN Qat Qdf QG Qa0.
Import Qao QbW Qkl QEK Qa2 ProtectedGlobal.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Example commit_keys:forallb(fun key=>call_global_check key(preserves_key key 14) (Yh guestFn_modify_state_commit))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_commit input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->YcG bs addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ YaC t ev rec/\ Yn9 u t bs tx msg fence first/\ (forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After(ws&item&L&_&_&_&_&_&_&Seed)Fr Gap M Arg Key(((_&Stack&_) & ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_)Run.
pose proof(Rows L Seed)as At.
destruct(Y6F u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
destruct At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Yk2 input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Range:Yos tx addr).
{ destruct Key as[Low|Hi];[left;lia|now right]. }
destruct(YgSX u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Range Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgSu u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Range Run)as Cov.
refine(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(YKQ u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(YbN key _(YbK key 14)_(Check key I)u t _(proj1 M)Run).
- destruct(Yfq u ev rec Stack)as(sp&_&Low&Cap').
intros q BoundQ;apply High;lia. }
split.
- intros owns R;exact(proj1(proj2 Cov owns R)).
- split.
+intros i I;apply Message;unfold YC;rewrite Yo by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+split;apply NewLinks;cbn[Qa0.tx_rows List.In];tauto.
Qed.
End Loss.
End Qbf5.
Module Qbf6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QT QU QaM QaWV QQ Qac QeR Qab QJ Qbk Qae Qbs Qak QaA Qcs Qad QN QajA.
Import Parameters.
Import QTy QaO.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Y8v:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YBt _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YDA a base[Word(x+y)%w](memaddrs s)(memory s)m).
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
destruct(YBt _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YDA a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.
Local Opaque evaluate Yi.
Theorem Ygg1 {F}(s t:state 64 F)ret addr:mapped s ->Ya s(strlit "addr")addr -> (forall en loaded value,reached nonce_body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->exists en loaded value u last v hp next,reached nonce_body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ reached nonce_body s commit u/\Ya u(strlit "addr")addr/\fresh_output loaded u hp next/\table_heap_frame loaded u hp next/\ evaluate(commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros Map Addr Position Run.
rewrite Y8v in Run.
destruct(YSa _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y8v;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbw.Yeb _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
destruct(Position _ _ _ ReadAt eq_refl(Arg addr Addr)ReadRun)as(hp&Heap&Align&Cap).
destruct(YaE nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbC before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
destruct(YaE nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaE nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Yp5 in End;subst finish.
destruct(Ydi updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yak updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybf _ nonce_store eq_refl _ _ _ Store Logic.I), (Ybf(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybf _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
exists(set_locals ls(dec_clock s)),loaded,value,(set_locals ls'(dec_clock updated)),last,v,hp,(Yab hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj(Arg addr Addr)(conj ReadRun(conj AtCommit(conj(CommitArg addr Addr)(conj _(conj _(conj Body _))))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+exact OldPtr.
+change(Yn updated(Yab hp(n2w 56)));unfold Yn;rewrite Names;exact Next.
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
+change(Yn updated(Yab hp(n2w 56)));unfold Yn;rewrite Names;exact Next.
+exact Al.
+exact Span.
+change(FLOOKUP(globals updated)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+change(FLOOKUP(globals updated)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+exact(eq_trans D Domain).
+exact(eq_trans B Byte).
+intros a Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
- change(Yj saved=Yj last);exact Exit.
Qed.
Theorem Ygg2 {F}(s t:state 64 F)ret addr:mapped s ->Ya s(strlit "addr")addr -> (forall en loaded value,reached nonce_body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->exists en loaded value u last v hp next,reached nonce_body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ reached nonce_body s commit u/\Ya u(strlit "addr")addr/\fresh_output loaded u hp next/\ evaluate(commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros M A R Run.
destruct(Ygg1 s t ret addr M A R Run)as(en&loaded&value&u&last&v&hp&next&Path&E&Arg&Read&Visit&Key&Fresh&_&Body&End).
exists en,loaded,value,u,last,v,hp,next.
exact(conj Path(conj E(conj Arg(conj Read(conj Visit(conj Key(conj Fresh(conj Body End)))))))).
Qed.
End Qbf6.
Module Qbf7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qlz QCi QTy QbcW Qbbr Qbf6 QFG Q7I QbcB QDp Qas QT QU QbW Qan Qao Qm2 QaE Qgo QQ Qa9 QYK Qai QJ QaV Qab Qaj QY QaQ QN Qkl QG Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem nonce_read input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->mapped x ->Ya x(strlit "addr")addr ->YcG bs addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Live ev rec a u/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yj g=Yj x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfm g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
assert(KeyArg:Yem g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpT g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgRy input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygr g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y9u input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Ygg2 x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgZM s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhO x g bs tx msg fence first owns E R))as(more&Rz&Ext).
exists u,last,v.
refine(conj At(conj Key(conj Finish(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))).
destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qbf7.
Module Qbf8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD Qbbt Qy3 QFa Qsu QbW Qaa Qao QaN QaI Qb9 Qam QbDs QsY QQ QfP Qjh QuO QN QbDx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example collision_shape:nonce_tail true=Seq(Yvo 184 "create_gas")(Seq Yqz YKe).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeZ Yqz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygg3(s t:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yvo 184 "create_gas",s)=(None,t) ->YwW ev rec s t.
Proof.
intros Fr Gap Q Run.
pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj2(Ybm _ _ _ _ Run))as Gl.
pose proof Run as E;unfold Yvo in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ybb(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YBC[184] (YfH(strlit "ev")184) (Op asm.Add[Ybb(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)as(i&scalar& [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)))as Keep.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<=96 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yo;pose proof(w2n_lt ev);lia).
assert(R:record_words s t rec).
{ intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Ro,Off in Eq by lia;lia. }
refine(conj(conj _ _) (conj _(conj _(conj D(conj B(conj _ _)))))).
- refine(YfWj s t ev rec Fr Gap _ _ _ Q).
+intros;rewrite Gl;reflexivity.
+intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
+intros i I;exact(R i ltac:(lia)).
- intros a([(i&I& ->)|Hi] &_);[exact(R i ltac:(lia))|].
apply Keep;intro Eq;subst a;rewrite Off in Hi by lia;lia.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- intros i I;exact(R i ltac:(lia)).
- now rewrite Gl.
- intros a H;apply Keep;apply Yq3;[exact Fr|lia|lia].
Qed.
Theorem Ygg4(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->YwW ev rec s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yvo 184 "create_gas",s)=(None,u) /\ evaluate(Yqz,u)=(None,v) /\evaluate(YKe,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaE(Yvo 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE Yqz _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YGY(Yvo 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGY _ _ u t ex(proj1(YI _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YI _ _ _ _ A M)as Mu.
pose proof(Ygg3 s u ev rec Fr Gap St A)as X.
pose proof(YgXL ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
refine(YxD ev rec s u t X(YxD ev rec u v t Y _)).
refine(YgXI ev rec Fr Gap YKe v t 2 r reject_push_effect(YI _ _ _ _ B Mu) (proj1(proj1 Y))C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End Qbf8.
Module Qbf9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLN QCT QW6 Qy3 Qbf5 Qbf4 Qbf7 Q7I QFa Qb3 QDp Qas QZ QT QU QbW Qan QaF Qaa Qao Qm2 QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN Qkl Qdf QG Qbbq Qbbt Qbf8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygg5(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaC after ev rec/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ Yn9 u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ YcG bs addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem Ygg6 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ygfz s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->exists hit,Ygg5 post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&Lu& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A Key Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfc u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yef t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeB t after ev rec Data St)|].
split.
*destruct(Yfq s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgV t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj Key(conj Next(conj Tail End))))).
Qed.
Lemma noncollision(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (forall u z,Live ev rec(ev+n2w 112)%w u ->record_words post u rec -> (forall i,i=168 \/i=176 ->Yl u ev i=Yl post ev i) ->YaC z ev rec -> (forall q,w2n rec<=w2n q ->memory z q=memory u q) ->Yn9 u z bs tx msg fence first ->YDv bs tx msg fence first z) -> (forall z,YaC z ev rec ->YDv bs tx msg fence first z ->YwW ev rec z last ->False) -> (exists hit,Ygg5 post last ev rec ca o hit) ->Ygg5 post last ev rec ca o false.
Proof.
intros M Fr Gap Flow Resume Bad([] &Case);[|exact Case].
destruct Case as(u&after&stop&addr&Lu&Rec&Handles&_&_&St&Hi&Heap&_&_&_&Next&Run&End).
exfalso;apply(Bad after St(Resume u after Lu ltac:(intros i I;apply Rec;rewrite Yo by(pose proof(w2n_lt ev);lia);lia) (fun i I=>Handles i(or_introl I))St Hi Heap)).
pose proof(Ygg4 after stop ev rec o(path_mapped _ _ _ _ M Next)Fr Gap St Flow Run)as R.
exact(YxD ev rec after stop last R(YLd ev rec stop last End(proj1(proj1 R)))).
Qed.
End Loss.
End Qbf9.
Module QbfA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbWk Q7I QbcB QPb QFa Qbc3 QKN QSu QDp Qas QT QU Qan Qaa Qao QaG Qah QaE Qfs QQ Qa9 Qac Qai QJ Qab QY QN QG Qad QZ Qbdo QB4 Q49 Qbdp Qbc8 QW6 Qbbr QbW Qa6 Qky QS9.
Import Qbdr Qbf2 Qbc5 Qbc4 QXM Qbc0 Qbbq QbeR QbWT FrameIterationWork QaF QbT QaM.
Import Qbcs Qbcq Qv8 Qae.
Import alignment.
Import Qbct Qbc9 QbeW Qbbt QmI Qbbu Qbn QbdQ QbEx Qcr Qaw Qadw Qbu QUx QbcR QbcS Qbca Qbco QbdO Qbf4 Qbf9 QbdS QbK.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(YgeK bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YDv bs tx msg fence first).
Definition Ygg7(h t:S)second r:Prop:=exists pre u ls rt mid o ev rec x ls' z val last,let en:=set_locals ls(dec_clock u)in let post:=set_var(strlit "sender")val(set_locals(locals x)z)in evaluate(creation_prefix second,h)=(None,pre) /\Yj pre=Yj en/\ caller_path YjF(YDn second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt/\ reached(creation_body second)h YbU en/\Y3p u en mid t r/\ Ready s h pre second/\evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YF pre ev/\YH ev/\w2n rec+104<=w2n ev/\YaC pre ev rec/\ caller_path account_mark Qbc5.sender_site x YbU en/\ reached YbU en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\ evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\ reached YbU en after_sender post/\evaluate(after_sender,post)=(o,last) /\Yj mid=Yj last/\ (Live ev rec(ev+n2w 112)%w post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post/\YgYJ post last o/\ (forall i,(i=168 \/i=176) \/i=88 ->Yl post ev i=Yl pre ev i) /\Yl post ev 216=panSem.Word(n2w 0)) /\ (exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\ Live ev rec(ev+n2w 112)%w prior/\Yn prior ca/\aligned 3 ca/\ w2n ca+24<=w2n(Yab ca(n2w 24)) /\w2n(Yab ca(n2w 24))<=w2n Yy/\ Ya post(strlit "contract_address")ca/\YJP en x ev/\ Yn pre(Yab ca(n2w 24)) /\Yx5 post(Y8(memory post)ev 168)ca/\ Ygg5 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false).
Definition Ygg8 op(h t:S)r:Prop:=Launch h/\~Launch t/\ ((op=240/\Ygg7 h t false r) \/ (op=245/\Ygg7 h t true r)).
Definition Ygg9:Prop:=forall y base,Yf0 base bs pl rows n bo arr tx log buf address msg fence first lo y ->~Launch y ->Yza s y(Ygfq bs pl rows n bo arr tx log buf address msg fence first lo s) ->Yza s y Ygg8.
Theorem YggA input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygg9.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout y base Head Lost(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Iter Site)Path)as Hit.
assert(Step:forall second,reached Yz(Ybj(YaX s)pc)(creation_body second)h ->reached main sys(creation_body second)h ->Ygfo bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Ygg7 h t second r).
{ intros second Via Handler(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&_&_&_&_&_&_&_&LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Read&Post&Tail&Exit).
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
destruct(Ygcw s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(Rpre:forall i,i<=96 ->Yl(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yl pre rec i).
{ intros i I;apply Record;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(NoRefund:forall a,YaC a ev rec ->Launch a ->YwW ev rec a last ->False).
{ intros a StA GoA Reject.
exfalso;apply Lost.
assert(Fl:YaZ r)by(destruct End as[(v& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
pose proof(YgaE _ _ _ _ _ _ ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
destruct End as[(v&_&Fin)|(ex&w&q&_&Frame&Err&Catch&Fin)].
- exact(YgXQ base _ y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Head(proj1(proj1 StA)) (proj1(proj2(proj1 StA))) (YxD ev rec _ t y Back(YLd ev rec t y Fin(proj1(proj1 Back))))GoA).
- exact(Ygeg base y bs pl rows n bo arr tx log buf address msg fence first lo Head _ t w q ev rec ex(YI _ _ _ _ Run Mh)StA Back Frame Err Catch Fin GoA). }
destruct(YgaD _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ St Go Reject). }
assert(Cap:Yl x ev 216=panSem.Word(n2w 0)).
{ refine(Ygbr _ _ _(proj1 Me)_ _ Caller).
- unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj Fields(eq_trans Zero Cap))))))_).
destruct(YgaC h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(Ygbl h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbp h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(YgYx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow(YgYY s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
destruct(YgZD s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Before After Flow Alive)as[(v&Lv&Rec&Handles&Reject)|Done].
2:{ refine(noncollision s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Flow _ NoRefund _).
{ intros a endstate La Ra Ha;refine(Commit a endstate La _ _).
- intros i I;exact(eq_trans(Ra i I)(Rpre i I)).
- intros i I;exact(eq_trans(Ha i I)(Fields i(or_introl I))). }
refine(Ygg6 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o D Sys(reached_trans _ _ _ _ _ _ Iter Site) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(Ygg0 s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A Key Mp Fr Gap Before After Flow _).
refine(Yga0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Before After Layout Mp Fr Gap Stack Align _).
exact(YgZS s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v(proj1(proj2(proj1(proj1 Lv)))) (Resume v Lv _ _)Reject).
- intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- intros i I;exact(eq_trans(Handles i(or_introl I))(Fields i(or_introl I))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Hit,Path.
- left;exact(conj Op(Step false Path Hit Trace)).
- right;exact(conj Op(Step true Path Hit Trace)).
Qed.
End Loss.
End QbfA.
Module Qyp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qy3 QU QVm Qxy QQ QfP Qbd Qac QJ Qab QY QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition Yq7(r:option(result 64)):Prop:= (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex).
Lemma YggB(x y:S)k sh f args q r:code x=Yi ->YeZ f=true ->Yq7 r ->evaluate(DecCall k sh f args q,x)=(r,y) ->exists b ls rt z val last,QJ.entry_call x f args b ls rt/\ evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ shape_of val=sh/\shape_of val=rt/\ evaluate(q,set_var k val(set_locals(locals x)z))=(r,last) /\ Yj y=Yj last.
Proof.
intros C Free[(v& ->)|(ex& ->)]Bind.
- exact(QVm.dcall_ret _ _ _ _ _ _ _ _ Bind).
- destruct(QVm.YfYB _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;exact(Yj1(b,set_locals ls(dec_clock x))C(Ysy x _ args b ls rt C Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
Definition YggC:list(exp 64):=[Var Local(strlit "sender_address");panLang.Const(n2w 0);Var Local(strlit "contract_address");Var Local(strlit "create_gas");Var Local(strlit "reservoir");Var Local(strlit "endowment");Var Local(strlit "empty");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "call_data");Var Local(strlit "msize");panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition YWV:=Seq Yit(panLang.Return(panLang.Const(n2w 1))).
Definition Y7F:=DecCall(strlit "cm")One(strlit "child_message")YggC YWV.
Definition YggD:=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]Y7F.
Example creation_tail_shape:nonce_tail false=DecCall(strlit "child_mark")One(strlit "scratch_mark")[]YggD.
Proof. reflexivity. Qed.
Lemma YggE(s t:S)k f g q r:code s=Yi ->YeZ f=true ->FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->Yq7 r ->evaluate(DecCall k One f[]q,s)=(r,t) ->exists v u last,reached(DecCall k One f[]q)s q u/\ FLOOKUP(globals s)g=Some v/\u=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros C Free Fn Flow Bind.
destruct(YggB s t _ _ _ _ _ _ C Free Flow Bind)as(b&ls&rt&z&v&last&Entry&Run&Shape&Ty&Tail&End).
exists v,(set_var k v(set_locals(locals s)z)),last;split.
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run];split;[exact E|auto].
Qed.
Theorem YggF(s t:S)sp fp ca sender r:mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "contract_address")ca ->Ya s(strlit "sender_address")sender ->Yq7 r ->evaluate(nonce_tail false,s)=(r,t) ->exists x z,reached(nonce_tail false)s Y7F x/\Yj x=Yj s/\ Ya x(strlit "contract_address")ca/\Ya x(strlit "sender_address")sender/\ Ya x(strlit "child_mark")sp/\Ya x(strlit "child_mem_mark")fp/\ evaluate(Y7F,x)=(r,z) /\Yj t=Yj z.
Proof.
intros M Sp Fp Ca Sender Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(YggE s t(strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr")_ _(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Run)as(a&u&last&At&Read& -> &Body&End).
rewrite Sp in Read;injection Read as<-.
destruct(YggE _ last(strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr")_ _(proj1(path_mapped _ _ _ _ M At))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Body)as(b&x&z&Next&Get& -> &Tail&Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as<-.
eexists;exists z;split;[exact(reached_trans _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]].
all:unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qyp.
Module QbfB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qyp QlV QT QU Qlh QJ Qab QN QHY QbDx QaA QcG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YggG:=match YgM with If _ p _=>p|_=>panLang.Skip end.
Definition YVh:=match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma YggH(s t:S)m r:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yq7 r ->evaluate(Yh guestFn_start_child,s)=(r,t) ->let u:=set_var(strlit "csnap")(ValWord(n2w 0))s in exists z last,reached(Yh guestFn_start_child)s YggG u/\ Ya u(strlit "cm")m/\evaluate(YggG,u)=(None,z) /\ reached(Yh guestFn_start_child)s YVh z/\ evaluate(YVh,z)=(r,last) /\Yj t=Yj last.
Proof.
intros C Cm Kind Flow Run u.
assert(Body:exists last,evaluate(Seq YgM YVh,u)=(r,last) /\Yj t=Yj last).
{ rewrite start_child_exn_shape in Run.
destruct Flow as[(v& ->)|(v& ->)].
- destruct(Yd6Y false _ _ _ _ _ _ v Run)as(x&last& [= <-] &B& ->);exists last;split;[exact B|reflexivity].
- destruct(Yd6Y true _ _ _ _ _ _ v Run)as(x&last& [= <-] &B& ->);exists last;split;[exact B|reflexivity]. }
destruct Body as(last&B&End).
assert(Both:exists z,evaluate(YgM,u)=(None,z) /\evaluate(YVh,z)=(r,last)).
{ destruct Flow as[(v& ->)|(v& ->)].
- exact(YdA YgM _ u last v(fun a b x Bad=>YiD YgM eq_refl a b _ Bad)B).
- exact(YGY YgM _ u last v C ltac:(vm_compute;reflexivity)B). }
destruct Both as(z&Prefix&Rest).
assert(Site:reached(Yh guestFn_start_child)s(Seq YgM YVh)u).
{ rewrite start_child_exn_shape;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
assert(K:Ya u(strlit "kind")(n2w 2)).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
exists z,last;split.
- eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
unfold YgM;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>exact(branch_run g a b u(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end.
- split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm|].
split.
+rewrite evaluate_eqn in Prefix;cbn[YgM Yh guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix;exact Prefix.
+exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Prefix))(conj Rest End)).
Qed.
End QbfB.
Module QbfC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfB QlV Qhh QT QU QaO Qs0 QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Y9Q {F}(s z:state 64 F):Prop:= (exists w,Ya z(strlit "csnap")w) /\ forall key,key=strlit "cm" \/key=strlit "kind" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key.
Lemma YggI {F}(s z:state 64 F):Ya s(strlit "kind")(n2w 2) ->evaluate(YggG,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,z) ->Y9Q s z.
Proof.
intros K E.
set(s0:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(K0:Ya s0(strlit "kind")(n2w 2)).
{ unfold Ya,s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Prefix:evaluate(YgM,s0)=(None,z)).
{ rewrite evaluate_eqn;cbn[YgM Yh guestFn_start_child body evaluate_body eval].
rewrite K0;exact E. }
split.
{ pose proof(YbFw(strlit "csnap")YgM eq_refl s0 z None Prefix Logic.I)as Shape.
unfold YKo,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals z)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals z)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W. }
intros key J.
destruct J as[->|[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals z)?key]=>rewrite(Ybf key YgM eq_refl _ _ _ Prefix Logic.I)end;unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbfC.
Module QbfD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfC Qyp QbfB QlV QZ Qhh QU Qzs Qam QfP QL4 QzQ QJ Qab QN QHY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YggJ {F} g eid x(u t:state 64 F)r:evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->Yj t=Yj u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;try(rewrite evaluate_eqn;cbn[evaluate_body]);repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;intros E;injection E as _<-;reflexivity.
Qed.
Lemma YggK {F}(en z last:state 64 F)m o:code z=Yi ->Y9Q en z ->Ya en(strlit "cm")m ->Yq7 o ->evaluate(YVh,z)=(o,last) -> (exists x,o=Some(Exception(strlit "EvmErr")x) /\Yj last=Yj z) \/ (exists v depth,o=Some(panSem.Return v) /\Yl z m 128=panSem.Word depth/\w2n depth<=1024/\ reached YVh z Yfj z/\evaluate(Yfj,z)=(o,last)).
Proof.
intros C(_&Keep)Cm Flow Run.
assert(Shape:YVh=Seq(If YdIP(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip) (Seq panLang.Skip(Seq YdIQ Ynz)))by reflexivity.
rewrite Shape in Run|-*.
destruct Flow as[(v& ->)|(x& ->)].
- right.
assert(M:Ya z(strlit "cm")m)by(unfold Ya;rewrite Keep by auto;exact Cm).
pose proof(YcRI(If YdIP(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)_ _ _ _ eq_refl Run)as Pass.
destruct(YOc _ _ _ _ _ _ _ Run)as(G&Tail).
destruct(YaeF _ _ _ M G)as(depth&Cell&Low).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists v,depth;refine(conj eq_refl(conj Cell(conj Low(conj _ Tail)))).
eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pass)]|].
apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity.
- left;exists x;split;[reflexivity|].
destruct(QHY.YLj _ _ _ _ _ Run)as[(r&_&G)|(u&G&Tail)].
+exact(YggJ _ _ _ _ _ _ G).
+exfalso.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ G);exact C).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
destruct(QHY.YLj _ _ _ _ _ Tail)as[(r&Eq&Open)|(w&Op&Af)].
*injection Eq as<-.
exact(Yj1(YdIQ,u)Cu ltac:(vm_compute;reflexivity)_ _ Open x eq_refl).
*assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu).
exact(YdAO w last x Cw Af).
Qed.
End QbfD.
Module QJn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qa2 QEK QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Y1i {F}(x y:state 64 F):Prop:=forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Lemma YggL {F}(x y:state 64 F)f v:code x=Yi -> (f=guestFn_destroy_storage \/f=guestFn_mark_account_created \/f=guestFn_modify_state_commit) ->evaluate(Yh f,x)=(Some(panSem.Return v),y) ->Y1i x y.
Proof.
intros C Kind Run key In.
assert(A:forallb(fun k=>call_global_check k(preserves_key k 14)(Yh f))frame_keys=true).
{ destruct Kind as[->|[->| ->]];vm_compute;reflexivity. }
rewrite forallb_forall in A.
exact(YbN key _(YbK key 14)_(A key In)x y _ C Run).
Qed.
End QJn.
Module QbfE.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QZ Qlc QT QU Qaa QaL QQ Qg7 Qeh QXD QsM Qbi QaK QbMJ Qb3S QN Qat Qdf Qau QaT Qae QdJ Qkh Qa0 Qfk QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YggM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YKg hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yl t tx off=Yl s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygy s tx peer) ->Ygy t tx peer) /\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(Yf0r s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(stop&target&Stop&Span&_&Address&Size&New&Tables&Keep).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(Yrw t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YeU s t hp other Row Domain Byte).
assert(Apart:Yav(YV other)r).
{ exact(Yemf s bs pl rows n bo arr tx log builder msg fence first hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Yla s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run b len a Low Len Top((proj1(YfK _ _))Apart b len Seg)Cell).
Qed.
Theorem YggN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yl s(owner_record owner bs tx msg)(record_offset spec)=Word(Yq selected) ->YaS s hp selected ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YKg hp selected key ->Yb2 s bs tx -> (forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yao s base off(Yq row) ->YaS s hp row ->Yav owns row ->Yav(YV row)selected) ->mapped s ->Ya s(strlit "t")(Yq selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb2 t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(Yf0r s t bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)as(stop&target&Next&Span&_&Addr&Width&Done&Tables&Keep).
split;[exact Tables|].
pose proof R as(h&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Yda3 s t bs pl rows n bo arr tx log builder msg fence first hp stop R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yl;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents B Wide b len Seg)as(Low&Len&Top).
exact(Yla s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run b len cell Low Len Top((proj1(YfK _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.
Theorem YggO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->record_offset spec<>8 ->Yl s tx(record_offset spec)=Word(Yq row) ->YaS s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YKg hp row key ->mapped s ->Ya s(strlit "t")(Yq row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory t a=memory s a.
Proof.
intros R(Tables&Indexes&Floor&Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yao s base off(Yq q) ->YaS s hp q ->Yav(YS bs pl rows n bo arr tx log builder fence first)q ->Yav(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(Yfsi s bs pl rows n bo arr tx log builder msg fence first hp spec row Tables Ptr Member Other Slot(proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(YggN s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)as(Ready&Reads).
destruct(YggM s t bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)as(_&Fields&Linked&Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(Yih s t tx Floor);intros peer In;exact(Fields _(transaction_field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End QbfE.
Module QbfF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QgL Q0m Qb3 QbfE QYl QZ QT QIq QHR QU QaE QaL QQ Qg7 QP5 Qac QbG QJ Qeh QgT Qab Qaj Qcy Qkf QkY Q1O QaK QVo QbMJ Qat Qau QaT Qae QdJ Qkh Qa0 QcN.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YggP {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb8 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Ycj s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->R t/\Yb2 t bs tx/\Yb8 t tx/\ (forall spec,List.In spec tx_rows ->Ygy t tx spec) /\ Ycb s t bs tx msg fence first/\ forall a,YC msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzs en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEH jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb2 z bs tx).
{ apply(Yfsx s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yz4 z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(YyN en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Ycb s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgSm s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgUA z bs tx msg fence first ca account_row stop row(Yci s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaS z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yao z base off(Yq q) ->YaS z stop q ->Yav(YS bs pl rows n bo arr tx log builder fence first)q ->Yav(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(Yfsi z bs pl rows n bo arr tx log builder msg fence first stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(YggN z last bs pl rows n bo arr tx log builder msg fence first transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(YggM z last bs pl rows n bo arr tx log builder msg fence first stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycs last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(Yd1 last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(Yih s t tx Floor);intros spec MemberSpec.
change(Yl(Yj t)tx(record_offset spec)=Yl s tx(record_offset spec)).
rewrite End;change(Yl last tx(record_offset spec)=Yl s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YCx last t tx spec(f_equal(@Yx F)End) (f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End) (LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X(proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf0t z(Yq row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf0w z last bs tx msg fence first account_row(Yq row)ca value rv O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&_).
exact(Ya4 last t _ _ _ _ _ End X(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros a Cell.
assert(OwnMsg:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Within:YC fence(w2n first-w2n fence)a)by(unfold YC in*;lia).
change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YC in Cell;apply Write;[left;lia|lia].
Qed.
End QbfF.
Module QbfG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QbZJ QgL QbfF Qb3 QEj QT QbLa QU QaE QQ Qa9 Qac QEf Qeh Qab Qaj QeX QbMU QbMT QaK QN Qat Qay Qby QaT QdJ Qkh Qa0 QE7.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem YggQ {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya en(strlit "addr")ca ->Ycj en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb2 t bs tx/\Yb8 t tx/\ (forall spec,List.In spec tx_rows ->Ygy t tx spec) /\ Ycb en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YC msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb8 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec) /\ Ycb en st bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory st a=memory en a) /\ (forall a,YC msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message);split.
- exact(Yzl u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFG u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YCx u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YtW u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yyg commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message).
pose proof(YnC en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YggP en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr(Yci en u _ _ _ _ _ _ Pass CK)Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(Yfqc en u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6D u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgSr u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(Y2x en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))).
Qed.
End QbfG.
Module QbfH.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QeF QaC QbfE Qbl QZ Qlc QT QU QqS Qaa Qg2 QbMY QaL QQ Qg7 QgT Qab Qaj Qcy QXD QsM Qbi QaK Qat Qdf Qau QaT Qae QdJ QbC Qkh Q3Y Qa0 Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YggR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr -> (forall hp row,Yn s hp ->Yao s tx 8(Yq row) ->YaS s hp row ->Yau row=20 ->YKg hp row addr) ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables& (Read&Block) &Floor&Links).
destruct Read as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&_&_&_&_&_&_&Ts&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Yl4 s t 8 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
destruct(Yef s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yl en tx(record_offset account_reads)=Word(Yq row)).
{ change(Yl(Yj en)tx 8=Word(Yq row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(KeyRange hp row Ptr Slot Linked Width)as Safe.
destruct(YggM en fin bs pl rows n bo arr tx log builder msg fence first hp account_reads row addr(n2w 1)ret TablesE read_row Field(YiL s en hp row Entry Linked)PtrE Align Hi Safe Me T K V Body)as(New&Cells&Kept&Regions).
assert(Layout:Yam t bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycs fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->Ygy t tx spec).
{ intros spec Member;exact(YCx fin t tx spec(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+exact(YftQ t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+exact(Y9j s t bs pl rows n bo arr tx log builder msg fence first account_reads "addr" addr Tables Block read_row Map Addr Run).
+apply(Yih en t tx OrderE);intros spec Member.
change(Yl(Yj t)tx(record_offset spec)=Yl en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+exact LinksT.
- intros b len a Own Cell.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp item spec peer:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yl s bs 72=Word(Yq item) ->Ybi s hp item ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yq peer) ->Ybi s hp peer ->Yav(YV peer)item.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Hp Fld BlockItem Member Slot TxItem.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(MemberBlock:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block MemberBlock)as(pre&selected&post&Old& ((_&Cell) &_)).
destruct(Ybq s tx _ fresh spec Tx Member)as(earlier&kept&later&Fresh& ((_&Other) &_)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yl s bs 72=Word(Yq selected))in Cell.
assert(First:selected=item).
{ apply(Ya9 s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Ya9 s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yq old)(map Yq fresh)Unique(Yq item) (in_map Yq old item Selected)ltac:(rewrite Equal;exact(in_map Yq fresh peer Kept))).
Qed.
Theorem YggS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr -> (forall hp row,Yn s hp ->Yao s bs 72(Yq row) ->YaS s hp row ->Yau row=20 ->YKg hp row addr) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables& (_&Block) &Floor&Links).
destruct Block as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(YpW s t bs(Yq row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
destruct(Yef s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yl en bs 72=Word(Yq row)).
{ change(Yl(Yj en)bs 72=Word(Yq row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaS en hp row)by(exact(YiL s en hp row Entry Linked)).
assert(MemberBlock:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
pose proof(Supported hp row Ptr Slot Linked Width)as Safe.
destruct(Yf0r en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ row hp addr(n2w 1)value TablesE MemberBlock Field RowE PtrE Align Hi Safe Me T K V Body)as(stop&target&Next&Span&_&Address&Size&New&TablesF&Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
assert(Cells:forall off,off+8<=72 ->Yl fin tx off=Yl en tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->Ygy fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h&peer&H&Peer&Row).
unfold Yn in PtrE,H;rewrite PtrE in H;injection H as<-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(Yrw fin hp stop peer(proj1 Span)).
apply(YeU en fin hp peer Row Domain Byte).
assert(Apart:Yav(YV peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base&W&Wide&Contents).
destruct(YcI en hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Yla en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body b len a Low Len Top((proj1(YfK _ _))Apart b len Seg)Cell). }
assert(BlockF:YcO fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yl;rewrite(Keep bs 80).
+exact Field.
+left;left;left;split;reflexivity.
+unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yef fin t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (conj TablesF(conj(conj(YftQ fin bs pl rows n bo arr tx log builder msg fence first TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF) (conj(Yih en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End QbfH.
Module QbfI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QbcE QbfH QT QU Qan Qah QSQ QaL QQ QbM Qac Qai QJ Qaj Qcy QXD QnN QY QQ8 Qat Qdf Qau QG Qae QcN.
Open Scope N_scope.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Lemma YggT {F}(s:state 64 F)base off bytes key hp row:Yfr s base off bytes key ->Yn s hp ->Yao s base off(Yq row) ->YaS s hp row ->Yau row=bytes ->YKg hp row key.
Proof.
intros(h&other&H&A&T&_&Q)P B R _.
unfold Yn in H,P;rewrite P in H;injection H as<-.
assert(Same:row=other)by(apply(Ya9 s hp hp row other(proj1 R)(proj1 T));pose proof(proj2 A);pose proof(proj2 B);congruence).
now subst row.
Qed.
Theorem YggU input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start optional s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->R s ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Yfr s tx 8 20 addr ->Yfr s bs 72 20 addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,YC msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
set(P:=fun x=>R x/\forall a,YC msg 176 a ->memory x a=memory s a).
assert(Step:forall x y,P x ->R y -> (forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory y a=memory x a) ->P y).
{ intros x y(Ready&Old)New Keep;split;[exact New|].
intros a Cell;rewrite<-Old by exact Cell.
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&_).
apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YC in*;lia]. }
refine(proj2(YgYh bs pl rows n bo arr tx log builder msg fence first optional s Ms P _ _ _ _ s t addr ret(reached_root _ _)(proj1 Live)TxKey BlockKey Key Run(conj Live(fun _ _=>eq_refl)))).
- intros x y _ Eq(L&Start);split.
+exact(Yef x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)L).
+intros a In;rewrite(f_equal memory Eq:memory y=memory x);now apply Start.
- intros x y key _ _ M Q A Mark I.
destruct(YggR x y bs pl rows n bo arr tx log builder msg fence first key M(proj1 I)A(fun hp row=>YggT x tx 8 20 key hp row Q)Mark)as(New&Frame).
exact(Step x y I New Frame).
- intros x y key val _ _ M Q A Mark I.
destruct(YggS x y bs pl rows n bo arr tx log builder msg fence first key val M(proj1 I)A(fun hp row=>YggT x bs 72 20 key hp row Q)Mark)as(New&Frame).
exact(Step x y I New Frame).
- intros u v value Witness _ Read(Ready&Old).
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
destruct(Ydbb input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read)as(New&Keep).
split;[exact(proj1 New)|split;[exact New|intros a In;rewrite Keep by exact In;now apply Old]].
Qed.
End QbfI.
Module QSS.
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
Import QjI QgL QbfI QFl Qb3 Q0n QT QU Qan Quh QbM Qai QJ Qaj QY QN Qat Qdf QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Y1h input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->Ycj s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Ycb s t bs tx msg fence first/\ forall a,YC msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\Ycb s u bs tx msg fence first/\ forall a,YC msg 176 a ->memory u a=memory s a).
refine(YNY input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(conj(fun _ V=>V)(fun _ _=>eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yef u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
split;[intros X H;exact(Ya4 u w _ _ _ _ _ Frame X(Own X H))|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
split;[exact(Ysm u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
split;[intros X H;exact(proj1(Yxh u w bs tx msg fence first hp next F X(Own X H)))|].
intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yn in Ptr,Before;rewrite Before in Ptr;injection Ptr as<-.
apply Keep;unfold YC in In;lia.
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YlY en bs tx msg fence first ca(Yci s en _ _ _ _ _ _ Own Key) (proj1(proj2 L)))as(Tx&Bl).
destruct(YggU input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+intros X H;exact(YgYo input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)X(Own X H)).
+intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End QSS.
Module QbfJ.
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
Import QjI Qbw QbcI QT QU QbM Qdc Qai Qaf QRr QJ QgT QhJ QnN QY QaK QN QtL QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YggV input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall key,Yfr s tx 8 20 key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Cs.
destruct(Yd7y input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YwS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If Yro YgN panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YwS;exact(reached_root _ _)).
destruct(YLE _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(YoN s en tx 8 20 key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(YgYl input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
End QbfJ.
Module QbfK.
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
Import QgL QSS QFl Qb3 QT QU Qan Quh QQ QbM QbEn Qai QJ Qab Qaj QY QN Qat Qdf QG QbfJ QTy Qbf6 QQM Qac QEK Qbs Qv8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem YggW input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot nonce s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Ycj s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last v,reached nonce s commit u/\Ya u(strlit "addr")ca/\ Tables u/\Ycj u bs tx msg fence first ca/\Ycb s u bs tx msg fence first/\ (forall a,YC msg 176 a ->memory u a=memory s a) /\ (forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) -> (forall k,List.In k frame_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\ forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory u a=memory s a) /\ evaluate(commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Ycb s z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory s a) /\ forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\ forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory s a).
{ intros g z val At E Arg Get.
pose proof(Yef s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya4 s g bs tx msg fence first E)as Pass.
pose proof(Yci s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(Y1h input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Root U P L Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|split]].
- intros a In;rewrite Words by exact In;now rewrite(f_equal memory E:memory g=memory s).
- intros sp Sp.
assert(G:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp))by(now rewrite(f_equal globals E:globals g=globals s)).
pose proof(path_mapped _ _ _ _ M At)as Mg.
split.
+intros key In;rewrite<-(f_equal globals E:globals g=globals s).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply(Yt1 g z _(proj1 Mg)Get);auto].
rewrite G;exact(YMC g z sp val Mg G Get).
+intros a H Fit;rewrite<-(f_equal memory E:memory g=memory s).
exact(YggV input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first D Root(proj1 L)ca(proj1(YlY g bs tx msg fence first ca K(proj1(proj2 L))))Arg G Fit H U P Get ltac:(lia)). }
unshelve epose proof(Ygg1 s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Msg&Scratch).
pose proof(Ysm z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Ycb s u bs tx msg fence first)by(intros X H;exact(proj1(Yxh z u bs tx msg fence first hp top Frame X(Own X H)))).
exists u,last,v.
refine(conj At(conj A(conj New(conj(Yci s u _ _ _ _ _ _ Pass Key) (conj Pass(conj _(conj _(conj Body End)))))))).
- intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
pose proof(Ydf z hp h(fresh_old _ _ _ _ Fresh)Ptr)as Eq;subst h.
apply(table_older_words _ _ _ _ Frame);unfold YC in In;lia.
- intros sp Sp;destruct(Scratch sp Sp)as(Names&High);split.
+intros key In;rewrite<-Names by exact In;apply(fresh_globals _ _ _ _ Fresh).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+intros a H Fit;rewrite(fresh_high _ _ _ _ Fresh a H);exact(High a H Fit).
Qed.
End QbfK.
Module QwQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbZJ QgL QDp QEj Qez Qas QT Qag QaF QaW QlC Qzm QaE Qbg QQ Qa9 Qaf QJ Qab QbMT QY QN Qat Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Lemma dispatch_journal input ctxt s0 k d p u key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d p u ->Y7R key ->FLOOKUP(globals u)key=FLOOKUP(globals d)key.
Proof.
intros D start Site Later(Stable&Checks).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yai _ _ Checks _ _ _ _ Cs Stable Full)).
symmetry;exact(proj2(Yai _ _ Checks _ _ _ _ Cs Stable From)).
Qed.
Theorem YggX input ctxt s0 k d s en t bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_destroy_storage)en ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ycj en bs tx msg fence first ca ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(Yh guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ Ycj t bs tx msg fence first ca/\YNe en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YC msg 176 a ->memory t a=memory en a).
Proof.
intros D start builder Site Path Eq(ws&item&L&_&_&_&_&_&_&Seed)M(R&Ix&Order&Links)Key SK Before After Run.
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(h&old&fresh&warm&_&_&_&_&_&_&_&_&B&_).
destruct(Yk2 input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
pose proof(YgSr en t bs pl rows n bo arr tx log builder msg fence first ret M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y6D en t bs pl rows n bo arr tx log builder msg fence first ret M R Ix Order Links SK K Before After J Cap Run)as(T&I&F&A&High&Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yci en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End QwQ.
Module QbfL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyp QT QU Qbd QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import QXM QFI Qky.
Definition YggY(t:S)r(stop:S) (o:option(result 64)):Prop:=forall(fin:S) (child:option(result 64)),Yj stop=Yj fin -> ((o=Some(panSem.Return(ValWord(n2w 1))) /\exists v,child=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\child=o) ->Yj t=Yj fin/\ ((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child).
Lemma YggZ(s t:S)r:Ya s(strlit "started")(n2w 1) ->evaluate(QFI.after_started,s)=(r,t) ->Yj t=Yj s/\exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[QFI.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- <-;split;[reflexivity|eexists;reflexivity].
Qed.
Lemma Ygga(t u en mid stop:S)r o:Y3p u en mid t r ->evaluate(YbU,en)=(o,mid) ->Yj mid=Yj stop ->YggY t r stop o.
Proof.
intros Outcome Run Eq fin child End Flow.
destruct Outcome as[(ex&R&G&F)|(v&w&G&Tail&F)];rewrite Run in G;injection G as E.
- rewrite R in E;subst o;split;[exact(eq_trans F(eq_trans Eq End))|].
destruct Flow as[(Bad&_)|(x&X&C)];[discriminate|right;exists x;now rewrite C,R].
- subst o;destruct Flow as[(A&x&X)|(ex&Bad&_)];[|discriminate].
injection A as ->.
destruct(YggZ(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid))_ _ ltac:(unfold Ya,set_var;cbn;try rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(H&y&Y).
split;[refine(eq_trans F(eq_trans H _));exact(eq_trans Eq End)|left;exists x,y;auto].
Qed.
End QbfL.
Module QbfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QCT Q19 Q7I Qb3 Q8s QbeQ QbdT QZ Qaa Qao QN.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yggb(s pre u a:S)ev rec tail:YH ev ->w2n rec+104<=w2n ev ->YpD pre ev rec ->YBT s pre ev rec -> (forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i) ->YgeH bs tx msg fence first ev rec tail s ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u -> (forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) -> (forall i,i=168 \/i=176 \/i=88 ->Yl u ev i=Yl pre ev i) -> (forall q,w2n rec<=w2n q ->memory a q=memory u q) ->Yn9 u a bs tx msg fence first ->YgeH bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save((_& (_&ap&bp&Lp) &_&_&_) &_) (((Reg&_&_&Field) & (_&au&bu&Lu) &_&Msg&High) &_)Band Slots After(Keep&Words&_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->Yl a ev i=Yl u ev i).
{ intros i I;apply After;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YgeI bs tx msg fence first ev rec tail s a Save _(Yfc _ _ _ _ _ _ _ _(Y4D _ _ _ _ _ _ _ Reg)Keep)_).
- destruct Up as(_&Records&Logs&Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q(proj1 I))(Band q I)). }
split.
+intros i I;refine(eq_trans _(Records i I));apply Inside.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+split.
*intros l L i I;refine(eq_trans _(Logs l L i I)).
destruct(Between l(eq_trans(Old 88(or_introl eq_refl))L))as(B&T).
apply Inside;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
*intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(YXu pre u ev msg(proj2(proj2 Lp)) (proj2(proj2 Lu)) (fun j J=>Slots j ltac:(lia))i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.
End QbfM.
Module QbfN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfA QXM QgL Qy3 Q7I Qas QU QbW Qao Qm2 QJ QnN QY QN Qdf QbfL Qbbq Q19 QZ Qhw Qaa QbN QaG Qbz Qio QCT Qb3 QbeQ QbfM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yggc(a:S)ev rec:Prop:= (forall y,YaC y ev rec -> (forall q,w2n rec<=w2n q ->memory y q=memory a q) ->Yn9 a y bs tx msg fence first ->YDv bs tx msg fence first y) /\ YDv bs tx msg fence first a/\YpD a ev rec/\ Yl a ev 216=panSem.Word(n2w 0) /\ exists tail root stack,YaH a ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ YgeH bs tx msg fence first ev rec tail a.
  Theorem Yggd h t second r:Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after stop o ev rec ca sender,YggY t r stop o/\ reached(creation_body second)h(nonce_tail false)after/\ evaluate(nonce_tail false,after)=(o,stop) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YH ev/\w2n rec+104<=w2n ev/\YaC after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ya after(strlit "sender_address")sender/\YcG bs sender/\ Ya after(strlit "contract_address")ca/\Ycj after bs tx msg fence first ca/\ ~YcG bs ca/\ (Yfr after tx 8 20 ca/\Yfr after bs 72 20 ca) /\ Yggc after ev rec.
Proof.
intros(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&_&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back& (LivePost&Rec&_&_&Log&Zero) &prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&entry&after&stop&sender&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgU8 prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(Ygga _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(YgU9 after bs tx msg fence first ca Owner)|].
split;[exact(YlY after bs tx msg fence first ca Owner(proj1(proj2 Tables)))|].
destruct Setup as(p&c&_&_&_&Old&_&_&_&_&_&Between& (tail&root&stack& (_&_&Chain) &Nest&hp&_&_&_&_&_&Up&Handles&Save) &LivePre&_&_&Commit&_).
pose proof(proj1 Pre)as(E&C&_);pose proof(proj1 Old)as(E' &C' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite C in C';injection C' as<-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->Yl entry rec i=Yl pre rec i).
{ intros i I;apply Band;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->Yl entry ev i=Yl pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy(Ky&My&Links).
destruct Heap as(Ka&Ma&_).
refine(Resume y LiveU Keep Fixed Sy(fun q B=>eq_trans(Hy q B)(High q B))_).
exact(conj(Yfc _ _ _ _ _ _ _ _ Ka Ky) (conj(fun i I=>eq_trans(My i I)(Ma i I))Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros l L;rewrite Hi,Fields,(Log 88(or_intror eq_refl))in L by lia;exact(Between l L).
+split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(Yggb bs pl rows n bo arr tx log buf address msg fence first lo s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqt pre after ev rec _ _ Chain(proj1(YqG _ _ _ _ _ Nest))_).
intros q([(i&Small& ->)|Above] &_).
*rewrite High;[apply Keep;lia|rewrite Yo by(pose proof(w2n_lt ev);lia);lia].
*rewrite High by lia.
destruct LivePre as((_&_&_&_&Hpre) &_).
destruct LiveU as((_&_&_&_&Hu) &_).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.
End QbfN.
Module QKp.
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
Import QS8 Qyp Qu7 Qk9 Qql QZ QT QU QQ Qax Qbd QJ Qab QN Qn2.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Lemma Ygge(x:S)vs ls rt sender ca:extra.OPT_MMAP(eval x)YggC=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya x(strlit "sender_address")sender ->Ya x(strlit "contract_address")ca ->Ya(set_locals ls(dec_clock x))(strlit "caller")sender/\ Ya(set_locals ls(dec_clock x))(strlit "current_target")ca.
Proof.
intros Args Look Caller To.
cbn[YggC extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
split;reflexivity.
Qed.
Theorem Yggf(x z:S)ev sp fp ca sender r:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->Yq7 r ->evaluate(Y7F,x)=(r,z) ->exists m site last,reached Y7F x YWV site/\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\ globals site=globals x|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl x ev 168/\Yl site m 160=Yl x ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\ evaluate(YWV,site)=(r,last) /\Yj z=Yj last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Flow Run.
destruct(YggB x z _ _(strlit "child_message")YggC YWV r(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&t&val&last&Entry&Body&Shape&Ty&Tail&End).
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YKJ(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(Ygge x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd3j en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)as(m& -> &Valid&Low&High&A&B).
destruct(YgLl en t fp sp gas bank sender ca(ValWord m) (proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YSx en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YX6 en t fp sp gas bank(ValWord m) (proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last.
split;[exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Tail End)))))))))).
intros a H;apply Outside;unfold Yye;lia.
Qed.
End QKp.
Module QbfO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfA QXM QgL Qy3 Q7I Qas QU QbW Qao Qm2 QJ QnN QY QN Qdf Qba QbfN Qyp QKp Qnl Qbj QQ Qab QZ QT Qac QbfL.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yggg h t second r:mapped h ->Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m site last o,YggY t r last o/\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after YWV site/\ Yq7 o/\evaluate(YWV,site)=(o,last) /\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl after ev 168/\Yl site m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaC after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YcG bs sender/\Ycj site bs tx msg fence first ca/\ ~YcG bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ Yggc bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(Yggd s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&NotLow&_&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(YggF a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Yggf x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj NotLow(conj Sp(conj Fp Family)))))))))).
refine(Yci a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yje a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.
End QbfO.
Module QbfP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyp Qhh QT QU Qbd QxG QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition create_args:list(exp 64):=[Var Local(strlit "cm");panLang.Const(n2w 2);Var Local(strlit "child_mark");Var Local(strlit "child_mem_mark");Var Local(strlit "new_account_charged");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "contract_address")].
Local Example create_call:YWV=Seq(panLang.Call(Some(None,None))(strlit "start_child")create_args)(panLang.Return(panLang.Const(n2w 1))).
Proof. reflexivity. Qed.
Theorem Yggh(s t:S)m sp fp ca r:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->Ya s(strlit "contract_address")ca ->Yq7 r ->evaluate(YWV,s)=(r,t) ->exists en fin o,reached YWV s(Yh guestFn_start_child)en/\ Yj en=Yj s/\Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "child_mark")sp/\Ya en(strlit "child_mem_mark")fp/\ Ya en(strlit "out_start")(n2w 0) /\Ya en(strlit "out_size")(n2w 0) /\ Ya en(strlit "contract_address")ca/\YiW en YfT/\ evaluate(Yh guestFn_start_child,en)=(o,fin) /\Yj t=Yj fin/\ ((r=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,o=Some(panSem.Return rv)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex) /\o=r).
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
pose proof(Yb6l s vs p ls rt C L)as Keys.
cbn[create_args extra.OPT_MMAP eval]in A;rewrite Cm,Sp,Fp,Ca in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))eqn:Charged in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C,Yb6k in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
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
End QbfP.
Module QbfQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfA QXM QgL Qy3 Q7I Qas QU QbW Qao Qm2 QJ QY QN Qdf QbfN Qyp QKp Qb3 QQ Qab QZ QT Qac QbfO QbfP Qhh QbfL.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yggi h t second r:mapped h ->Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m en fin o,Yj t=Yj fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ Yq7 o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\YiW en YfT/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl after ev 168/\Yl en m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaC after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YcG bs sender/\Ycj en bs tx msg fence first ca/\ ~YcG bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ Yggc bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(Yggg s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&Stack&Tables&Key&New&Bad&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(Yggh site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yl;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Bad Ptr))))))).
exact(Yci site en bs tx msg fence first ca(Ya4 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End QbfQ.
Module QHA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaC Qbl Qakf Qbj QP5 QJ Qbi QN Qdf Qds QaT Qae QdJ Qba Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import ListNotations.
Lemma Yggj {F}(x t:state 64 F)root site bs pl rows n bo arr tx log builder msg fence first(m fp sp:word 64):reached root x site t ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->globals t=globals x|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp -> (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory t a=memory x a) ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Path(R&Ix&Order&Links)Gl Low Outside.
pose proof(YbJ _ _ _ _ Path)as Dom.
pose proof(Qbj.reached_byte_order _ _ _ _ Path)as Byte.
assert(Keys:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k K;rewrite Gl,FLOOKUP_UPDATE;destruct K as[<-|[<-|[<-|[]]]];reflexivity. }
pose proof R as(hp&_&_&_&H&Al&Hi&BT&_).
assert(P:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory x a).
{ intros;apply Outside;left;change(w2n hp<=scratchStart)in Hi;lia. }
split.
- apply(YXt x t bs pl rows n bo arr tx log builder msg fence first hp hp R H P Al(conj(N.le_refl _)Hi));try assumption;apply Keys;cbn;auto.
- split.
+destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YdeN x t bs pl rows n bo arr tx log builder msg fence first hp hp false(Build_record_table 8 20 24 32)a R H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(As&Ar).
destruct(YdeN x t bs pl rows n bo arr tx log builder msg fence first hp hp true _ b R H Bin ltac:(change(72+8<=80);lia)Sb Rb(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(Bs&Br).
split;[exists hp,a;exact(conj P(conj As(conj Ar Wa)))|exists hp,b;exact(conj P(conj Bs(conj Br Wb)))].
+assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YVN x t bs pl rows n bo arr tx log builder msg fence first hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a Lo))as(Cells&Transfer).
split.
*apply(Yih x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
*intros spec Member;exact(Transfer spec Member(Links spec Member)).
Qed.
End QHA.
Module QbfR.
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
Import QPP QTK SiteTracker QFg QeL QsL QjD QuO QzF Qmo QC5 QZ Qao QaG Qaq Qej QQ Qae QN QT QJ Qac Qab.
Import QSi Q4t QtH.
Import Qvg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yggk {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfs6 e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yg8 ds parent)by(apply(Yfs7 e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yl ds parent 144=panSem.Word rd)by(unfold Yl;rewrite Mem;exact R144).
assert(R216d:Yl ds parent 216=panSem.Word cp)by(unfold Yl;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfS5 ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YJj _ _ _ K Evds)|split;unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIC;auto 20)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfS6 ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YJj _ _ _ K Evds)|split;unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIC;auto 20)),Mem;reflexivity]].
Qed.
Theorem Yggl {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcE sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16/\Yl mid parent 232=Yl e parent 232) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg6A e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid&Hcap).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yg8 x parent)by(apply(Yfs7 mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YrW x parent prev)by exact(YfSF mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6H sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfSB x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YJj _ _ _ K Evx)|split;unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIC;auto 20)),Memx;exact Hcap]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydm _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg6E a y parent ew(proj1 Ma)(YJj _ _ _ Ka Evx)Fr(YfS4 _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg6D y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfRi x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfRo _ _ _ _(YfRm _ _ _ Pa)Wy a0 H0). }
assert(K:YOz x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfS3 _ _ _ Ka Ky k I). }
split;[exact(YJj _ _ _ K Evx)|split;unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIC;auto 20)),Memx;exact Hcap]].
Qed.
Theorem Yggm {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcE sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16/\Yl mid parent 232=Yl e parent 232) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yggk e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(Yggl e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End QbfR.
Module QBQ.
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
Import QJ QT Qao ProtectedGlobal QcF Qko SiteTracker QZ.
Import panSem.
Import Qko Qdu QpN.
Import QRU QQ2 QT QZ ProtectedGlobal Qas Qae Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ Qej.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QT QZ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF.
Import extra.
Import Qub.
Import QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QjD QzF QZ Qao Qej Qae QT QJ Qab.
Import QtH Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qej Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz QzF ProtectedGlobal.
Import QaP QtH QRo Qh8.
Import Qeg.
Import Q7S Qae QbRZ Qbq QaR QaH Qbz Qa3 QPa QPO Qoz Qtb QbL Qao QBG.
Import QsL Qkt QU5 QjD QE6 QadW.
Import FrameIterationWork Qa4 QZ Qab Qcu Qex QJ QT.
Import QaX.
Import ffi.
Import QT QJ Qo3 QaMd QzF Qao Qa3 QZ QjD QCF Qcu QAx Qtp QbfR QZc.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yggn(fin:state 64 HostMemory.HostMemory)child rec parent prev:YFp fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232) ->Yg85 fin.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Cr.
exact(Yg8C fin parent sp cap H1 H7 H19 H20 H21 H22(fun q u args L C=>Yggm fin u q args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L C)).
Qed.
End QBQ.
Module QbfS.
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
Import QPP QTK SiteTracker QFg QeL QsL QjD QuO QzF Qmo QC5 QZ Qao QaG Qaq Qej QQ Qae QN QT QJ Qac Qab.
Import QSi Q4t QtH.
Import Qvg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yggo {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232/\Yl u parent 8=Yl e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(Yfs6 e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yg8 ds parent)by(apply(Yfs7 e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yl ds parent 144=panSem.Word rd)by(unfold Yl;rewrite Mem;exact R144).
assert(R216d:Yl ds parent 216=panSem.Word cp)by(unfold Yl;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfS5 ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YJj _ _ _ K Evds)|split;[|split];unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIC;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdIC;left;reflexivity)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfS6 ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YJj _ _ _ K Evds)|split;[|split];unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIC;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdIC;left;reflexivity)),Mem;reflexivity]].
Qed.
Theorem Yggp {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcE sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16/\Yl mid parent 232=Yl e parent 232/\Yl mid parent 8=Yl e parent 8) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232/\Yl u parent 8=Yl e parent 8.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg6A e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid&Hcap&Hbase).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yg8 x parent)by(apply(Yfs7 mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YrW x parent prev)by exact(YfSF mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6H sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfSB x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YJj _ _ _ K Evx)|split;[|split];unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIC;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdIC;left;reflexivity)),Memx;exact Hbase]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydm _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg6E a y parent ew(proj1 Ma)(YJj _ _ _ Ka Evx)Fr(YfS4 _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg6D y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfRi x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfRo _ _ _ _(YfRm _ _ _ Pa)Wy a0 H0). }
assert(K:YOz x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfS3 _ _ _ Ka Ky k I). }
split;[exact(YJj _ _ _ K Evx)|split;[|split];unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIC;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdIC;left;reflexivity)),Memx;exact Hbase]].
Qed.
Theorem Yggq {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcE sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16/\Yl mid parent 232=Yl e parent 232/\Yl mid parent 8=Yl e parent 8) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232/\Yl u parent 8=Yl e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yggo e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(Yggp e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End QbfS.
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
Import QN QJ Qcs Qaf QbA ProtectedGlobal.
Import string.
Import lemmas.
Import finite_map.
Import SourceSemantics.
Import asm.
Import QT QN QU Qa1 Qam Qax Qj4 QaA QbL Qet QdF QfD QcG QZ Qbd Qwv QsC QaO Qc5 QlV QaN QaI Qmk QxU QeR QkB Qao Qa6 QB5 Qft QvT.
Import MessageFields Qkb Qaa QaB.
Import alignment.
Import QRj Qnc Qaj QgM QQ QqM QbK Qhh QXQ QdC QcR Qab Qxn QbN Qa3 QaA1 QZE QXa Qf6 Qa2j QaA7 QaA6 Q86 QaA8 Qjs QHJ Qe8 Q2k QaA5 Qa9D Qbm QBC Qa57 QwZ QcZ QfD Qc2 QdM QaAB QM0 QNY QYT Ql3 Qko QIA Qpa QkC Qav Qfj Qcv QaS QLI Qbv Qcs.
Import Parameters.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP QrB Qao.
Import Qaa QZ QaG QlI Qex QaH QaF FrameIterationWork QJ Qab QmZ QaC.
Import Qdl Qbs QQ Qag ProtectedGlobal Qae Qad QY Qds Qn5 Qf6 QbK.
Import Qhy Qap Qaz Qam Qe8 QlM QaU QmL QmY QdM Qjh Qff QfX Qak QbD Qaq Qbj Qa9 Qac Qh0 Qft Qaf.
Import QeU Qmr Qbn Qaj Qmn Qnb Qej Qk1 Qbc Qmj Quw PlacedSites.
Import Qxh Qvg QvZ QgP Qty QcQ Qa6 Qc2 Qbm Qxd RunInvCont QvX.
Import QfP QqB SiteEm Qv7 Qwa Qwd Qxl QiH Qi7.
Import QvK Qws QpC Qvq Qwl Qv0 QiP Ql7 QmR Qo6 Qd2 Qwm.
Import Qr0 HandlerFam3 Qwb CoreSites2 QvR Qwh Qp8 Qus QrI Qow CoreSites3.
Import Qut Qhm Qbb QgS Qwp Qar Qax Qbw Qv3 QcV QbH SiteTracker.
Import Qwj QrP Qq6 QvJ QjF QuY Qj4 Qvp QeL Qq1 QrD Qku QwC Qv1 Qgc QeZ QaY Qwu Qo7 Qa1 QaD Qey QvG QnA QCg QCm Qrw QId QEJ QbV QIa Qea Qc7 QbI QG Qdr Qch Qfe QLn QGE QKY QLc QAw QdV QLh QLH QC4 QBI QDl Qhx Qdp QEy QfI QgF Qcb Qkn QG1 QF8 QGn QGD QCp Qye Qbe Qw8 Qyn QfV Qan QaW Qah QaJ QcC Qa7 QyI Qbp QvV Qxq QbJ Qcr QdT QjA Qeg Qur Qd8 QvN Qgg QDk QnS QcY QGq Qe9 QHy Qai QuP Qlo Qgv QdR QgN QHe Qoz QbF QGH Qf9 QfL QbP QhS QaK Qht QBg QAu QGw Qdo Qnm QK1 QIy QK9 Qvn QaA QwS QCX QGl Qjb QHb QHp QKL QbL Qet QdF QfD QcG Qwv QsC QaO Qc5 Qs0 QlV Qhh Qca Qm8 Qd5 Qck QDU Qzs QCl Qw5 QCr QGW Qp4 Qvw Qv2 QDy QHX QGX QIj QgM QHa Qcl QyH.
Import QD8 QCC QHY QJJ Qj0 QKa LowCells QKl QKm QJK QJQ Qjv.
Import Qbu QJe QKE QIZ QjV QDX QKU Qaw Qdy Qfd QLy QLp QKC QKy QqK Qpl QBD QLG QLF Qc4 Qfw QbG Qcq QcP Qas Qay Qf7 Qbk Qfn QkX QaV QhJ QKF QIk QcX Qxu QeN Qiy Qcg Qbg Qby Qu6 Qun QDZ QEU QwH QtL QGR QIp Qe3 Qwt Qwq Qeu Qel QdB QjQ Qf5 QDH QeF QGh Qj9 QxO QFq Qqu QbC Qat Qkv Qa0 Qbl QaT Qbh QFK Qy9 QFw Qau QaL Qcw QLw QhL Qgh Qir Qii QaM Qcz Qhg Qbx Qdm Qgy Qg4 QaX Qa5 QcT Qfc Qce QeK Qee Qfq Qc8 QeS Qdn Qdh QcH QgD Qfi Qgs Qg5 Qef Qhe Qde QeV Qiw QhB Qip Qib Qhq QiE Qhf QiG Qie QiJ QiB Qij QiK QiA QhO QhW Qfm QgX QiO QiQ QiC QiL QiY QiT QiU Qho Qgr QiZ QiR QcS Qim Qeq Qi1 QiM Qiq Qh9 Qia Qbo Qcx QeE Qi5 QbY QiI QhF Qjk Qb8 Qjd QeB Qid Qjg Qix Qjj Qjn Qi9 Qfz Qgd QcJ Qi3 QdW QdG QeW Qgt QfU Qe6 Qhi QaE QbO QdQ Qd4 Qa8 Qg9 Qjt Qhk QhE Qdi Ql1 Qg0 Qcj Qeb Qhp QhG QlU QhX Qno Qd1 Qxm QbB QLx QqP QKW Qy0 QgY.
Import panProps.
Import words alignment.
Import QLv QL0 QMe QLV QMV QNw QMk QM3 QFN QM5 QNx QM6 QNK QnX QNV Qyg QM4 QNv QNE Qm4 QMP QMO QNu Qju QjN Qhz Qbr Qk6 Qci QLU Qev Qqk Qkb Qda Qfx QaB QnL QgB QlK Qph Qkd QpJ QiN Qp3 QnQ QmP QmT Qdd Qbt Qi4 QeA QhR Qpo Qmc QqV Qpw QaN QgE QcW QpG QaI Qs7 Qs4 QaZ Qdx Qdb Qqg Qnn Qje Qgb Qr6 QrV Qqj Qtn Qtq Quo Qts QtA Qtx Qlv Qt4 Qsh QnU Qf8 Qtt QrW Qlg Qo4 Qq9 Qtd QrC Qn8 Qrv Qve Qr9 Qvb QvA QvB QvI Qup QqZ QlY QlJ Qps Qm1 Qm6 Qtw QBW Qtb QkU QzD QA2 QfT Qa4 QBy QAE QBX QCD QCY QL4 QMa QBG QMi Qk9 QMd QMF QNF Qkm Qj2 QNb QNT Qkt Qcd QdI Qc9 QhD Qf0 Qdc QcU Qn0 Qa3 Qgq QhT QpZ Qrx QrM QkB Qdz Qn4 QlZ Qge QtY QsD QCU QsR QsJ QtR QjY Qyf QwG QyL QeX QfB QxA Qul QOh QOa QNo QCB QCq QNL QNU QrX QMG QMf Qt1 QNM Qvk QlG Qd9 QBV QsG Qr5 QOi QtE.
Import Parameters SourceSemantics.
Import option.
Import QNc QxX QMC Qcf QLP QLC QK5 QKg QDF QLl QwZ QrL Qba QI9 QE1 QEx QLB QcZ QBL QNa Qe7 Qqb QBf QkR QFt QJ8 QMN QNk Qxt QAa QAL QHW QMb Qfc Qeq Qvk Qa7 QlG QtE QOj Qks Qh5 QmM Qhl Qnk Qof Qog QkM QgQ Qdj QdN Qes Qj7 Qhu Qj8 QiV QgJ Qoc Qjq QnD Qoh Qfu Qh7 Ql0 Qnx Qoi Qoj QnE Qgl Qhr Qd6 QeM Qpc Qe2 Qmw Qh3 Qlj QnP Qo2 Qna Qli Qm0 QkS QjC Qqz QsK Qp0 Qor Qzl QnT Qyr QmQ QuS Qfl QEb QxW QGC QGP QGQ QGV QGp QGt QOr Qwc QAM QcS QA8 QAv QzP QxR QJx QOw.
Import QOb QtC Qq4 Que Qo3 QNW LinRel QHc QD6 QGS QIf LinDom.
Import QHE QJ1 QNN QOK QEw QAT QLR QrX.
Import ZArith.
Import QAy Qf2 Qym QIB QIC QEW QJy QKG QLd QqD Qys QFT.
Import QdK QuE QyT QDL QMW QL6 RmdEffect ShaEffect.
Import QOL QOx QM1 QtE Qwc QAM QcS Qyg QFo QIM QIu Qsq QMS QN1 QtW QE3 Qx8 QI0 Qvj QvC QID QI1 QNy QLD QNm QIJ QN2 QNl QN3 QJs QOu QMh QyK QK3 QOt QCy QN9 QNC QOM Qxv QCJ QOD QON QNf QOV QHP QO0 QzA QOO.
Import QxX Qko Qrw Qku QcV SiteTracker Qey Qj0.
Import QdN Qs2 Qwo QpB QqH Qes Qae QaL QoE Qek Qe2 QeM QZ Qeg Qur Qa2 Qav QbA Qd2.
Import Classical.
Import QDB Qlp Qec QbL Qkm Qo3.
Import Qcr Qr5 Qan Qv8 QHQ QOW Qbl QKo QJl QDD Qb0 Qbv QL7 Qby QOk QDY QIR QOl QH0 QEr Qjm Qx7 QwJ QCO QxH.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qg7.
Import QRu QNd QQ6 QMj QdO QOU QOJ QO7 Qj1 QNe QAQ QHU Qau QbU QcP QbG Qbi Qcy QcN QP6 QOg Qbk Qfl QaK QkY QIe QKw QGL Qez Qa7 QDN QQy QAq QF7 QQ0 QDS QL5 QB7 QrE Qat QQE QKX QR8 Qbh Qfk Qlc QKh QPq QJw QMq QtM.
Import QQJ QR2 QbC QSg QSz QPR QOv QMU QDe QMx QRJ QSL QMn QSe QoK QQ1 Qit Qsx QSf QSM QKP Qw9 QSo Qpt Qsj QmE QTq QSP QSI QSC Qxr QeK QaT Qc8 Qa0 QxW QTx QDO QOm Qu3 QeG QTH QFL QII QGU QTI QjN QCF QRz Q7X QU0.
Import Qxv QIt QDR Q6v QdK QdP QeX Qf9 QyK QSm Qck QAr Qko Qrw QQD Q76 Qdu QfM QpN QAJ QSU QRU QIv Qzt QsB QaE Qng Qas QaL QRF Qb5d Q9P QSD Qil Q0M Q51 Qbu Q9F Qb5e Qb5f QCc QQn Qdb QaM QbDl Qcf Q6Y Q82 QsL QjD QaO Q6i QCJ QkW QlI.
Import Qdl ProtectedGlobal.
Import Qds Qhy QmL QmY QdM QfX Qa9 Qf6 Qn5 Qmn Qej.
Import Qxh QgP QlM Qnb QmZ Qa2 Qmr Qty QcQ Qxd RunInvCont QqB Qxl QiH Qws.
Import SiteEm Qvq Qv0 QiP Ql7 QmR Qo6 Qav Qd2 Qwm PlacedSites Qmj Qr0 HandlerFam3 Quw Qwb Qvg CoreSites2 QvR Qwh Qus QrI QgS QvZ QvX QfP Qar Qax Qbw QcV QbH SiteTracker Qwj QrP Qq6 QvJ QjF Qe8 Qh0 Qbc Qwa Qv7 Qi7 QvK QuY Qj4 Qft Qvp Qwd Qc2 Qow Qa6 QeL Qq1 QrD Qku QwC Qv1 Qgc QeZ QaY QaP QrB Qwu Qo7 Qhm Qbb Qwp Qv3 Qwl QpC CoreSites3 Qut QbA Qey QvG.
Import QG QT QN QQ QbK QZ QfG Qeo Qt6 QaG Qcd QaH QJ Qaf Qj2 Qa4 Qb6 Qap Qaz QaR Qca Qbm QqX QKf Qab QaD QaA Qak QU QaC.
Import Qqr QaF Qk1 Qff Qao Qaa QsQ QbT FrameIterationWork Qkr QaB QMp Qaj Qbd QeU.
Import QJ2 QdE Qzp QrA QY Qgj QlE QaZ QfK Qex QNB Qnp Qy1 Qam Q8i QuJ Qag QfB Qa1 Qcu QaU Qzw QjJ QcB Qkq QaQ Qbs Qae Qad QaV QbJ Q90 Q7R Q2I QQ2 Qb9 Qcs Qjh Qp8 QnA QcF QOP Q6I Q9o QTo Qpz Qac Qaq QbD Qbn Qka Qbj.
Import QQn Q91 QbRD Q8e Q7Y QCc QdK Q92 Q8m Q9j Qhw QOP QfM QSm Qub Qd5.
Import QbRE QR5 QQ2 QAr QmL QgP QIv.
Import QTK QEO QC5 Qej QeU QbK QdS Qsd QcZ Qbr QSi QdM.
Import Qb9 Qbd Qeo QkW QlI Qex QaH QaF FrameIterationWork Qab.
Import QaI QaA QaZ Qap Qaz Qh4 Qnc Qa2 QaO QaN QbZ Q9t Qpm QpB QA6 QxY Q8n Qsy Qek QuX Qaks QBx QBm Qlk QaDD QcG Qdb QFg Q48 QUm QbEg QbRH QlW Qq0.
Import SiteEm Qvq Qv0 QiP Ql7 QmR Qo6 Qd2 Qwm PlacedSites Qmj HandlerFam3 Quw Qwb Qvg CoreSites2 QvR Qwh Qp8 Qus QrI QgS QvZ QvX QfP QaU Qar Qax QbH Qwj QrP Qq6 QvJ QjF Qe8 Qh0 Qbc Qwa Qv7 Qi7 QvK Qak Qaj QuY Qj4 Qft Qvp Qwd Qow Qa6 QeL Qq1 QrD Qku QwC Qv1 Qgc QeZ QaY QrB Qwu Qo7 Qhm Qbb Qwp Qv3 Qwl QpC CoreSites3 Qa1 QaD Qut QbA Qey Qcs QvG QnA QCg QCm QcV Qr0 Qrw Qko QAy QFN Qvk Qf2.
Import Qym QIB QxX QD6 QGS QIf LinDom LinRel QHc QfL QDF QIC.
Import QbRG QEw.
Import QPP QRF QsL Qyh QU Qta QaG Qaa Qao Qbm QZ SiteTracker QbQz QJ QQ QT QN QY Qac Qbu Qcl Qc2 QzF ProtectedGlobal.
Import QaP QWb QJ3 QbE QbRI QbRJ QbRK QbRL QbR2 QbRM QbRN QzL QtH QbRO QbRP QH5 QuO Qbw QbRQ QbRS Qmo QB6 QRo QbRT Qwe QbRF Qh8 QMv QrA QdH QdD QMc QuJ Qzp Qwg Qcn QaK Qml QcC QaW Qc9 QbF Qbq QqC Qaq Qav QaX QdV QS7 QdI Qny Qbx QfW QTw Qjm QD0 QdE QcR QbT QFv QeX Qf9 Qeg QlX Qag Qck QnW QDP QjD Qba Qk4 QcE Qb7 QvV Qah Qaw Qai.
Import QbJ Qam Qad Q7S QSA Qbj Qbn QQo QJi Qae Q6o Q68 QbMi QbKn QbRU QXi QbRW QcQ QaV QbRX QbRZ QjM Q4t Qcu Qw2.
Import ffi.
Import QT QN QY QJ Q1t Qo3 QuM QAp QlW QDP Qaf QaMd QzF QbRa QPW QWx QQ Qao Qih QbN Qba Qa3 QaO Qam QaI Qt7 QZ QBm QjD Qcf QCF Qcu QAx QAf Qxv QaY.
Import Qag SiteTracker QaZ QZc QaB.
Open Scope N_scope.
  Fixpoint ends_push(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "stack_push") |Seq _ b=>ends_push b|If _ a b=>ends_push a&&ends_push b|Dec _ _ _ a=>ends_push a|DecCall _ _ _ _ a=>ends_push a|_=>false end.
Section EndsPush.
Context {F:Type}(root:prog 64)(fin:state 64 F)(parent sp:word 64).
Hypothesis Site:forall u args z,lreach root fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yl z parent 16=panSem.Word(sp+n2w 1)%w.
Theorem Yggr(x:prog 64*state 64 F):lreach root fin(fst x)(snd x) ->ends_push(fst x)=true ->forall w,evaluate x=(None,w) ->Yl w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros R Q w E.
assert(Go:forall q u,lchild p s q u ->ends_push q=true ->forall w',evaluate(q,u)=(None,w') ->Yl w' parent 16=panSem.Word(sp+n2w 1)%w).
{ intros q u C Qq w' Eq;exact(IH(q,u)(YOh _ _ _ _(Ytz _ _ _ _ C))(lrs _ _ _ _ _ _ R C)Qq w' Eq). }
clear IH;destruct p;cbn[ends_push]in Q;try discriminate Q.
all:lazymatch type of E with|evaluate(Dec ?x ?sh ?e ?a,_)=_=>pose proof E as E0;destruct(YdW _ _ _ _ _ _ E)as(val&u&V&Ea& ->);rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite ?fix_clock_evaluate in E0;rewrite V in E0;destruct(bool_decide _)eqn:S in E0;[apply bool_decide_spec in S|discriminate E0];exact(Go a(set_var x val s)(l_dec x sh e a s val V ltac:(first[exact S|exact(eq_sym S)]))Q u Ea) |evaluate(Seq ?a ?b,_)=_=>destruct(Ya2 _ _ _ _ E)as(m&Ea&Eb);exact(Go b m(l_seqr a b s m Ea)Q w Eb) |evaluate(If ?g ?a ?b,_)=_=>apply Bool.andb_true_iff in Q as[Qa Qb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;destruct(eval s g)as[[[wd]| | ]|]eqn:G;try discriminate E;pose proof(l_branch g a b s wd G)as C;destruct(negb _)in C,E;[exact(Go a s C Qa w E)|exact(Go b s C Qb w E)] |evaluate(DecCall ?k ?sh ?f ?args ?a,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E;destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2;destruct(evaluate(a,_))as[r' last]eqn:Body in E;injection E as -> <-;exact(Go a _(l_cont k sh f args a s b ls rt val z(ex_intro _ vs(conj A(conj L Ck)))Run ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)]))Q last Body) |evaluate(panLang.Call ?o ?f ?args,_)=_=>destruct o as[[d h]|];[|discriminate Q];destruct d;[discriminate Q|];destruct h;[discriminate Q|];apply bool_decide_spec in Q;subst f;exact(Site s args w R E)end.
Qed.
End EndsPush.
End EndsPush.
Module QbfT.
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
Import QT QU Qj4 QbL QZ QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qc2 QNY QYT Qko QkC.
Import Parameters.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QeU Quw PlacedSites.
Import Qa6 Qc2 Qbm RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import QbL Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QCF QRz.
Import Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qc2 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QQ QZ QfG QaH QJ Qa4 QaR Qbm Qab QU.
Import Qao FrameIterationWork QeU.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import SiteTracker.
Import Qub QQ2 QeU.
Open Scope N_scope.
  Theorem Yggs {F} (s t:state 64 F)ev base capacity sp ret:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 8=panSem.Word base ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word capacity ->w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n capacity<=w2n ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yl t ev 8=panSem.Word base/\Yl t ev 232=panSem.Word capacity/\Yl t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Gap Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycn _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUs _ _ _ s t sp _(Ye4 s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUs _ _ _ x u capacity _(Ye4 x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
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
destruct(YbUy y v ev base sp capacity ret M Fr Ev Base Cap S Gap Room Wid Body)as(Gl&Slot&C' &H).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
split;[exact(eq_trans Globals Gl)|unfold Yl in*;rewrite Mem;auto].
Qed.
  Lemma Yggt {F}(x z:state 64 F)args body ls rt rv ev base sp cap:mapped x ->YH ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->Yl x ev 8=panSem.Word base ->Yl x ev 16=panSem.Word sp ->Yl x ev 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n ev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->globals z=globals x/\Yl z ev 8=panSem.Word base/\Yl z ev 232=panSem.Word cap/\Yl z ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev B S C Room Lim Gap Enter Run.
destruct(YEj x args body ls rt(proj1 M)Enter)as(-> &Width).
exact(Yggs(set_locals ls(dec_clock x))z ev base cap sp rv M Fr Ev B S C Room Lim Gap Width Run).
Qed.
End QbfT.
Module QbfU.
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
Import QJ QT Qao ProtectedGlobal QcF Qko SiteTracker QZ.
Import panSem.
Import Qko Qdu QpN.
Import QRU QQ2 QT Qac QZ ProtectedGlobal Qas Qae Qab Qao.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QcF Q2I QJ.
Import SiteTracker QsL QjD QCJ.
Import lemmas.
Import QT Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ Qac Qej.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import alist.
Import QT QZ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Qae Q2I QQ2 QcF Qac.
Import extra.
Import Qub.
Import QQ2.
Import QPP QTK SiteTracker QFg QeL QsL QjD QzF QZ Qao Qej Qae QT QJ Qac Qab.
Import QtH Qko QkC.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qac.
Import Qej Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import Qkm Qo3.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QCF QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz QzF ProtectedGlobal.
Import QaP QtH QRo Qh8.
Import Qeg.
Import Q7S Qae QbRZ Qac Qbq QaR QaH Qbz Qa3 QPa QPO Qoz Qtb QbL Qao QBG.
Import QsL Qkt QU5 QjD QE6 QadW.
Import FrameIterationWork Qa4 QZ Qab Qcu Qex QJ QT.
Import QaX.
Import ffi.
Import Qo3 QaMd QzF QjD QCF Qcu QAx.
Import QJ ProtectedGlobal.
Import QT Qj4 QbL QZ QsC Qmk Qao Qa6.
Import MessageFields.
Import Qab Qa3 Qa2j QaA7 QaA6 QwZ.
Import SiteTracker.
Import QbfS EndsPush QbfT Qtp.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yggu {F}(s z:state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,s)=(None,z) ->exists vs b ls rt v u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\clock s<>0/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\z=set_locals(locals s)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]u]eqn:Run;[destruct r0 as[| | | |v|tag exn|evt]|];try solve[discriminate E];try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E].
destruct(bool_decide(shape_of v=rt))eqn:Sv in E;cbn[negb]in E;[|discriminate E].
injection E as<-;exists vs,b,ls,rt,v,u;auto.
Qed.
  Theorem Yggv(fin:state 64 HostMemory.HostMemory)child rec parent prev:YFp fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrW mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232/\Yl mid parent 8=Yl fin parent 8) ->exists sp cap,Yl fin parent 16=panSem.Word sp/\Yl fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\ forall u args z,lreach(Yh guestFn_finish_child)fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yl z parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Cr.
exists sp,cap;split;[exact H19|split;[exact H20|split;[exact H21|]]].
intros u args z L E.
destruct(Yggq fin u _ args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L ltac:(split;reflexivity))as(Act&K16&K232&K8).
pose proof(path_mapped _ _ _ _ H1(Yaa _ _ _ _ L))as Mu.
destruct(Yggu u z _ args E)as(vs&b&ls&rt&v&u' &A&Lk&Ck&Run& ->).
destruct(Yggt u u' args b ls rt v parent base sp cap Mu H7 Act ltac:(rewrite K8;exact H18)ltac:(rewrite K16;exact H19)ltac:(rewrite K232;exact H20)H21 H22 H23(ex_intro _ vs(conj A(conj Lk Ck)))Run)as(_&_&_&Hh).
exact Hh.
Qed.
End QbfU.
Module QbfV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfB QZ QD8 QU QaB QaZ QbfU QJ Qab Quu QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yggw:prog 64:=panLang.Call(Some(Some(Local,strlit "csnap"),None))(strlit "state_snapshot")[].
Definition Yggx f:prog 64:=panLang.Call(Some(None,None))f[Var Local(strlit "target")].
Definition Yggy:=Seq(Yggx(strlit "destroy_storage")) (Seq(Yggx(strlit "mark_account_created"))(Yggx(strlit "increment_nonce"))).
Lemma Yggz(s u:S)m:code s=Yi ->Ya s(strlit "cm")m ->evaluate(Yggw,s)=(None,u) ->Yj u=Yj s/\Ya u(strlit "cm")m.
Proof.
intros C Cm Call.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite evaluate_eqn in Call;cbn[Yggw evaluate_body OPT_MMAP]in Call;rewrite C,Fn in Call.
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(panLang.Return _,_))as[[r|]z]eqn:Run;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
rewrite(return_state _ _ _ _ Run);split;[reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm.
Qed.
Lemma Ygh0(s z:S)m ca:code s=Yi ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->evaluate(YggG,s)=(None,z) ->exists x last,reached YggG s Yggy x/\Yj x=Yj s/\ Ya x(strlit "target")ca/\evaluate(Yggy,x)=(None,last) /\Yj z=Yj last.
Proof.
intros C Cm Cell Run.
change(YggG)with(Seq Yggw(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))Yggy))in*.
destruct(Ya2 _ _ _ _ Run)as(u&Snap&Rest).
destruct(Yggz _ _ _ C Cm Snap)as(Eq&M).
destruct(YdW _ _ _ _ _ _ Rest)as(v&last&Arg&Body& ->).
destruct(YZ2 _ _ _ _(Ybg _ _ _(n2w 32)M)Arg)as(w& -> &Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem.
unfold Yl in Cell;rewrite Cell in Mem;injection Mem as<-.
exists(set_var(strlit "target")(ValWord ca)u),last;split.
- eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Snap)]|].
exact(dec_run _ _ _ _ _ _ Arg eq_refl).
- split;[exact Eq|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Body eq_refl)]].
Qed.
Lemma Ygh1(s t:S)f key body ca:code s=Yi ->FLOOKUP Yi f=Some([(key,One)],(body,One)) ->Ya s(strlit "target")ca ->evaluate(Yggx f,s)=(None,t) ->exists en last ret,reached(Yggx f)s body en/\Yj en=Yj s/\ Ya en key ca/\evaluate(body,en)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\Ya t(strlit "target")ca.
Proof.
intros C Fn H Call.
destruct(Yggu _ _ _ _ Call)as(vs&b&ls&rt&v&u&Args&Lookup&Clock&Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite H in Args;injection Args as<-.
assert(Entry:QJ.entry_call s f[Var Local(strlit "target")]b ls rt).
{ exists[ValWord ca];split;[cbn[OPT_MMAP eval];rewrite H;reflexivity|auto]. }
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
lazymatch type of Lookup with context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T in Lookup end.
injection Lookup as<- <- <-.
eexists _,u,v;split;[eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]|].
split;[reflexivity|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];change(FLOOKUP(FEMPTY|+ (key,ValWord ca))key=Some(ValWord ca));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Run(conj eq_refl H))]].
Qed.
End QbfV.
Module QbfW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qyp QbfB QbfV QZ QT QU QaZ Qaf QJ Qab QY QN QbfC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygh2(s:S)ca body(u v:S):Prop:=reached(Yh guestFn_start_child)s body u/\Ya u(strlit "addr")ca/\ exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).
Definition creation_trace(s:S)ca z:Prop:=exists a b c d e f,Yj a=Yj s/\Ygh2 s ca(Yh guestFn_destroy_storage)a b/\ Yj c=Yj b/\Ygh2 s ca(Yh guestFn_mark_account_created)c d/\ Yj e=Yj d/\Ygh2 s ca(Yh guestFn_increment_nonce)e f/\ Yj z=Yj f.
Theorem Ygh3(s t:S)m ca r:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yl s m 32=panSem.Word ca ->Yq7 r ->evaluate(Yh guestFn_start_child,s)=(r,t) ->exists z last,Y9Q s z/\creation_trace s ca z/\reached(Yh guestFn_start_child)s YVh z/\ evaluate(YVh,z)=(r,last) /\Yj t=Yj last.
Proof.
intros C Cm Kind Cell Flow Run.
destruct(YggH s t m r C Cm Kind Flow Run)as(z&last&Site&M&Init&Guard&Rest&End).
exists z,last;split;[exact(YggI _ _ Kind Init)|split;[|auto]].
destruct(Ygh0(set_var(strlit "csnap")(ValWord(n2w 0))s)z m ca C M Cell Init)as(x&fin&At&Eq&Target&Writes&Out).
pose proof(reached_trans _ _ _ _ _ _ Site At)as W.
destruct(Ya2 _ _ _ _ Writes)as(y&Delete&More).
destruct(Ya2 _ _ _ _ More)as(w&Mark&Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(Ygh1 x y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca(YJ _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(Ygh1 y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca(YJ _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c&d&v' &Q&D&Adr&Mk&E&Tw).
destruct(Ygh1 w fin(strlit "increment_nonce")(strlit "addr")(Yh guestFn_increment_nonce)ca(YJ _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e&f&v'' &R&F&Arg&Inc&G&_).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(reached_trans _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End QbfW.
Module QbfX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfA QXM QgL QwQ QbfQ Qyp QbfB QHA QbfW Qb3 QDp QEj Qas QT QaF QaE QQ Qa9 Qac QJ Qab Qaj QY QN Qat Qdf QG QbW Qao Qm2 Qy3 Qhh QZ QU QJn QbfC QbfN Qbbq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Lemma Ygh4(x y:S)ca:Yj y=Yj x ->Tables x ->Key x ca ->Tables y/\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(Yef x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yci x y bs tx msg fence first ca(Ya4 x y _ _ _ _ _ Eq)K).
Qed.
Definition Ygh5(h:S)second(en:S)ca o(last t:S) (r:option(result 64)):Prop:=exists after ev rec sender sp fp m fin,Yj fin=Yj last/\ Yj t=Yj fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ Yq7 o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\YiW en YfT/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl after ev 168/\Yl en m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaC after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YcG bs sender/\Ycj en bs tx msg fence first ca/\ ~YcG bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ Yggc bs tx msg fence first after ev rec.
Theorem Ygh6 input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca c endmark e f z last o,Ygh5 h second en ca o last t r/\Y9Q en z/\Y1i en c/\reached(creation_body second)h(Yh guestFn_start_child)en/\ reached Yz d(Yh guestFn_mark_account_created)c/\ mapped c/\Tables c/\Key c ca/\YNe en c bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory c a=memory en a) /\ (forall a,YC msg 176 a ->memory c a=memory en a) /\ Ygh2 en ca(Yh guestFn_mark_account_created)c endmark/\ Yj e=Yj endmark/\Ygh2 en ca(Yh guestFn_increment_nonce)e f/\ Yj z=Yj f/\reached(Yh guestFn_start_child)en YVh z/\ Yq7 o/\evaluate(YVh,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(Yggi s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)as(x&ev&rec&ca&sender&sp&fp&m&en&fin&o&Facts).
pose proof Facts as(_&_&At&Next&Flow&Run&Cm&Kind&_&_&_&_&_&_&Low&_&_&_&Gl&_&Cell&_&_&Outside&_&_&_&T&_&K&_).
pose proof(Yggj x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(Ygh3 en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc& (a&b&c&v&e&f&A& (Del&_&ret&Done) &B&Mark&E&Inc&F) &Guard&Rest&Exit).
destruct(Ygh4 en a ca A Te K)as(Ta&Ka).
destruct(YggX input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Site(reached_trans _ _ _ _ _ _ Dispatch Del)Eq Layout(path_mapped _ _ _ _ Me Del)Ta Ka SK Before After Done)as(Tb&Kb&Step&High&Msg).
destruct(Ygh4 b c ca B Tb Kb)as(Tc&Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(YggL a b guestFn_destroy_storage ret(proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl)Done k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark)) (conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(YEN en a c _ _ _ _ _ _(YEN a b c _ _ _ _ _ Step _)).
+exact(YtW en a _ _ _ _ _(f_equal Yx A)(f_equal memaddrs A)(f_equal be A)).
+exact(YtW b c _ _ _ _ _(f_equal Yx B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End QbfX.
Module QbfY.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeF QaC QaD QgL Qb3 QbfE QYl QZ QT QU QQ Qab Qaj Qkf QDq Qat Qdf Qau QaT Qae QbC Qa0 QcN QaA Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yec 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YUG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Ycj s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->R t/\Ycb s t bs tx msg fence first/\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\forall a,YC msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yp5 in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybq s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=Word(Yq stored))in Stored;change(Yl s tx 56=Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(Yl4 s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yl en tx 56=Word(Yq row))by(change(Yl(Yj en)tx 56=Word(Yq row));rewrite Entry;exact Cell).
pose proof(Yef s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yij s en hp row(f_equal(@memory 64 F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgUA en bs tx msg fence first addr created_row hp row(Yci s en bs tx msg fence first addr(Ya4 s en _ _ _ _ _ Entry)Safe)Member eq_refl Ce Pe(proj1 RowE))as Query.
destruct(YggO en fin bs pl rows n bo arr tx log builder msg fence first hp created_row row addr(n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi Query Me T K V Body)as(Last&Frame).
split.
- exact(Yef fin(empty_locals mid)bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)Last).
- split.
+intros X RX.
pose proof(Ya4 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf0t en(Yq row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf0w en fin bs tx msg fence first created_row(Yq row)addr(n2w 1)value O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post&_).
exact(Ya4 fin(empty_locals mid)bs tx msg fence first Exit X(Yd3 fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
+split.
{ intros a High;change(memory(Yj mid)a=memory(Yj s)a).
rewrite Exit,<-Entry;exact(YM3 en fin hp row addr(n2w 1)value(proj1 RowE)Pe Hi Me T K V Body a High). }
intros a Own.
assert(CellIn:YC fence(w2n first-w2n fence)a)by(unfold YC in*;lia).
change(memory(Yj mid)a=memory(Yj s)a).
rewrite Exit,<-Entry.
exact(Frame fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))CellIn).
Qed.
End QbfY.
Module QbfZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfA QXM QgL QbfQ Qyp QbfB QbfW Qb3 QDp Qas QT QaF QaE QQ Qa9 Qac QJ Qab QY QN Qat Qdf QG QbfY QbfX QU QJn QbfC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem Ygh7 input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca e f z last o,Ygh5 bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y9Q en z/\Y1i en e/\ reached(creation_body second)h(Yh guestFn_start_child)en/\ reached Yz d(Yh guestFn_increment_nonce)e/\ mapped e/\Tables e/\Key e ca/\Ycb en e bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory e a=memory en a) /\ (forall a,YC msg 176 a ->memory e a=memory en a) /\ Ya e(strlit "addr")ca/\(exists ret,evaluate(Yh guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\ Yj z=Yj f/\reached(Yh guestFn_start_child)en YVh z/\ Yq7 o/\evaluate(YVh,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(Ygh6 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Path Eq Layout SK Before After M Loss)as(en&ca&c&v&e&f&z&last&o&Init&Loc&Keys&Reach&_&Mc&Tc&Kc&Step&High&Msg& (_&Addr&ret&Mark) &E& (Visit&Arg&Run) &F&Guard&Flow&Tail).
destruct(YUG c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&Words).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ygh4 bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(YggL c v guestFn_mark_account_created ret(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce) (conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(Ya4 v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption||reflexivity.
Qed.
End Entry.
End QbfZ.
Module Qbfa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfA QXM QgL QbfG QbfK QwQ QbfX Qyp QbfZ QbfB Qb3 QDp Qez Qas QT Qan QaF Qzm QaE QQ Qa9 Qac Qai QJ QaV Qab QY QN Qat Qdf QG QJn QEK QbfC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem Ygh8 input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o,Ygh5 bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y9Q en z/\Y1i en z/\ (forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory en a) /\ reached(creation_body second)h(Yh guestFn_start_child)en/\ Tables z/\Key z ca/\Ycb en z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory en a) /\ reached(Yh guestFn_start_child)en YVh z/\ Yq7 o/\evaluate(YVh,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Ygh7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Route Eq Layout SK Before After M Loss)as(entry&ca&e&f&z&last&o&Init&Loc&Keys&Reach&At&Me&Te&Ke&Pass&High&Msg&Arg& (ret&Run) &F&Guard&Flow&Tail).
pose proof(YaP _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(YggW input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret D(reached_trans _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Message&Scratch&Body&End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&B&_).
destruct(Yk2 input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(YggQ en fin bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)as(New&Idx&Fields&All&Keep&Hi&Words).
pose proof(eq_trans F End)as Final.
destruct(Ygh4 bs pl rows n bo arr tx log buf msg fence first fin z ca Final(conj New(conj Idx(conj Fields All))) (Yci en fin _ _ _ _ _ _ Keep Kc))as(Tz&Kz).
exists entry,ca,z,last,o.
split;[exact Init|split;[exact Loc|]].
assert(Sp:forall sp,FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp)).
{ intros sp H;rewrite Keys;[exact H|cbn[frame_keys List.map List.In];auto 8]. }
split.
{ destruct Init as(x&ev&rec&sender&sp&fp&m&fin0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Gl&_).
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(apply Sp;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(YggL en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit)) (or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros sp H q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch sp(Sp sp H))q Low Above);exact(High q Low). }
refine(conj Reach(conj Tz(conj Kz(conj _(conj _(conj Guard(conj Flow Tail))))))).
- intros X H;exact(Ya4 fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros a In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption||reflexivity.
Qed.
End Entry.
End Qbfa.
Module Qbfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfA QXM QgL QbfD QJn Qbfa QbfC QbfX QbfB Qb3 QDp Qas QZ Qhh QU Qan QaF Qaa QEK QaE QQ Qa9 Qac Qai QzQ QJ Qab QY QN Qat Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycj x bs tx msg fence first ca).
Theorem Ygh9 input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygg7 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o m,Ygh5 bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\ Y9Q en z/\Y1i en z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Ya z(strlit "contract_address")ca/\YiW z(strlit "csnap"::YfT) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ scratchStart<=w2n m/\w2n m+176<=dimword 64/\ (forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yl z m 32=panSem.Word ca/\ reached Yz d YVh z/\ Tables z/\Key z ca/\Ycb en z bs tx msg fence first/\ (forall a,YC msg 176 a ->memory z a=memory en a) /\ Yj t=Yj last/\ ((exists x,r=o/\o=Some(Exception(strlit "EvmErr")x) /\Yj last=Yj z) \/ (exists v depth w,r=Some(panSem.Return w) /\o=Some(panSem.Return v) /\Yl z m 128=panSem.Word depth/\w2n depth<=1024/\ reached Yz d Yfj z/\evaluate(Yfj,z)=(o,last))).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss.
destruct(Ygh8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower D Site Route U P Time Floor Eq Layout SK Before After M Loss)as(en&ca&z&last&o&Init&Loc&Keys&Hi&At&T&K&Keep&Words&Guard&Flow&Run).
pose proof Init as(x&ev&rec&sender&sp&fp&m&fin&Back&Out&Result&_&_&_&_&Cm&Kind&Ca&_&_&_&_&Scalars&Low&Start&Room&_&Gl&_&Target&_).
assert(Ptr:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(High:forall a,w2n m<=w2n a ->memory z a=memory en a)by(intros;apply(Hi m Ptr);lia).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Route At)Guard)as G.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Guard)as Mz.
pose proof Loc as(Snap&Names).
exists en,ca,z,last,o,m.
split;[exact Init|split;[exact Loc|split;[exact Keys|]]].
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfT List.map List.In];auto 8);exact Ca|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
pose proof(w2n_lt sp)as Bound.
split;[lia|split;[lia|split;[exact High|]]].
split.
{ unfold Yl;rewrite High;[exact Target|rewrite Yo by lia;lia]. }
refine(conj G(conj T(conj K(conj Keep(conj Words _))))).
split;[exact(eq_trans Out Back)|].
destruct(YggK en z last m o(proj1 Mz)Loc Cm Flow Run)as[Bad|(v&dep&Ret&Cell&Depth&Next&Tail)].
- destruct Bad as(x0&Err&Same).
destruct Result as[(v&w&V&_)|(ex&_&R)];[rewrite Err in V;discriminate|].
left;exists x0;auto.
- destruct Result as[(rv&w&_&R)|(ex&X&_)];[|rewrite Ret in X;discriminate].
right;exists v,dep,w;split;[exact R|];exact(conj Ret(conj Cell(conj Depth(conj(reached_trans _ _ _ _ _ _ G Next)Tail)))).
Qed.
End Entry.
End Qbfb.
Module Qbfc.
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
Import QdF QlV QCl Qhh QT QU QaY QzQ QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YghA {F} root(start caller endcall:state 64 F)m rv:code caller=Yi ->Ya caller(strlit "cm")m ->Ya caller(strlit "kind")(n2w 2) ->reached root start Yfj caller ->evaluate(Yfj,caller)=(Some(panSem.Return rv),endcall) ->exists en opened frame ready,reached root start(Yh guestFn_frame_open)en/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\Yj en=Yj caller/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\ reached root start Ynz ready/\Yj ready=Yj opened/\locals ready=locals caller/\ evaluate(Ynz,ready)=(Some(panSem.Return rv),endcall).
Proof.
intros Cc Cm K At Run.
change(evaluate(Seq(discard "frame_open" Y56)Ynz,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y56)Ynz)caller)in At.
destruct(Yrk _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y56 p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y56 extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,YaeG in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready.
exact(conj Reach0(conj eq_refl(conj eq_refl(conj eq_refl(conj Call(conj(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))(conj eq_refl(conj eq_refl Rest)))))))).
Qed.
End Qbfc.
Module Qbfd.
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
Import QZ Qhh QT QU QQ QJ Qaj Qm4 QN.
Open Scope N_scope.
  Theorem creation_resume_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdA7 R fs_ok)(s t:state 64 F)rec ret:R Ynz s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiW s(strlit "csnap"::YfT) ->evaluate(Ynz,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\ (forall m,Ya s(strlit "child_mark")m ->Yl entry rec 48=panSem.Word m) /\ (forall m,Ya s(strlit "out_start")m ->Yl entry rec 72=panSem.Word m) /\ (forall m,Ya s(strlit "out_size")m ->Yl entry rec 80=panSem.Word m) /\ (forall m,Ya s(strlit "contract_address")m ->Yl entry rec 88=panSem.Word m) /\ (forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yl entry rec k=Yl s rec k) /\(forall a,~YKi rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold Ynz in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YaxQ in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YKh,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YKh ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YKh List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfT List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YKh)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate] |apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YKh u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 88 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
Theorem YghB {F} root(start s t:state 64 F)rec ret:reached root start Ynz s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiW s(strlit "csnap"::YfT) ->evaluate(Ynz,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\ (forall m,Ya s(strlit "child_mark")m ->Yl entry rec 48=panSem.Word m) /\ (forall m,Ya s(strlit "out_start")m ->Yl entry rec 72=panSem.Word m) /\ (forall m,Ya s(strlit "out_size")m ->Yl entry rec 80=panSem.Word m) /\ (forall m,Ya s(strlit "contract_address")m ->Yl entry rec 88=panSem.Word m) /\ (forall k,k=0 \/k=8 \/k=16 \/k=40 ->Yl entry rec k=Yl s rec k) /\(forall a,~YKi rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof. exact(creation_resume_marks_R(reached root start)(YdA8 root start fs_ok)s t rec ret). Qed.
End Qbfd.
Module Qbfe.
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
Import Qbfc Qbfd QZ Qhh QT Qa2 QU Qc5 QQ Qm8 QzQ QJ Qab Qaj Qm4 QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YghC {F} root(start z t:state 64 F)m ca ev rec sp ret:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->YiW z(strlit "csnap"::YfT) ->Ya z(strlit "child_mark")sp ->Ya z(strlit "out_start")(n2w 0) ->Ya z(strlit "out_size")(n2w 0) ->Ya z(strlit "contract_address")ca ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->reached root start Yfj z ->evaluate(Yfj,z)=(Some(panSem.Return ret),t) ->exists en opened child cr entry final out,reached root start(Yh guestFn_frame_open)en/\Yj en=Yj z/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\Yjk entry cr ev rec(n2w 2)m/\ Yl entry cr 48=panSem.Word sp/\Yl entry cr 72=panSem.Word(n2w 0) /\ Yl entry cr 80=panSem.Word(n2w 0) /\Yl entry cr 88=panSem.Word ca/\ (forall a,~YKi cr a ->memory entry a=memory opened a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(YghA root start z t m ret(proj1 M)Cm Kind Reach Run)as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y5E en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbQB en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite B;exact(YI _ _ _ _ Open Me)).
assert(Sr:YiW ready(strlit "csnap"::YfT))by(unfold YiW,Ya;rewrite L;exact Sc).
destruct(YghB root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)as(entry&final&out&Site&Mp&Ge&Sp&O&S&A&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold Yjk.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yl entry cr j=Yl opened cr j).
{ intros j J;rewrite(Links j J);unfold Yl;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yl in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj(Sp sp _)(conj(O _ _)(conj(S _ _)(conj(A ca _)(conj _(conj Call End)))))).
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- unfold Ya;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qbfe.
Module QHh.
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
Import QCT QgL QJm QT Qag Qa2 Qaa Quh QQ Qpz Qnl QN Qdf Qae Qbs Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YWW(pre opened entry:S)child bs pl rows n bo arr tx log builder msg fence first ca:mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->evaluate(Yh guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened -> (forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->Ybu pre bs pl rows n bo arr tx log builder msg fence first ->Ycj pre bs tx msg fence first ca ->Yn9 pre entry bs tx msg fence first/\ Ybu entry bs pl rows n bo arr tx log builder msg fence first/\ Ycj entry bs tx msg fence first ca/\ FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low(R&Ix&Fld&Links)Key.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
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
- split;[exact Tables|split].
+refine(Yci pre entry _ _ _ _ _ _ _ Key).
intros owns Rt;exact(Yje pre entry _ _ _ _ _ _ Rt D B K L).
+assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite G,(YbN _ _(YbK _ 10)_ Check pre opened _(proj1 M)Open);reflexivity.
Qed.
End QHh.
Module Qbff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qah QKC Qai Qci QzQ QJ QaV QY QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma YZA input ctxt s0 k lower root d z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start root d ->reached root d Yfj z ->lower<=clock(snd(evaluate(root,d))) ->YZ z.
Proof.
intros D start U P R Site Time.
pose proof(YaP _ _ _ _ Site)as End.
destruct(evaluate(Yfj,z))as[o last]eqn:Run;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct open_tables as(T1&T2&T3&_).
refine(Yli YdMR start z Yfj lower T1 T2 eq_refl eq_refl T3 _ _ _(Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ R Site)_).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- lia.
Qed.
End Qbff.
Module QHj.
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
Import QZ QT QU Qcl Qc5 Qaa QbK Qao QQ Qjv QgM Qp2 Qm4 Qju Qk6 QN Qae Qar QcQ QwY Qjf QiS Qxz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YWX(s opened entry:S)m ca ev rec child cr:mapped s ->YZ s ->empty_word s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yl s m 32=panSem.Word ca ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) -> (forall a,~YKi cr a ->memory entry a=memory opened a) ->YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\ Yl entry child 112=panSem.Word m/\Yl entry m 32=panSem.Word ca/\ (forall a,w2n m<=w2n a ->memory entry a=memory s a) /\ (forall a,w2n a<scratchStart ->memory entry a=memory s a) /\ (forall hp,Yn s hp ->Yn entry hp) /\ Yeq(w2n cr)(globals entry) /\Yhw entry child(cr+n2w 103)%w.
Proof.
intros M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaI s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:Yq6 s)by(exists rec;exact Prev).
pose proof(YHC s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)Open)as CodeRoom.
destruct(Y7W s opened ev fp m _(proj1 M)Ev Fp Ptr Floor Low Before Fr Open)as(c& [= <-] &Child&_).
pose proof(YH2 s opened _ M(ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord))))Open Logic.I)as Post.
destruct(YVO s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)CodeRoom Open Post)as(cc&rc& [= <-] &_&Cur&Bottom&Gap&_).
rewrite G,Cur in C;injection C as<-.
destruct(YVt s opened ev(n2w 2)m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)CodeRoom(Ybt s m 40)(Ybt s m 48)Open)as(ch&Preserve& [= <-] &_&Cut&Cell&_).
destruct(YXc s opened ev(n2w 2)m hp fp m _ M Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ev Cont Kind Msg Open)as(Ho&Heap&_).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yo in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj _(conj High(conj _ _)))))))).
- unfold Yl;rewrite Above;[exact Cell|rewrite Yo by lia;lia].
- unfold Yl;rewrite High;[exact Target|rewrite Yo by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i&I& ->);rewrite Yo in A by lia;lia].
- split.
2:{ split.
- destruct(YbVY s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybt s m 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite G;exists fp0,sp0;auto.
- destruct(YfRa s opened ev(n2w 2)m fp m(ValWord child)M Ev Cont Kind Msg Fp Ptr Floor Low ltac:(destruct Ord as(_&_&_&_&Ceiling&_);exact Ceiling)Open)as(ch&cr0& [= <-] &_&C0&_&_&Fresh).
rewrite Cur in C0;injection C0 as<-.
apply(Yuy opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i&I& ->);rewrite !Yo in Later by lia;lia. }
intros q H;unfold Yn in*;rewrite Hp in H;injection H as<-;rewrite G;exact Ho.
Qed.
End QHj.
Module Qbfg.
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
Import QjI QbZB QbZI Qb3 QT QU Qan Quh Qm2 QbM Qai QJ Qaj QY QN Qat Qdf QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YWd input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->YcG bs ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Ycb s t bs tx msg fence first/\ forall a,YC msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
pose proof(Y7X input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first ca D Site U P Call Time Floor Addr Key I)as Rel.
enough(Tables t/\forall a,YC msg 176 a ->memory t a=memory s a)as(H&W).
{ exact(conj H(conj(fun X V=>proj1(Rel X V))W)). }
set(R:=fun u:S=>Tables u/\ forall a,YC msg 176 a ->memory u a=memory s a).
refine(YNY input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(fun _ _=>eq_refl))_ _ _ _ Call).
- intros u w Frame(L&Msg).
split;[exact(Yef u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Msg)F.
split;[exact(Ysm u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yn in Ptr,Before;rewrite Before in Ptr;injection Ptr as<-.
apply Keep;unfold YC in In;lia.
- intros en last rv At Fr Ad(L&Msg)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YgSZ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca D Visit U P ltac:(lia)L Floor(Ad ca Addr)Key Opt)as(New&Words).
split;[exact New|].
intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End Qbfg.
